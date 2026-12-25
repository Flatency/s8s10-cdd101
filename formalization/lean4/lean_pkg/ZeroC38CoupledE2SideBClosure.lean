/-!
# Sprint 60E Pillar 2B & Pillar 3 (14th Atlas Family): `Cpl_H7jK1_ZeroC4e2(1996)` (`38`c / `44` AST, `1,130` Unfiltered Words)
# Exact Side-B Closure `4 = r_K = r_+ = r_NFA` (`4 <= r_K` Over Every `[FieldK K]`) — Pure-Kernel Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  clean standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
* Machine-proves Pillar 3's **General Parametric `obs15` 3-Factor Rank-4 Theorem**
  (`theorem_general_e2_3factor_obs15_forces_rK_ge_4_every_field` & `theorem_general_factor_list_obs_forces_rK_gt_r`),
  and directly instantiates it on the 14th Atlas family `utCplH7jK1ZeroC4E2` (`38` cells / `44` AST,
  `565` pos + `565` neg = `1,130` unfiltered words) to establish `theorem_CplH7jK1ZeroC4E2_rK_ge_4_every_field`
  and `theorem_CplH7jK1ZeroC4E2_exact_rK_rplus_rNFA_4` over EVERY `[OrderedFieldK K]`.
-/

namespace Track60EZeroC38E2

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
-- SECTION 7: 14TH ATLAS FAMILY `Cpl_H7jK1_ZeroC4e2(1996)` (`38`c / `44` AST, `1,130` WORDS)
--   EXACT Side B `4 = r_K = r_+ = r_NFA` (`4 <= r_K` OVER EVERY `[FieldK K]`)
--   DIRECT INSTANTIATION OF `theorem_general_e2_3factor_obs15_forces_rK_ge_4_every_field`!
-- ============================================================================

/-- Zero-Church `k = 4, end = 2` body (`utZeroC4E2Body`): ZERO Church numerals! -/
def utZeroC4E2Body : UTerm :=
  .lam (.lam (.lam (.lam
    (.app (.lam (.app (.var 0) (.app (.var 0) (.var 3))))
          (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.var 0)))))
                      (.app (.var 1) (.var 0))))))))

/-- `38`-cell / `44`-AST closed UTLC term `utCplH7jK1ZeroC4E2`: strictly smaller than `Cpl_H7jK1_n4e2` (`40`c / `47` AST)! -/
def utCplH7jK1ZeroC4E2 : UTerm := .app utDrvH7jK1 utZeroC4E2Body

theorem utCplH7jK1ZeroC4E2_isClosed : utCplH7jK1ZeroC4E2.isClosed 0 = true := rfl
theorem utCplH7jK1ZeroC4E2_astSize : utCplH7jK1ZeroC4E2.astSize = 44 := rfl

private def zc38E2Nfa4OpNat_d8 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.id) (.id) (.id) (.id) (.id)
private def zc38E2Nfa4OpNat_d64 : T64 (Nfa4Op) := T64.mk zc38E2Nfa4OpNat_d8 zc38E2Nfa4OpNat_d8 zc38E2Nfa4OpNat_d8 zc38E2Nfa4OpNat_d8 zc38E2Nfa4OpNat_d8 zc38E2Nfa4OpNat_d8 zc38E2Nfa4OpNat_d8 zc38E2Nfa4OpNat_d8
private def zc38E2Nfa4OpNat_lo_8_0_0 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.id) (.id) (.zero) (.full) (.id)
private def zc38E2Nfa4OpNat_lo_8_0_1 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_0 m4_0 m4_10) (.full) (.zero) (.mat m4_8 m4_10 m4_7 m4_0) (.id) (.id) (.id) (.full)
private def zc38E2Nfa4OpNat_lo_8_0_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_lo_8_0_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.full)
private def zc38E2Nfa4OpNat_lo_8_0_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_lo_8_0_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_lo_8_0_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_lo_8_0_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.full)
private def zc38E2Nfa4OpNat_lo_64_0 : T64 (Nfa4Op) := T64.mk zc38E2Nfa4OpNat_lo_8_0_0 zc38E2Nfa4OpNat_lo_8_0_1 zc38E2Nfa4OpNat_lo_8_0_2 zc38E2Nfa4OpNat_lo_8_0_3 zc38E2Nfa4OpNat_lo_8_0_4 zc38E2Nfa4OpNat_lo_8_0_5 zc38E2Nfa4OpNat_lo_8_0_6 zc38E2Nfa4OpNat_lo_8_0_7
private def zc38E2Nfa4OpNat_lo_8_1_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.full)
private def zc38E2Nfa4OpNat_lo_8_1_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.mat m4_9 m4_2 m4_6 m4_0) (.id) (.id) (.id) (.full)
private def zc38E2Nfa4OpNat_lo_8_1_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.mat m4_14 m4_8 m4_3 m4_1) (.id) (.id) (.id) (.full)
private def zc38E2Nfa4OpNat_lo_8_1_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_lo_8_1_4 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.id)
private def zc38E2Nfa4OpNat_lo_8_1_5 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.id) (.id) (.id)
private def zc38E2Nfa4OpNat_lo_8_1_6 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.full) (.zero) (.full) (.zero) (.mat m4_9 m4_2 m4_4 m4_8)
private def zc38E2Nfa4OpNat_lo_8_1_7 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_1 m4_4 m4_8) (.mat m4_1 m4_8 m4_12 m4_0) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_lo_64_1 : T64 (Nfa4Op) := T64.mk zc38E2Nfa4OpNat_lo_8_1_0 zc38E2Nfa4OpNat_lo_8_1_1 zc38E2Nfa4OpNat_lo_8_1_2 zc38E2Nfa4OpNat_lo_8_1_3 zc38E2Nfa4OpNat_lo_8_1_4 zc38E2Nfa4OpNat_lo_8_1_5 zc38E2Nfa4OpNat_lo_8_1_6 zc38E2Nfa4OpNat_lo_8_1_7
private def zc38E2Nfa4OpNat_lo_8_2_0 : T8 (Nfa4Op) := T8.mk (.zero) (.mat m4_8 m4_6 m4_10 m4_8) (.mat m4_8 m4_2 m4_9 m4_8) (.mat m4_3 m4_0 m4_4 m4_1) (.mat m4_3 m4_4 m4_8 m4_2) (.mat m4_3 m4_6 m4_0 m4_8) (.mat m4_1 m4_2 m4_14 m4_2) (.full)
private def zc38E2Nfa4OpNat_lo_8_2_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_lo_8_2_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.mat m4_14 m4_2 m4_6 m4_11)
private def zc38E2Nfa4OpNat_lo_8_2_3 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_lo_8_2_4 : T8 (Nfa4Op) := T8.mk (.zero) (.mat m4_10 m4_1 m4_12 m4_2) (.mat m4_2 m4_6 m4_8 m4_4) (.id) (.id) (.full) (.zero) (.id)
private def zc38E2Nfa4OpNat_lo_8_2_5 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.mat m4_1 m4_0 m4_4 m4_5) (.mat m4_0 m4_2 m4_0 m4_10) (.full) (.zero) (.mat m4_8 m4_2 m4_12 m4_8)
private def zc38E2Nfa4OpNat_lo_8_2_6 : T8 (Nfa4Op) := T8.mk (.mat m4_2 m4_2 m4_12 m4_0) (.full) (.id) (.full) (.zero) (.id) (.id) (.mat m4_12 m4_0 m4_12 m4_8)
private def zc38E2Nfa4OpNat_lo_8_2_7 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.mat m4_1 m4_5 m4_4 m4_5) (.mat m4_0 m4_2 m4_4 m4_10) (.id) (.id) (.full)
private def zc38E2Nfa4OpNat_lo_64_2 : T64 (Nfa4Op) := T64.mk zc38E2Nfa4OpNat_lo_8_2_0 zc38E2Nfa4OpNat_lo_8_2_1 zc38E2Nfa4OpNat_lo_8_2_2 zc38E2Nfa4OpNat_lo_8_2_3 zc38E2Nfa4OpNat_lo_8_2_4 zc38E2Nfa4OpNat_lo_8_2_5 zc38E2Nfa4OpNat_lo_8_2_6 zc38E2Nfa4OpNat_lo_8_2_7
private def zc38E2Nfa4OpNat_lo_8_3_0 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.id) (.id)
private def zc38E2Nfa4OpNat_lo_8_3_1 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.mat m4_8 m4_10 m4_4 m4_8) (.id) (.id) (.id) (.mat m4_1 m4_1 m4_4 m4_4)
private def zc38E2Nfa4OpNat_lo_8_3_2 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_0 m4_4 m4_8) (.id) (.id) (.full) (.zero) (.id) (.id) (.full)
private def zc38E2Nfa4OpNat_lo_8_3_3 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.id) (.id) (.full) (.id) (.full)
private def zc38E2Nfa4OpNat_lo_8_3_4 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.id) (.id) (.mat m4_8 m4_10 m4_4 m4_8)
private def zc38E2Nfa4OpNat_lo_8_3_5 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.mat m4_1 m4_5 m4_4 m4_5) (.mat m4_0 m4_0 m4_4 m4_8) (.id) (.id) (.id)
private def zc38E2Nfa4OpNat_lo_8_3_6 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.id) (.id) (.full) (.zero) (.id)
private def zc38E2Nfa4OpNat_lo_8_3_7 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.mat m4_10 m4_2 m4_9 m4_8) (.id) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_lo_64_3 : T64 (Nfa4Op) := T64.mk zc38E2Nfa4OpNat_lo_8_3_0 zc38E2Nfa4OpNat_lo_8_3_1 zc38E2Nfa4OpNat_lo_8_3_2 zc38E2Nfa4OpNat_lo_8_3_3 zc38E2Nfa4OpNat_lo_8_3_4 zc38E2Nfa4OpNat_lo_8_3_5 zc38E2Nfa4OpNat_lo_8_3_6 zc38E2Nfa4OpNat_lo_8_3_7
private def zc38E2Nfa4OpNat_lo_8_4_0 : T8 (Nfa4Op) := T8.mk (.zero) (.mat m4_12 m4_0 m4_4 m4_8) (.id) (.full) (.zero) (.full) (.zero) (.mat m4_12 m4_10 m4_12 m4_8)
private def zc38E2Nfa4OpNat_lo_8_4_1 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.mat m4_1 m4_6 m4_4 m4_1) (.mat m4_0 m4_0 m4_4 m4_8) (.mat m4_1 m4_1 m4_0 m4_8) (.id) (.id)
private def zc38E2Nfa4OpNat_lo_8_4_2 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.id) (.mat m4_0 m4_2 m4_4 m4_8) (.id)
private def zc38E2Nfa4OpNat_lo_8_4_3 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_lo_8_4_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def zc38E2Nfa4OpNat_lo_8_4_5 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.mat m4_8 m4_2 m4_4 m4_8)
private def zc38E2Nfa4OpNat_lo_8_4_6 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.mat m4_1 m4_6 m4_4 m4_4) (.mat m4_0 m4_0 m4_4 m4_8) (.id) (.id) (.id)
private def zc38E2Nfa4OpNat_lo_8_4_7 : T8 (Nfa4Op) := T8.mk (.id) (.mat m4_3 m4_0 m4_0 m4_8) (.id) (.id) (.id) (.id) (.id) (.full)
private def zc38E2Nfa4OpNat_lo_64_4 : T64 (Nfa4Op) := T64.mk zc38E2Nfa4OpNat_lo_8_4_0 zc38E2Nfa4OpNat_lo_8_4_1 zc38E2Nfa4OpNat_lo_8_4_2 zc38E2Nfa4OpNat_lo_8_4_3 zc38E2Nfa4OpNat_lo_8_4_4 zc38E2Nfa4OpNat_lo_8_4_5 zc38E2Nfa4OpNat_lo_8_4_6 zc38E2Nfa4OpNat_lo_8_4_7
private def zc38E2Nfa4OpNat_lo_8_5_0 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.full) (.mat m4_9 m4_1 m4_8 m4_8) (.id) (.full) (.id) (.full)
private def zc38E2Nfa4OpNat_lo_8_5_1 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.id)
private def zc38E2Nfa4OpNat_lo_8_5_2 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_lo_8_5_3 : T8 (Nfa4Op) := T8.mk (.full) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_lo_8_5_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_lo_8_5_5 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.mat m4_0 m4_0 m4_4 m4_8) (.id) (.id) (.id) (.id) (.full)
private def zc38E2Nfa4OpNat_lo_8_5_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_lo_8_5_7 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.zero) (.full) (.id) (.id) (.full)
private def zc38E2Nfa4OpNat_lo_64_5 : T64 (Nfa4Op) := T64.mk zc38E2Nfa4OpNat_lo_8_5_0 zc38E2Nfa4OpNat_lo_8_5_1 zc38E2Nfa4OpNat_lo_8_5_2 zc38E2Nfa4OpNat_lo_8_5_3 zc38E2Nfa4OpNat_lo_8_5_4 zc38E2Nfa4OpNat_lo_8_5_5 zc38E2Nfa4OpNat_lo_8_5_6 zc38E2Nfa4OpNat_lo_8_5_7
private def zc38E2Nfa4OpNat_lo_8_6_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_lo_8_6_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_lo_8_6_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_lo_8_6_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def zc38E2Nfa4OpNat_lo_8_6_4 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_2 m4_4 m4_8) (.id) (.id) (.mat m4_9 m4_3 m4_4 m4_8) (.mat m4_0 m4_2 m4_4 m4_8) (.id) (.full) (.full)
private def zc38E2Nfa4OpNat_lo_8_6_5 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.zero) (.full) (.full)
private def zc38E2Nfa4OpNat_lo_8_6_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_lo_8_6_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_lo_64_6 : T64 (Nfa4Op) := T64.mk zc38E2Nfa4OpNat_lo_8_6_0 zc38E2Nfa4OpNat_lo_8_6_1 zc38E2Nfa4OpNat_lo_8_6_2 zc38E2Nfa4OpNat_lo_8_6_3 zc38E2Nfa4OpNat_lo_8_6_4 zc38E2Nfa4OpNat_lo_8_6_5 zc38E2Nfa4OpNat_lo_8_6_6 zc38E2Nfa4OpNat_lo_8_6_7
private def zc38E2Nfa4OpNat_lo_8_7_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.id) (.full)
private def zc38E2Nfa4OpNat_lo_8_7_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_lo_8_7_2 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_lo_8_7_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_lo_8_7_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_lo_8_7_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_lo_8_7_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_lo_8_7_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_lo_64_7 : T64 (Nfa4Op) := T64.mk zc38E2Nfa4OpNat_lo_8_7_0 zc38E2Nfa4OpNat_lo_8_7_1 zc38E2Nfa4OpNat_lo_8_7_2 zc38E2Nfa4OpNat_lo_8_7_3 zc38E2Nfa4OpNat_lo_8_7_4 zc38E2Nfa4OpNat_lo_8_7_5 zc38E2Nfa4OpNat_lo_8_7_6 zc38E2Nfa4OpNat_lo_8_7_7
private def zc38E2Nfa4OpNat_lo_512 : T512 (Nfa4Op) := T512.mk zc38E2Nfa4OpNat_lo_64_0 zc38E2Nfa4OpNat_lo_64_1 zc38E2Nfa4OpNat_lo_64_2 zc38E2Nfa4OpNat_lo_64_3 zc38E2Nfa4OpNat_lo_64_4 zc38E2Nfa4OpNat_lo_64_5 zc38E2Nfa4OpNat_lo_64_6 zc38E2Nfa4OpNat_lo_64_7
private def zc38E2Nfa4OpNat_hi_8_0_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.id)
private def zc38E2Nfa4OpNat_hi_8_0_1 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.id) (.id) (.full)
private def zc38E2Nfa4OpNat_hi_8_0_2 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.full) (.full) (.zero) (.id) (.id) (.full)
private def zc38E2Nfa4OpNat_hi_8_0_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_hi_8_0_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_hi_8_0_5 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.id) (.id) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_hi_8_0_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_hi_8_0_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_hi_64_0 : T64 (Nfa4Op) := T64.mk zc38E2Nfa4OpNat_hi_8_0_0 zc38E2Nfa4OpNat_hi_8_0_1 zc38E2Nfa4OpNat_hi_8_0_2 zc38E2Nfa4OpNat_hi_8_0_3 zc38E2Nfa4OpNat_hi_8_0_4 zc38E2Nfa4OpNat_hi_8_0_5 zc38E2Nfa4OpNat_hi_8_0_6 zc38E2Nfa4OpNat_hi_8_0_7
private def zc38E2Nfa4OpNat_hi_8_1_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def zc38E2Nfa4OpNat_hi_8_1_1 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def zc38E2Nfa4OpNat_hi_8_1_2 : T8 (Nfa4Op) := T8.mk (.full) (.full) (.zero) (.id) (.id) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_hi_8_1_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.full)
private def zc38E2Nfa4OpNat_hi_8_1_4 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.id) (.id) (.id) (.id) (.full)
private def zc38E2Nfa4OpNat_hi_8_1_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_hi_8_1_6 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_hi_8_1_7 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.id)
private def zc38E2Nfa4OpNat_hi_64_1 : T64 (Nfa4Op) := T64.mk zc38E2Nfa4OpNat_hi_8_1_0 zc38E2Nfa4OpNat_hi_8_1_1 zc38E2Nfa4OpNat_hi_8_1_2 zc38E2Nfa4OpNat_hi_8_1_3 zc38E2Nfa4OpNat_hi_8_1_4 zc38E2Nfa4OpNat_hi_8_1_5 zc38E2Nfa4OpNat_hi_8_1_6 zc38E2Nfa4OpNat_hi_8_1_7
private def zc38E2Nfa4OpNat_hi_8_2_0 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.id) (.id) (.full) (.zero) (.id)
private def zc38E2Nfa4OpNat_hi_8_2_1 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.id) (.id) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_hi_8_2_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.id) (.id) (.full)
private def zc38E2Nfa4OpNat_hi_8_2_3 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.id) (.id) (.id) (.id) (.id)
private def zc38E2Nfa4OpNat_hi_8_2_4 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.id) (.id) (.id)
private def zc38E2Nfa4OpNat_hi_8_2_5 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_hi_8_2_6 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.id) (.id) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_hi_8_2_7 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_hi_64_2 : T64 (Nfa4Op) := T64.mk zc38E2Nfa4OpNat_hi_8_2_0 zc38E2Nfa4OpNat_hi_8_2_1 zc38E2Nfa4OpNat_hi_8_2_2 zc38E2Nfa4OpNat_hi_8_2_3 zc38E2Nfa4OpNat_hi_8_2_4 zc38E2Nfa4OpNat_hi_8_2_5 zc38E2Nfa4OpNat_hi_8_2_6 zc38E2Nfa4OpNat_hi_8_2_7
private def zc38E2Nfa4OpNat_hi_8_3_0 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.id) (.id) (.full) (.zero) (.full)
private def zc38E2Nfa4OpNat_hi_8_3_1 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.id) (.id) (.full) (.zero) (.id)
private def zc38E2Nfa4OpNat_hi_64_3 : T64 (Nfa4Op) := T64.mk zc38E2Nfa4OpNat_hi_8_3_0 zc38E2Nfa4OpNat_hi_8_3_1 zc38E2Nfa4OpNat_d8 zc38E2Nfa4OpNat_d8 zc38E2Nfa4OpNat_d8 zc38E2Nfa4OpNat_d8 zc38E2Nfa4OpNat_d8 zc38E2Nfa4OpNat_d8
private def zc38E2Nfa4OpNat_hi_512 : T512 (Nfa4Op) := T512.mk zc38E2Nfa4OpNat_hi_64_0 zc38E2Nfa4OpNat_hi_64_1 zc38E2Nfa4OpNat_hi_64_2 zc38E2Nfa4OpNat_hi_64_3 zc38E2Nfa4OpNat_d64 zc38E2Nfa4OpNat_d64 zc38E2Nfa4OpNat_d64 zc38E2Nfa4OpNat_d64
private def zc38E2Nfa4OpNat_tbl : T1024 (Nfa4Op) := T1024.mk zc38E2Nfa4OpNat_lo_512 zc38E2Nfa4OpNat_hi_512
def zc38E2Nfa4OpNat (k : Nat) : Nfa4Op := getT1024 zc38E2Nfa4OpNat_tbl (.id) k

def zc38E2NFA4 : PromiseSafeNFA 4 :=
  nfa4OfOp m4_13 (fun l => zc38E2Nfa4OpNat (encLetter l))

def zc38E2Chunk_0 : List Nat := [
  2100738,
  3658101760226803501242888,
  3711681004048472051356232174440818880043048416586220846424488858946972128642586,
  9758619049086059222550384971242060793251342,
  9758619049086059222550384971242060796401166,
  5688134587820908634040946803500320515070565014445564924896687327558852882913828389427239577863759375748074014134953233245451451369004,
  8313218013458798490166237933279871991732214445625088651561104113949306833369479207907377621958716975902496744272076150603627766652269006538563040801627823544214601191833491631769148,
  6254170119663933965956051697728321566517304316156853288732526993320062202698665468413370640199160416665603213639034646494524210478561321491105328,
  20355745876307462438508202045393889041890875269925094856873413730065695837996827200852683284805153065805740785875709920168929882730590765,
  9140480108184016328155698192511782778081804287978764713272150038587961698623603680545056031923637613756068156912656086172775174284093766945092178607241786454333334151549735555285518299456084544,
  14791386702460717842899768417718225507128429556887456862962834784516821866397883102885593432403142246557560342578726,
  161241583584808740456676389097058453879835008656813333613734854737626609536544170606335517,
  5297488287111278155984930080482158306059929968534485577842547099273587298186276870608303464820003304106063553751597623025193,
  14343930513615692853247185379923746144156422876989679747225396997178392301863612906832022429923165535011286536568133946106031505539345969438022742126293218277526256581177517027608339047303321976850578030985719899487003086625192076848965852883127658067,
  1209198004250605536250226599688553899408017543121148837400490861342724796045250806144867087222254134603500303341476140342734501451095601670035714160163477502056373248914950956234916409150364837668077020679170469014649690692170,
  1589323992804811178788471186956454875314243438056946839978581516981013521631145599653313143838572681662535176077793783540941778111627797122418996140551163524675476764818141675255105307752722379239888991037073149033809605667211971867856699564782998034119845116302835252007110159530559914437216,
  9584487820201661492573698915753799879705216296380470287742733915486965092833020466458480255583319597478581978078840512165795708278558342414729001351372877730141873595729638276642919796083801486001730,
  235654838415025613053337247912999086400268876745005124854488379305123688323046895187485403691690172852455986664255573535159418450272585261,
]
def zc38E2Chunk_1 : List Nat := [
  3632090698161368428709384,
  3638008666792200325039624,
  3070230566530251923248285843369915367331905151946463762,
  5424627864666851638966385003031086066226295629848182722224407580899798664850071886307858716198688411433031704841965047992288810,
  7928102506121443320572789394271996788558685584776389784704991231895533620339519435489302432725332740078920295024485900042634997865194683834643769401332162178388897685387085370,
  74052398387346344668827718662493707,
  7928102506121443399531383539187725460541851596041510506661024969736068953095577587119845328703356789012268404300682600497622068329768468412725316295722607781611814067682412090,
  5173328270594455291815099275272214264848888210887927700187709948454643072289822077054298550104651448878132196766644176424,
  500291926812686698008942637594920250635852668278733027398812884433846605866062736656796292117519607247737809402900388200145069489075936492078,
  7560827934916419296379192460253716080114508545063245749999404800292568702212799390769786701749235394622338149811792296492623913437985377124762361781925553525010693364280,
  11948387024463051452573119238202085548772376600455369548415930875478036238903130675823133,
  22918532385846624125073052387630720574413341153763457744628291250330543711814588974868218398283362489756569724910354102581755777739257550469767574329906,
  6107588166613483374389391114405714326615210639147378766368528099143862678810631473222461243060405857633455548995212612984778835223300165667375,
  17756925903532175674870424495187186943072755967074983239410537055802129649672438784729817943310312051132673165503468799588617463744518226964693151147345073394000224818883209934597080998499909455606562336129238785372777142702141997516087518709194777952644815841861180626019812956,
  571527874065209260530416277794676617652286512063179068163358711909124935551494662955293986692242505909963949363490199879696829827871028100917011631745850280981924152887,
  32710422467906752535593800669501285744284271203848581173900757184027553251419914247809477740968088757762607317147051731998468791453141363950953257835285968785067598025026704875579683851580324245057,
  9584487820201661496723214668072015877775261738975503004007548912719073824188760765976851793455569667043479094022243650858385047191669748783521332680476402787529198616501462271593405998491902094083650,
  5964441568958479857804461808856864839707819622000295462699164944056386035418204379217715485095867214776073745789757086260605596843934489134,
]
def zc38E2Chunk_2 : List Nat := [
  3225951747,
  3402470445854213,
  3219370086530025389101521362621661215914209506770514731866644,
  3985387131393157788992437152543111211425365826625532407207546738146376741629733692334621,
  6557972687396729327337242118256107256251113097709212716457841227478038883388438746543846896336351877973836802616038030393897274751064416424870836962866,
  7560827737924044990092643298328137836973048778573523050938630075203007653327539050216527298644406117450969171232279481253068614753651730836181478912250594305507799865912,
  5824649817928610489170769061727210064068729538170195397189131859587220893373129840991000969030136965747010952386905897264577831752060461,
  5173328270594455336633972615425833668670801585466274760619976613022637185497290238904843748736156212784499069053789275688,
  9651830173746088443876398924959697036546023717161523939902996,
  22381379283053304120376247988347258953893515750098190870967303269877821697440034473684576222362907156596277771470112968840814254938416264790161438257,
  11127802566125105556634365802818988960950198205100515488780041024008331951348250,
  361176888842593645145681057155283712661275071422253374493353205456757951624008140875726343098254713898673624828033893404948725219843762563672027841189096466252170457201293726906285078949111682202147436230699663754823,
  7041569738570991248242788431839350071893933655588914096948882057028555050560303424892866729106388264861764255032616771852799809620759709699258769565975720852021,
  11050162118552898697196478644744281225433705664517917365091352192551282227198805407211001363238455837659508062302095572183846787446975021160332485995218683458077138347968718046641763216888037739193551215879980073354824,
  14007745007165362407908422131344737982024381154551727383206036393141334719043861010672190079689656143793105158864894779241560936595314693987513893035874830334881622074744795786548495931029916321375068079097857661999623876416693391873536701906290258,
  18183092125216947891067314683071679429706502110284783557192235696841413204127721929649140948479196400014371027506630542195211993191914434511708519564127815408684273477386984481549581266039320672334770686981776461791976549594768145809603798449856699165653151814112406918267157673565,
  7210567224430127071976500506910074133080159247988765859379470717360083350187856877535141225058552592235321511670038245213189072728367177756444668750030120071207478,
  480086432080072094515300798379204334005201446214875164682745886500670153195731550254168117826677505084787481121976294245812881454089677232445226351098823933657584266696183124411038409659093297218333577492131839486084717815273987081612823730221337282131,
]
def zc38E2Chunk_3 : List Nat := [
  3632098768611900674546184,
  2792358433480559956791272525161205801682446,
  3649828431581422745032200,
  6254170119663933965956051697728321566517304162884831541972591622173698348316507467812798707555887459849246698829073392788766401652237451768366640,
  4178981296687711821750533779665045381631564397019694269420060528498575138231139636173540538911,
  179514916121394020021871222803572009000847543415360663485813371580363857251808291033427531428205168161,
  4279276847808216948091279584676102966224627528726212970568445965402588210252589782157608410416672,
  6557972687396729392650260389373404118646065217591096780311645864467910479854348395928276741612469405691792341896110089532080228134794912239395121661490,
  8371628194269322250396433049679686305584654,
  294246447491376220520131661521200604651546810227450322050843428621331293335441797024322632305761381549377741643184016109707864047327053183656177293983732022967634013120372518073610861096737343,
  4279276847808216886952982176881114223707567037421054821907414273383418861023096803114291004704288,
  278240554177028497786097304922374742707790180469040792898067887264474947750226212276390802077766831313594194944006508435151989232181071307053453573194961614210553449165936976960670268,
  6107588166613483374389391114405714326615210639147378766368528099143862678810631473222461399570501057402112934973301705873890751452306631916079,
  19523946504490482024267571774583366993596339360557031883012197112951366116478735793401997379213253693227394816740913630410109506723115899926851182298376183668211376182720232940075371748066177541274074920569047963664727968669153704706909441624826648901005007321614227694011613909860483073632,
  10291265702301241725251414322809253167501770759744093809421879383925172094277457892344556677540803954002349362682875505054217089268869359234445748060847578843110173023621626933130968421561236919581187343426117,
  6715364206858626602404392654016069070945223930998235661574392782305651151687204730545637953850048053630046724559708449632174878508927421245998884715039283,
  5554818933418856085525704401719364658367816553835806142772250035945493428887923265642383417476504259725480438277415435974181989931,
  298758520152813398112824082028834834646593327386117036496777659347183700799632589582263051959804347301358946874989126235031482635390463003509639305181675591252423980556924448310796005941446207,
]
def zc38E2Chunk_4 : List Nat := [
  3636813064644238073923080,
  3632098779888491934258696,
  49615083478073286150,
  5173328270594455291815099275272214264848888084104282864461847781618710581688930891310459326994236974767740690130597316136,
  8313218013458798418145085042473206578810495291025684588151289479575914097238423491460318167934134694765381416139073666579321911962925722602601160048556371520645875917866615303046716,
  138293260968943156834413001474736968153439812520803207841943020766742,
  148491258279701032571700682172798763492295230987047203126836153373350453844505,
  238616252169539374082981414339390386550358354571742010104238238307451233364880857162525837407670997165305184487498059671120897666606695981,
  9883474097915994566529432499296871271488205761369019598543453717,
  31195089786440229269198834769538150083181393115489802518841734922997948666296468806731971365171405704760861727889828732716740859577836294180290558467701076712602902161728767911025823922732607,
  8926249873080906916944029662528820223831773080286076560376895512907733295888659047389850258439145607388189042060487449323568221441058760895141401655387950809804604943589901809248067248690751,
  265350870301273820673081688806891195972242527455368798158710372223353336096025669361487199857489425004572100585943706927444447738820143992474988530346158361534528256063330569786,
  8926249873080906994234780293908139935702395399512703810810542136454656177504866848756671620721718926417675324929735465612479358049611164654162197888178298243365851244054042369855655844096575,
  16149830029036980408700787388795276404446445637472591660671730147261887077249811031588085773646809731083224656234477879105377236323436797615334536337600250948526286100680599644716393750190245421194563768902860684626304586102511088938183905717389219297314750861411928,
  14343930513615692729045737721025744301447477666836360884258415570883782978310454564877677552304941185300656925955217483041018573179265462996431311216412973591412214950922613550506886625874370521344601381254270592430333431460472192364759565610352683603,
  9359851630780432720027791014810765148318031874584995757453329541765041510684851857569982333861988639156765494498796450420676241912029111227202548430131822205491124605295939596082926930559177128513,
  9814515527886501372644571820105744258841868020710915076103730086624331595969291024360296236499772866684500637852436222650762524847304291878153165989531124428865439373067851752069514454343576554261004867,
  527860614409532134211952102564191339789773031778506706184961996287719984655098085155080333760372347053577200263451026092298063559895062826124297546059887390255785333164607166186095122967727682767869854309739172552102951917873322336298602480940752970210164273579607,
]
def zc38E2Chunk_5 : List Nat := [
  3230150147,
  3641556210769873267066376,
  9758619049086064179149792852920695898774030,
  4933670302004294673743342662117208733414543233013108263068623166514035576591156947294420390723153269357370488653350,
  6107588007484310513628956736062814029802054846567218302707609006029002293277839324035936237848330661928019481305663058972961430695968419462703,
  131886731118147999605572701906907052464652735134939834373245460,
  17241987423168225912691733181619307135427611459555499762102875016263872249651102916611856804229498947177934795834918,
  148491258279701032571700682172798762105304376170305274333259002822128352364057,
  6107588007484310585033234428423505362104411627408108833782392854501506003414085759646096058818815007156697533204144597450087956763394552037935,
  9814515527886501283442265510307459990264586571520404240795915858828079027053684352208595812984888114937402262965821891448647440200117363562075161760027980456627168358519904994926141463368917256257618499,
  8926249873080906920808567356385305410041717569320931103087541565968723803934418378376263932749228241893909027820679965297118804596056927725226928182389962289043887161185464143374381585504831,
  204418874752974769279133675979510564509425198927501746975743403162546886882784596667907516183652806464593290681150352622633539563503435271636527,
  193616461498864187163620255487560015244043260273008497498823040978948048557593,
  10291265434169116147976814438350760587895014942174700428816817880190240430830796628455632704532198456730235426036730010233676794401346725561034386973100419582870917718828393191125946186207960981838457037679173,
  13679438127151196221395242424989456464240529696308480152376571246036322573004202427747418930344525513935715604739396555939692090205445731159621535507595990744983878088877309370524298311113710900635339146856566040449461672970167225280974856957521,
  6876532947823233640862098077968115304583919585536048922801642633816948291562796313371940165142957289903888410451421123926118902812389426785827664766682798644,
  9140479870034848686907972972938552739882718790984633449561642563551973175228844419457294267136392059442122129586000202829728391810603711640604926263476832381318221015039550936083396090530896448,
  436636066369894337654205445123083640287587919569773625592229915583329923898174047512082431991691469270142516617830819310086445924834767749821572898418756032723857594731593818726234596385874846074187356580956228574300426644686013929292301903,
]
def zc38E2Chunk_6 : List Nat := [
  3637993656264955485226504,
  3406872791529989,
  3711681004048472057790261453212166662974732575374083879531166567605810856199706,
  3624688480516085951559292440099000613219368848833339294610433627446644925977,
  3891979620501130590968050308781311659015283619875090006205880372565496985472586483228,
  101601841891218689880624203273,
  13282743951611120537120291793503709422484356869046067311992086055919608754337371675,
  262361343836738728722103082179457834082111092538719710500956458724883953640208346751109519022482557085190038928025182706204376554854106045414450923057,
  5824649817928610438736201018737284516011536982099895897610406495912793889658097266770426539932514767519846047047512521011195322305283629,
  9359851386915685051341502847415820195025233883253913206095648373104331327980464568416697193505667129181522848531131514791414823302985045974981452127877705290445624004295721633238544295084609399361,
  4487146999967348855708383651289389390724474124112487667391895952686649578410968271836752741225244661282,
  11865021537805987341598440161194229288512788576504357239518701223415759815813674415461473212461440589969183693084285755217142132585734330321270379157914223992653600651922230752747287439374796245176969570822890175685582904690251,
  21856815706106853103535284703181765218293520821285863694992278195627383888919921744856374505520996537477448141097378206977081160411250580831340080,
  6254170119663934128427753819821743124624314515677543228214262915889694449141373948054507348072186776571021062563893491845224411655422467378255408,
  2725287201183680365994563590692109016367422229095817819945411811057535386414557289183617626078015610701318837167574649929241423655335515646958705616196498791702312995825568880454069836159015279668189696093999577405314453423119864561608045932392472791172558542367391125819938505349046785898655475882795219691070278783268670868676871936371291046389407189543073684974619326537126534804389345334929437316,
  7928102712682919280117021090145143012636673659777348709003774346840991565163300044341681823468336946153932416971596323401483959944989034702306244622669050439067431622930340410,
  10538255804589174940090698602493371864210517896421390384527247061407303262285983271955866320952905517328230280881250598391450760768004161423765687823877333517509368577750485248276205385752949424897104119267853894,
  278240554177028497786097304922374742707790180469040792898067887264474947750226212276390802077766831313594194944006508435151989232181071307053453573196253350104429500629862915783880252,
]
def zc38E2Chunk_7 : List Nat := [
  3231200771,
  2792358433480559961631698170102592145720846,
  3070230566530251927241167198190439157999011725307812370,
  3219370086530025389101521362621661215914209585668170608281108,
  3219370086530025389101521362621661215914209585668170611430932,
  5297488287111278155986992474219534480838536256995234561196796540085874260684183237346376850943532239836286917360104372781609,
  12667411758051987206573764604095181868061406010672911689649545771964583008793,
  217020217105109053666621015817682190371821640124892298695836796390200299710917418064263025233332331092063606748228027601126953,
  11050162118552898606299229716290566056434881523745195536442686655866536261726395529935929122917818295605814411832158650423259817228778688315944144681787137270713166613741119824090276036067996124994331969580023410591304,
  532276811138921659933790823253501781869946524559686955216674797152285404085642344276694568518775055101107758808406256027237353686123181228448647662760550417972,
  5297488149088722310567573930472721727721993020854765074512720142312520436180041566507705132938865909314613760259070812200489,
  9814515783597223019839682647803356366729385479553112186834258209688380421707194913985700823045942649487136645802351691011300817898230108597911326691934447656952218236522071869592579193772999217929324099,
  31195089786440720011345776685869422439665442625884489266700599149661948367269373653719973440319227897665454739136711465236544978158453628578653775279464850894716727175187260691116680778884671,
  6254170119663934128427753819821743124624314515677544384299894203632269363264416118553425542467829234530529808342196737512994982230966447818938928,
  300273018078197150473510469170529625576179925950089150471271175791836308636528370903752611999828679139388479422266873383,
  6876532947823233640862098077968115304583919585536048922801642633816948291562796313371940368317605562404273235347237599891627295161847143449758496708465007156,
  4279276847808216949943953012473161201093818069140712796792824823884666360641501185901363574347296,
  204418874752974769279133675979510564509425198927501746975743403162546886882784596667907516183652806464593290681150352622633539563503435274786351,
]
def zc38E2Chunk_8 : List Nat := [
  3382655586943493,
  3645101448904536995399176,
  3219370086530025446252630772533328771678921870226254314084884,
  9758619049086064179149792934071251100501518,
  9758619049086064179149792934071251103651342,
  4381979606325196407251223759163457609343092445043624629928098967361349499556597109224277716898497057,
  9758619049086112507194365485605739544184334,
  138293260968943156834413001474736969445175706396854671767760366385686,
  6876532768659712863062142558316130437010026608372542231548823101833461898599711946681724335470348280055910131817291044198191993518303565525827497288305477172,
  300273018078197150473510469170529625576179925950089150471271175791836308636528370903752611999828679139388479422263723559,
  4279276847808216949943953012473161201093818069140712796792824823884666360641501185901363571197472,
  274038359049126711227122379020974603157068426001305060508515153658884850643055324465336866961569880647005272696897402507912240966527772307075725210815418533019380656183112895401022012,
  537184366028328721460659236002540643052277603832873741248243321966699661918835302556300112694702325441949615342034613716331843977807144123463142213169,
  211933805766708060221309585759455262055402573093003235719534272536401961564972017515508756014920550894243860922553538789928,
  52563622307463117551475065850160886891639740295689452954604644769212032144850973443828520994227019494115362211616693730933112305829787115724075138888036617250415330166893516068119251915028492390128741092007086527246503575424581235877225430806563651326883413,
  3711681100753869852865342855860788150117035850303567315106566672598669566412314,
  317175402633022889498153554535601633349605689631575573040601077545835305565450933652909530219590103914497574623767034301211989038519864964512729891724542853842700479242438201,
  35122548684500350057091489947239526483335644499599649038986110603031251623562968947028318649837455936903962575444324082328548509611881457014180213122603451050451516812431602368400128724271482903914841381444,
]
def zc38E2Chunk_9 : List Nat := [
  3636825746780788747147784,
  48317190769442030402838464009,
  74052398387346260416519430742214155,
  5424627864666851646021195704804067049186245521623544299612200349488103659505115139085721047616411945954129867071267491450717738,
  7928102506121443330883406785972784746115797943445428004207659816322632373314767502073062945343385808549462110797604302117050743735663843066653503037370749008922887525431772730,
  150167926759280953981612240054699083678270698205394049746668762283051954150706714,
  5964441568958479857804461808856864841936627795310645060015015946929661251231357337616856227648097059261264471687288725850430222112582015534,
  101601841891218689880627353097,
  6107588007484310674936952214830664142975036455381974112252466951572633216524963190479685234322975209448601514710471817069585711001352221167151,
  10050064162403556372315834299618411296388448007562470940492184602490529707092846120377583816118556029790019787442002114528239265770095468771612930330679655015900303784168093626410248981153049117593660556868,
  295392612584887900853672581292317838733648592263064880893194188872198858824978520770472968201702557424546754568598265108849843068532519940764391693961380844789278262,
  35122548684500345545018828510061933790915136865369653992468951936316805689332243094620854459044897996484308532478572101123316704501756133361892216378845297845106548623097924419644332850437346973309699365444,
  23768842019530661235023268525943978231800515303817313529066600304434796048162231431543209152933201141329973674251014174087337078210162861028136496936185021245000775705745688122,
  197378737634707298335907595008104352332095217977653477079732597373800316414913172802229236682860069397489969535525,
  8717040891680573164852116558970024814493864813789971780358927792168074534136416793778540886419250167575996980794525829973961730581848717708241349427684099140257560527887040019490599344702,
  296716363885241418700607654494031928623518074681144764414277309288015431292826262353443619953430652282223546152775815512594209314347,
  19878658082331443392251995942521055039479668805427830438329490201275817157858203159418762436066019006600817462763020890364783206860332,
  519888472071605064308253009172495931475089468538286756827056493286754720817672282630532985608804920411655715541834943815616644234555769416734693881160326785640903661961772885830946166946225363152928948762643594948532154174449284983779612417916354058058532309173847,
]
def zc38E2Chunk_10 : List Nat := [
  3641535431127107719136776,
  42914286192132,
  65771742174677378566,
  3985387131393157794175493481327334235974712339001235921102670314011277592627721800346141,
  6557972687396729335865984928123065522486430607376647330401713539839379331632020698939005431500526537537084176409632237129062857292887965000436694386226,
  15681496209406963030025170159507106055460372511025043858123573779933423545422629921074494566276733606434,
  4933670430547816824155852874140859968783773770940446961369737619904919378509281664335846802953842031052128178412070,
  14262237718327892304211401817768904306064339956037840446459976297176880301457536669236337182,
  192752673471392620480976526666217802659914458812728548429105958454199328421567901779838258470830719774282682916,
  7041569738570991248245529823071605537077839499906781086231665022432349987622005832445673401349119857620595910446596977656081694274540948647925971772570662032949,
  18513443025137710750337686336153238117210258548546424543791907095607199853154088518972287360640260397084818652610313976523305,
  11865021228670693482175821224726390381798434613301285010537037059418330085406225333467452609665548886424409958224728089772316083782667188436531291230849112443637006924516473672623236391774787172894778592535867530444600413772363,
  9651830173746088443876398924959697036546023717161523943052820,
  179514916121577231182437400644408943496386494845431256504277241197903335272847700847856832363188192801,
  7560827934916419296379191992071303011990459014609154953499089287743512392315629965068855738872888016716158952849869693381328403103355954963914366748052535820089840109112,
  8926249873080906994234780293908139935702395399512704580034618949520617014071936118965454794485878749002714094643591980413944123319738231114543405453901016082869658037846807186337579374586431,
  468786507664743415393328190512591471652206821659002460756442207635445204253869672141863854631771831073907944644297181072864968451298584209912618057348622506203104803358581963209449948587200628752250863403387699648181105934922,
  400507510441772544587970827156053073054897415480182438414251962450439918089217194031191927136501004949757212262343722649035875733682954721729022855612386974717828907818490486586479433236574225458615066824485800933966027292795565644,
]
def zc38E2Chunk_11 : List Nat := [
  3234351619,
  3636825765946375936153096,
  3653374822637591080211976,
  6254170119663934020138744884677788624753330390280572676157738853630710847175409495624609927668277166112315935675930387373579323727832393325741616,
  4178981296687711827185362252676290823821419965580559957206153627184689412967206014519829185055,
  181560433134974958306114768173520847680024913486375612393202952399337568041545939816845415201076724600242765000812952378546984490,
  14604531423567759832390742524999292619023818998620886223505785483804925852848803551005798719007,
  284889218677037840017027276028813879224450150358327310653396202596791107615248874053970695831008746054005590882475754055095786693089959176884793229923342494991925,
  4487146999967348849872781013551159937115852051629386688769443214060464050325356006543673798755498333730,
  10291265434169116063322154540839200891959370602238774202420919258673839195906546992616023555598938352829778749584912422190343587218680733688667404365504896032346807514628627835637856162711914011543654794747461,
  7928102506121443320572789394271996788558685584776389784704991231895533620339519435489497597127592782830730596969137536584538161612939241266657509824128695470885066268259386938,
  11050162118552898505866361351941466767494972102840392407034932133634861251349465931197412641827094946349116766718419793224087062208477861474691943144680318856368182936188746443845749576994411406572001039072987113855560,
  13452687837762566999026392675591491753337571363298075192338864331967644044464433178784461412313239394850,
  14262237718327892304211401817768904306064339956036453455605159555248086701248577345233622558,
  16537426380605581416661236550902866442667832906653670534743589281021462257358189321214261661446598341596300730363713002225179762507993343973002228838172256912071732524544338490924033304118955151874602412358106948198557427897791825204127406218908631528437690262754213465,
  318596769768786847595938172844783640154454106805100597750236409965330811031419203301673651310597472177938006271705895419976841479287418454574,
  29749955927315033609961384246797076849347002755651810518532589075470042482461159173928670128802977075012353667745889538204503422493027029565644855161630405106701323422159194013776561725,
  381953726236126465404482676654866288237473884086782873548747980547370832528321451216880728851796154927975857031196329735790134175951914521912596564876925444333866985147943960749129708515714860399834021149043728814535096498762,
]
def zc38E2Chunk_12 : List Nat := [
  3638008644244515372145160,
  3649828431581422741882376,
  9088422217486481389543400119284235,
  5173328270594455336633972752138515291740114804924743590065537467690491810841427237447930480756948394237446497190256051752,
  8313218013458798565723530348749184431547035993375751285895278273121196594028191993363447424722116665815849814396984842882602293599449962123032843948073880703537411909227480547853884,
  5173328270594455426208541359158497087439280848793106693811205174407687027353226779672850623248481724378832484643368868392,
  204418874752974769279133675979510564509425198927501746975743403162546886882784596667907516183652806464593290681150352622633539392170936359721519,
  219470670833276224372291237034834070503962111421865527382575328745994426610923274594811167280831174796075718405029531478503637546,
  6876532768659712740988113770247275167017807359404802172733832280473503446371485755186110233391885871002386688444650282781032760766249010630875240709335549492,
  9814515527886501372644571820105744258841868021239065363331717737840499111086413376441978030775965073423174619278824255171149813860588773430507091870789428741785819544438007199220268303478208041638912579,
  6876532768659712740988113770247275167017807360728274804824084372906821326592037014457028469813089220571619353139441466522722889437842173052031282698635970100,
  10538255804589174844279445430505786795792830017706858353217409496743207844902560899040292992268468397175992814258214091614698218358468748957750469265019671635311347654158617883047465924491884681001286109361084998,
  10363573735696361918593166212382716090372016844433281094562300742612503,
  16837878342937720617863020686289736022849267494757749719673848330132824615757531970729559225748213431447479677477,
  17756925903532175528804177073575174398882109831246288875512493980138299605634488099065095311873855640710871846657358144127781316503294129469936132293767856332511078301402275475076420800071932870890444903653758075267532592485430761857982132482957046107890477035291834644984497756,
  10050063900555777488258607849951914636616225529467480887516423711123828597220549484733006453295749907586397203301301852865337211333143546342472213751413588901746859157718244007868889200516991576721634368068,
  12149781738158790020489008382822144727943354767805193776010472562123598461687591174376155832575487447706069184915077273821127049675315296284057035529992753980216646330842420866937706939697134304994599922812448243470523548525659724,
  294246447491376220520131661521200604651546810227450322050843428621331293335441797024322632305761381549377741643184016109707864047327053183656177293983732022967634013120372518305814522745587263,
]
def zc38E2Chunk_13 : List Nat := [
  3645077205989259953047048,
  53273790171636872171367695881,
  4081036422546593538836481309219801928919453763032480177769057325893969999157525892080600606,
  4933670302004294761327162988345379937448064075517614843286492403890257320277203642967019289898680951927827742066214,
  6107588007484310622052474711477403734436487966139621469662322452117441694418886252543753854622775172394630988585799641289716897194701356647983,
  12080585248996742342315735769597073980180197342383477269996541636648471,
  21344546587994865532280204761836298898595348119829359885184577245595761964263948892292572233546168476673391124220002144661726241053024544515631,
  209303541978145813343325840983232565406763183042398002035689667459482599841044687838374297409851519138307184654706437441064,
  4487146999967348855708383651289389390724474124112487667391897339677504395152897038214291873296647460386,
  633956737079904766460515379433475407642225609236311260133998782645448300386473483105946624429215488134800074015484504705697338526088122092876471387414634457623894333834405556373859943432548275149812085176157381443952347279173997064478042842704,
  12149781738158790020489008382822144727943354770143567511333657012110675795143426098176563620872471580443193936087177652633562668388222021486370515022781406297858874441842990177433566861349215928538051124192195659942825069450888780,
  27057427293871399303529985266870974639966374138036418556213083271555398614065582629165524460017550584183597817505457588966280051990366210096016925955489649144526512497352249,
  6557972687396729298956092235795052091979771419259991171576019322677013666852790670854824776675325711303005463118918784425803191655560402736825319294514,
  14262237718327892304211401817768904306064339956037840446459976297176880301654790154773071390,
  11050162118552898606299229716290566056434881524339839895631583060565175919295389101393243664215769479431002196095743107082917598526889337864527986892762789746702424101334249534854963879599931337286040954938410846389832,
  14262237718327937429414607500950162650317757383782048684673925439899040995018515708212418078,
  12149781738158790020489008382822144727943355065561982471986451866423795003069748217257103335062241081461692949653638314557503400259353821036538457844731774164485150270792372388469707260983469714525481682394411715338021000393524812,
  12441376499874601088765993916538699520984675373077008231208884171616634887634918135265967587632662589131362096355452481461096109868494029782024235233678838929699118172881785897744582722741639234605315357446889831603477323471995633229,
]
def zc38E2Chunk_14 : List Nat := [
  3237500419,
  47316630819332,
  3375754207853307925796480852352590043967410191725742800424858027542,
  3624688480516086015905721200671158997975517219477597976478464014873232240153,
  3891979620501130660059502094044120286680244166585284378402695048048347514291185780252,
  5688134736021499498180830036447637884666420999150256724507919696717042105077873149446319591697089322674632090853984927925545721660972,
  6715364031894250842834123592105596129892604110047435395857099618139215027464458368193640988884958984651541470037898072652405081364913700627386216084003379,
  161241583584808740456676389097058453879835008656813333613734854737626609536544170603185693,
  6876532768659712863062142558316130437010026608372542231548823101833461898599711946681724335470348280055910131817292431189046810260232331929915366755243394612,
  156445177272798071662761204364727759666828021739330406502343120405,
  8313218013458798418145085042473206578810495494759146864499038860383749419610424821607475162428838247278301406762844731247331393776586941545472987479495696016338103563504310349203004,
  11586935095513659513279727442075639070740155225304830147300580852309453154722634520622239081486145909580783377499060560373735468136091453437133091947712690951867160437673079111010208472437109796020518371412078929637063788106,
  6254170119663934074274048736689630053029184924203397571310315112302851856017540095591492382245147243383695450755985908973399189792343080862484016,
  5297488287111278155986992474219534478858956898727308841087246069042715483353672361790186385177031143336956402336259185918505,
  19523946504490481863666034308914780119217950895278819748273862882327262812991954871087562890143009396295250117898362917577747251051897180759594368873078376336425365212727809053442239872590457850362852341395037921202565227416957312016758255818568322483410259769160140406895272168356157851232,
  807545647637395015892341608079026191130746622830305688513193575448123070396742937260175988826205431662912929160213347632449817666187472813145090042881634145558431777519034037998373045821,
  10050063900555777227176648594445871712391751763416731708378398811781020396129345983468235247299243070392898074481472581648113711476864197964078603003403350505958452985962930843564513447656019193006080919108,
  17756925903532175597993451824168658324300204074340669741611522593049520328151399831594991312430758779158512352006748386488717480725645140269679883012489066838805259051222282041609976531762833718082411425704137975836377778907734026940000585096490462060883068634074039705288055388,
]
def zc38E2Chunk_15 : List Nat := [
  3387057935769093,
  3638008666792200328189448,
  4178981296687711754808232264274608797863536677077705857016663867819901217472637900512059519519,
  4594838527966565268031243859744081248165841956415095462273041084262194824157008724536537008464009097710115,
  6715364031894250898073866638718365817493570782813281861701630926122959100623734096850127971340432713144047812676510994525597033403176299902687310805272115,
  4594838647682049147928070171183685595616497429889379787834038660727146544027382420721020348603391387772451,
  279651040284146694907462661313386285282839020667680679328060872658934731629237878046699438243944830390986501668,
  8118377177787309342842990205212834434151329332943717302147469787034499445968113635854776503833963808654663853128930742225400996702711779754683547398457284924497718117960606353979,
  13358826296046090175627903435308249801543003764925226333761026148850463611878094176605364708158341734680614002578085238212748901489512966422385295970638485883852705900722664806627052880174780242937225401639761609709511899763668463213571212880,
  22381379283053383676696191932902419409624378218897308948398691276358462422716061156082495313722577867720628945806529614525947869987359947090395097649,
  6107588007484310513628956736062814029802054996246927039777858391914123244822915496497432265820276908818992640299765845794990540877925323616815,
  793989083469017795361866226331128682883289522133951673585980944761149960034556416661476687441962368558792300636231274192500049917104548086831752561326164817831533409819201089373762887403789875121496456202186924235934127907691540713241458763344,
  13679438127151196227317629208332665543998493869723488104863179904971126892216118475391878699182447248105550856666914998554300644229589302427870725313484575954135650251883454261125825403347266773275080719896576604709357052795965280828826073184849,
  36828661609398704473175901216085277903827307410397660358857001036634566429027323377387752381329435332776202286412031867885780388790141281150967829291028384200064985561130112889809046460886341781636248601127552582,
  16149830029036980275854309250985510879110833985802208986126510335578404561269497297930770684500981261145054165042309381649630555787820530413169883371454358286892855450243837801558792463507646305572154154126633105812695602460973750381288151426989861534713070279984728,
  353013209124654538981737585877338099584241979817891567326400531381826945245442992550147515118885579874193071188489009288427417995873625434455799609415811866222165306237324158967554850809997514034008862259406335551623946635850,
  6404270202535868381138996938473801284113719619744617767662107641159743695563433439655291535564762679941784026794967271520328001391611424137069548081,
  1361435920340043632840871960445353402955388448381233796896136863105384093199269192927763491163042215761757006719279311915935574246901718068034633851183101872691975514347007336113214133526743514940110197758663818694335336656160705812960909903,
]
def zc38E2Chunk_16 : List Nat := [
  3641556183714190640290312,
  3653374822637591077062152,
  2998272037627199095768408256230560332456798838142481,
  101601841891114996038518184457,
  5688134587820908680830829161842978578192118689619332494021268033641053410305554387715476427605637589004203926119113055291576808375852,
  180319381411060865189526468038149192225228306160316334570593238788630,
  156445177272798071662761204364727759666828021739330406502339970581,
  6715364206858626602407007410350971727157874081274457772040898176815436596143255343839830592559353324587681727774913761160921012314353742897833806284786227,
  10291265434169116147976814438350760587895014942174700428816817880190240430830796628455632704532198456730235426036730010233676794401346725561034386973100419582870917718828393189834210292331909517937853202112069,
  5964441413558897140910867519208663105606379047086280086721671024217547331084529506918105857961472936275494005573692084303075801664002726446,
  7928102506121443330883406785972784746115797943445428004207659816322632373314767502073260102923929274899299176110172339589352122592825267993816047819699674417215676652223202874,
  7742287603634222006167779070091605588371898972779280772335155554413095664287119850754288383406197841972085254633660893430417835416549558138262105111768439761416051588979257,
  6404270202535868492056625906370181174303154890016257158595421399169896537084995527009515492496796255959276244302847520740219764626359457932065194545,
  22918532385846624125073052387630720574413341153763457744628291250330543711814588974868218398283362489756569723523363247765013848945595083808568426628658,
  38838850064339556940985465476817167011589545773294126312958363732076303889886214845239947766555132253209086859109787734417221566397254658627691113537428468778319568888147645702908886286514627216791597958552385795768870590042858343519532112122254692016716150071181437466211970901873104448025991706782498061634987395305331343657299333387139492030796923342501732408082962818103933,
  10291265434169116147976814438350760587895014942174700428816817880190806437816672101978245988235482123901616161210559847843655132269988269315928317657022421574818913196607984392489742296332087868487536758922821,
  12149781738158790236175147832693590949303169663518787140133507933522529224937719117065063566926334380876142952003739242831478460436068256295309745350860853817954606815504088122372221699564292118368759581362492820619688327472219724,
  47806335994631551941687598661742917173160917817668811024171785175846223690363360408064111188163147787456974769590556127068762628228131154648071865536064118066485499405451512786377220876314611890848393084309738500042028875655885333089114624199249,
]
def zc38E2Chunk_17 : List Nat := [
  3649799572472129598260744,
  48317190825935184128571873801,
  3658101805313377315067400,
  8667394845472842230544299529,
  3985387131393157828684225291643387606576669522306148866720912945831742333483500203264541,
  8988967327164568420384450745731310021640754972734993,
  6876532947823233640864775217843364782302577636627660860556326612947602439923828378625772429708036371684743632361686925952045692465932656314217254030627833396,
  190379912734939501880792599152317796376929803683889794140815179015087789746732075389388498089884227574424157553492442353287282924636716,
  9814515527886501453377546728468666637320532743620586804215257530393829756575390461402542786152075249414668489491205225213696283723208165703806292508221072752829473227337258521200128732879601461256462915,
  4933670430547816824155852640252126828616984427902119848479715674694013053997416275335271031385958953975424309265958,
  13358826296046090065739872273762368695311029172236618125770164585252480396286599103869123186996148714369989483790092396263646349183823025833845921199846303686397490135416688206733039484298969138832028604054407249898746981127463794786877572688,
  19878658082331536698662861301806730975789972449866022974956531732939890021908509457192267757404924905967194128622327527274479047673388,
  5964441413558897089265869843186979344396996209413052684250680170180179678914133018822889302388575160981407105072311468228367903917726505518,
  40493541674961449455887207674473701822466487951205478808628849508603791543247835903051945571521547713643690423498946846398102856522180357704761607620717178217773271744994223630098010969072510184239516682608585660986187318858,
  680705863209265377685607807492951970860906865080908099488018337291503203354671942677812313761268797118910589348721336326432043460947331800739879794206400246822331007994619536056603201581801205927413101594290588062693147136621724821383299329789779773011,
  1587999379928630289752477973434328374831677229813724855396267203065100752643626728620564503641663695338224384199140146814759178015282352203061918698661019681323287357367530202794082686550428187184330354107123090995515222279195931571340145418396570194,
  7383620837816450124900607175914388264057063078191110130525828317399729325725484442316894150176801486673758501556051331116951514206765587801309247289525525420616537655,
  45591674799567748967826460515730778859291951959294138931438241172643874826777801902832137287295482432801222581472927214688074711063510088584968438659729116503224849133922112261178227306666004076813119015035379887899174470455109402646908495,
]
def zc38E2Chunk_18 : List Nat := [
  3241698819,
  9758619049086059222550318024024137140274702,
  9088422217486486005736322080782859,
  2600586513274922225112973688012299,
  3711681100753869852866787870311301837855397405631533745720046315947791252199962,
  8371628194269322250396433049679686302434830,
  4594838647682049147929859012600152593680642943738140024691555346077320216221191245443440071666574994079267,
  24031823015021467055439508081284316574553955503283159644892580857359776526556038746396956873666977520266340925948974260649191063742776087826853158433251662388,
  6254170119663934128427753819821743124624314515677543228214262915889694449141373948054507348072186776571021062563893491845224411655422467375105584,
  7041569738570991248245530091586843625368911818054245529417897676091455150567815840244315764781661620734759243310436844227179559561285421423428636601678947906101,
  6876532768659712863062142558316130437010026609703069674340848175249741716054719353389827674419434263067095076251824219140263121998337952958479258290283873844,
  13358826296046090065739872273762368695311029170630783886921566786899325565603267625663304498124050323262488948164425620359895487392144594025364405968543496811171895564596683665725448508817097946000381843682469530241338466661016995091936446032,
  6876532768659712863062142558316130437010026608372542231548823101833461898599711946681724335470348280055910131817291044198191993518303565525827497288308626996,
  33495472607136166037140266067658811065327706647074283281524004484376352073947894839318680516343588654104862406384964051112638831875106969582569134124935287462698729932065189847815057876768090700645954,
  239751536560536544088194270698354589206331186687628879586533825844389549139993796932631554471727447364252855611745638951,
  8313218013458798418145085042471982300791079972227123616524109466491023522525287544653385149587377002566384906262653495676182272584837692435870700564465870691143923008329418994091580,
  21982009550606208188417336705068104486240156117607384162072444159716684073218525603321922538648013326821065340795522212894356641979950672747805965085693658008201591817226303699512030874056866982969516524227893898599468507008335332756346511662763593514217966289374809630805411668644901141702586947816217189,
  139786107012886994425968530459606043825086049454619080314557790659914963689975072041184897312111916574065698402327884642054683718197337506467753481973670409535603459382250339348655454449291593936406450481971591303045725096001829360692066418618529930998030716538311727432272818028988067598240353535845527533845930327112741149314252232908794173933541227736364881710702310446959023557826561368587455936133054419712055319942739525385322365134831069119064694453992832217881054474626232126381697843578972064012596005443584700197382678073717713587,
]
def zc38E2Chunk_19 : List Nat := [
  3388159598030341,
  8667394845472794904273414665,
  4081036422546593545910771314680129811040078521866438077500886726092683207129862362818938398,
  3711681004048472112426219394748124968512565564515675926601788781769528002479642,
  3070230646523082095276763125495405978518959614616148498,
  6404270202535868494829295723062130098240474805582819722172639427551498542166978071147319241864931099168872583487342152929112309141367269238296428081,
  7041569555107546029698702784560749155444138477159220120256148815962747789162959839036214384678892765461628590435984438104372303845674618360524425924742657771061,
  261343344735266410090563181897139170796459604264550266750826982172856188433699917283379427873201256415372154900452997692024460760619900042606091700377863438624745041068184752698,
  4279276847808216948091279584676102966224627528726212970568445965402588210252589782157608413566496,
  12149781738158790336117729962378007077443729726769767569530649159805826719624671783500014912651588810218094380332377626525473592481251628492006326930341047742715841970971887943573837156644491917505814250081440657459241048407541324,
  12149781738158790236175147832693590949303169665869625647037687108652317325583316327419309515786288752105965144246597529425010910236674920931603441688940200169415873416697199660308394054352725343327890022971064102423254585921504844,
  11050162118552898606299229716290566056434881524339839895631583060565175919295389101393243664215769479431002196095743107082917598526889337864527986892762789746702424101334249536241954734416673266079717256644471136721480,
  8118376966268357974339385106200375421432652337281007115132107688594918548855656243518991625706242185105063428794736249143085508537790417130079957409340380875056394152124595585595,
  21344546587994903442517903063102365075064209433052183822382512735510751336640295549173111466954799825098896142943160703947540165613645522040367,
  334164870487045280337255074216737935298612844279880478379748785967674194590054116543375324907760785902899890284537048685846588795300245757074834199298295122106933,
  6876533302644283411914619544803756162770775014155973629538502306983489789757428729237118720242555616083007682103693502926303748196277620753814375207595410996,
  8313218013458798490166237713591062758955212063625534116479376674490600011414128665061566070823185952406065939745283351611580469101469748790403762615214128060791296720958873090917948,
  2208690914775283361220495636149321013251539007075496073601023640217491126821182732889856885377462152098876527677036790688075886897968150426660301479693339227338910226981388496784898016121151494236473922423292548088211249795617219907879117394182341190792178080549184777292389023249774040286434909763638068380028004288843814535908436029053552,
]
def zc38E2Chunk_20 : List Nat := [
  3645101417340856694741512,
  2726912532695859357588373444665133298189,
  3375754207853307931648196399257994999010106733457603608735463245334,
  48317190825999435190057833993,
  9088422217486531014735219521080843,
  4487146999967348849872781013551159937115852051629386688769443214060464050325356006543673798755495183906,
  6715364031894250898073866638718365817493570782813282127624653640711543835795364226375784287146466031514767256198868215660450272691164505230499162531465779,
  7560827737924044927898221748136333582394432591009056310679103441466701024755025279627599074666363827533500169197685983770508383635191064286678356083715588387355081316920,
  3296635054498393427084213298804462010299337934501460799151228437,
  7560827737924044990092643298328137836973048778573523350341336576867281127187803930805491235460151972287173284705282885805803819906336879228933386688986068085650445305400,
  11050162118552898697196478644744281225433705664517917365091352192551282227198805407211001363238455837659508062302095572183846787446975021160332485995218683458077138347968718048028754071704779667960055464708958287043144,
  289841822840313373691990025107030906017559251479261302425300185506302895278964658371586250963411732291061630073125636806056946442736783805384239,
  6557972687396729395489474156153117168009412430068335500010744613081318858394500917678516658447818806500123424654384840760891296254928800422418198824498,
  15681496209406963030025170159507106055460372511025043858123573779933423545422629921074643351090697868834,
  24031823015021552478387595419888729430903083023624667778945132650290023519602602539827567212627932989668378846697500259411108161249142726533384324978223089204,
  108443930263751855952726889890973005626708883439516206192622397755362376575064502744718919175262459442900907838036483726602687014628403907336880874929490855439857667843900274641148761154691953368469314728274200043707278386828760050620675923818022936918209601721622977281868500363878218022454221885609868502764869630249554565890240326498054554138334096437431718387910266,
  8313218013458798490166237713591062762061717273353597294079025860783105930067130465243850955377665407396362844077437952512597230360330745223948065068749350267115339796217414478202428,
  10791173943899315040542152120837925678891044205641167814444612734931587496159481942429304531461217504281753382756328726024038742460544208941626851596158140773149426463278035168536619751147673998962167236855177308743,
]
def zc38E2Chunk_21 : List Nat := [
  3653341347334281832171016,
  2859375035884093375938804870825348217446135311,
  4178981296687711828994613726990753253095448275386059837904865964055197724076190066268863792671,
  4487146999967348849872781013551159937115852051629386688769443214060464050325356006543563339618343459362,
  161241583584808740456676389097058453879835008656813333613734854737626609405795745384110621,
  12149781738158790020489008382822144727943354767805193776010472562123598461687591174376155832575487447706069184915077273821127049675315296283806102931843587223967459393231601567781559618823907103744283721169540225658969045296219724,
  3219370170408587331135673699248824515674358975575150716519956,
  18513443025137797648704481592221866339249510737011230527382839222382651662368801848210643750992533663257205978615514493803049,
  22918532385846627086486828562873735537445858001424421451947551084380444835240620158702689398327139617770146925703889013208537917103637677932488605828658,
  13358826296046090175627903435308249801543003764925226862759819318020071288583917236445838455129822869075524093688050564057346867248964173512519378326658529742455773749512294386219644960466285661301838226767440167740159994408679776695546283600,
  9140479870034848762096415020961935294159252889101008702269995147729133960395483729804440202333103166347993231599188160042564214290380791513217425034547731761053114201199438304676578577335977536,
  212942140863014145758031388576329758072286312653557231643594095022455502732577944986608601915392078187042,
  206966607194049524135383493043769342609328602689552026007140566519880207358949359796936378075453227845671156207725839911,
  298758520152813398112824082028834834646593327386117036496777659347183700799632589582263051959804347301358946874989126235031482635390463003509639305183062582107240722485718155741353003802696255,
  17655795121324292453463072797248708009824280895498607725195644935481232290175739585406288589398538158359509840251390503,
  32352471285503009849473843432501187452282852142263110004429019895675330130531936497534084358012889344948095338380624329263468202338342509422552722535716757936335201364075626581371654424963845372963126629256805554759,
  11586934793623724304311494791391379430240373350877541860867159061445716426421618946978920687463575795200330795299203302786571390301758056773194244293201201952208234281930788031104647731482794689393199338881731903841776961098,
]
def zc38E2Chunk_22 : List Nat := [
  3244848643,
  3641556210769873270216200,
  74052398387346344579789267039951371,
  53273790231658674270476703241,
  13927966521804580528631918454169552439712351797696005080705438121609617092942050505643549,
  10050063900555777227176648594445871712391751517118088843018561783837706802266565709092113272321536273716405837134984412361298444034786795860109500733379498874910674673408785093699373614789148579123551012420,
  2792358506233615203450942973830321595749902,
  8313218230054204767071222367591630162201924693584032049150605907556379484622864816205866653555184773212518445306280695002837999716481492912297040057781268231211281327640345348933180,
  14262237718327892304211401817768904306064339956036453455605159555248086701248577345230472734,
  11050162118552898697196478644744281225433705664517917802668897966037390433143329376889610023364720118677809641969704558983242891108657204437192125716963358028661987932603981928746974319558257820675303266421463777805896,
  5554818933418856133623856603362283767765740907831379388692644564102591221001517956915294809110709581406099929117023295000339351083,
  296798026588480894660597785709599647761980673514763820701521966654178714319959656847358897475928772549469316896641622958915885983888434791100183088,
  28371768882098233656021352728792725927206588330169979623237271329858254756125961262121706891729401462139176428322445916766542828942122058504522720065432561389905110564752760522299,
  42460555955364301410087963940523525853656507626156882684011454400065348468779737655140641427368589040893096008492672698901814203450647932795906800214508044902073878200297307926177396629597531632834221778044103865503248795492681292,
  24608586767382069737868897709966058937244757016191659805639815834177376896086024945370405339736577487787576592338746387375099043212213848758303416178762395209269,
  14791386702460717842899768417718225507128429556887456862962834784516821866397883102885593432403142246557560345728550,
  6876532768659712800562615135239992561718672516751468234586029779225031653043730827200054472099656322447070850143538404558905602824679337209714587953346381364,
]
def zc38E2Chunk_23 : List Nat := [
  3632098779888491931108872,
  3658101805313377311917576,
  2998272037627199173657936692106301322574682981483025,
  4487146999967348855708383651289389390724474124112487667391897339677504395152897038214180286060562487842,
  4594838527966565268031243859744081248165841956415095618783136284030852210135097817425648924693015563958819,
  6404270202535868381138996938473801284113719462794067498979933821105867108676103647040305876538051172161834955629566947725632005153455781406606771761,
  3296635054498393427082929868153360919540016605025882614571634197,
  269936232678884057041248330014786595495007235071865192079264843376635476275314258757593343931633729758729813688551668828406321297154604,
  25199192849799197851742385206349151721134833532617570357990612680845656193232954028291684132924846750028846169057483068922286223914816734053049551467854084853204534,
  7928102712682919280117021089850386436759875632387601084884885408792940106220497842799502478353198299902111076416824042406174997351712912506418129335740263236150948665151718970,
  148491258279701032571700682172798762105304376170305274333259002822128355513881,
  52563622307462957519128676737131985540792842642414211890691747201797630044643981240427618602498125162344005580713228562476680721722974867170921821038239459055524241719374205869205027584766147995930273797841398695257886289388118634308128463062741190826522197,
  305897469300217477256903058420930091234976809842824620129992270370952020437777616240656769384136526747980765660347285793404676408231093298313883803496644443126785868843576,
  32710422467906354048374565269089794236547913867607385887751458774349886573444091665584890777093782962210441544134471642159436372678616509786043514611761505762535627396256427794376574391976158068289,
  19992521741490192958184116424676359631522581394891915659565090257860665228946649779698629919383828614222765801845340278251144546573010883087162446038579642574403672280006198570091503984563795848354457956299190856594186577797426031908124233643127230806878555586511911073972224027970934415348321,
  23768842019530661235023268525943978231800515304197493248918034173714455438732605583775003148061966779222779980921180778943129474327530093476692858592675177828072332288489162298,
  10050063900555777488258607849951914636616225529467482745274407048568472376073190457742880562587071791025581861486751323100384712587042588793269707266707364100631619569238220233516646898137709450740153452100,
]
def zc38E2Chunk_24 : List Nat := [
  3391463505821189,
  53273790231588790410921646601,
  2792358506233615203452030081877320256194062,
  74052398387346344668827718659343883,
  145700925283877245767750967633656933593403568248572206610,
  3891979620501130590968050308781311659015283619875090006205880372565496985472589633052,
  276338647944146225881397402374103598877338762098126825331037220813348359701061865644011292563221093530043536939449436508712,
  5297488149088722356437546351778301017537823589164141046411834267553259978046749691948772497581473520570630533211317274769961,
  20844283777338775586474028898804804646211649016028468631993014609886464659187967620420387283228296635305653599767878454061305158600646198830,
  3219370170408587331135673699248824515674358975575150719669780,
  175307535274799962309007024259792075621873424376010210572236578284766320847610263913044936041938464,
  12971429640245256292696130509149205960541624943090787391348627090626850346505754,
  15040701282245088749286520656938922036854965274662331271170475363609034210349795909179864194276380099597390932736592354524654651452026007851053166307487438548770481291227693316296069271261873188811001922046411179971150394600042754122608154100675065006545493,
  31195089786440233276724400776948732601688302867514978301764925741529356549686519303879633690923483812532846016058417932662426350287071714197200312244187837374244335830681153936794317548716607,
  4933670430547816824155852640252126828616984427902119848479715674694013053997416275335271031385958953975424312415782,
  15882130537389516464984542790018361374067404954921882429436944716645403725572067606850692319012048769193196214578413222829609,
  238616252169539374082981414339390386550358354571742010104238238307450196965930773875064643226364032877613793230491441669508569520066796077,
]
def zc38E2Chunk_25 : List Nat := [
  3649828395509744767343112,
  9758619049086064179149720218865905669506574,
  48317190825999435190054684169,
  5173328270594455426208541359158497087439280848793106490636556901907302202457410303707342230899024007714901652701586659880,
  2998272115745197358667546603129081908310166537366033,
  4705114652637762712233870184056481107153457024549359357649982437992223887967904444898793872293014927640107556,
  13282743951611162563240721357008593762589392609691292685152893364335448476503152155,
  12971429640245256292696130509149205960541624943090787391348627090626850343355930,
  13282743951611120537120291793503709422484356869047359047885962107383534593186145819,
  4487147116877001121023506026713394274313868165685534797052481431822538279576711897712049373920161176098,
  148491258279701032571700682172798763492295230987047203126836320197851691877913,
  8512735467575505681480931297421253079624664306620680584479680872026332698855157366170887566316108794069631009966019103896819729777614233933021845284625717523807375946478281649328749117,
  6876532768659712740988113770247275167017807359404802172733832280473503446371485755186110233391885871002386688444650282781032760766249010630875240709338699316,
  24031823015021467055439508081284316574553955503283159644892580857359776526556038746396956873666977520266340925948974260649191063742776087827054919916462278196,
  11315366009398168329614676951516935162623886556975598734500902202506104658512319595877092311686264137160793513756221765797882078935091331722326159210511916940030629805029543012197179683890813376973602156927518679897003593,
  18310849835529472445694825411354336159442139000118694095158930788632715864753658379284942100660463599075080752454295015990101304282745607359023,
  183823274108308645278129349470235735487281547838499282560993542311527129649103780092885006855111930895906,
]
def zc38E2Chunk_26 : List Nat := [
  3658063713817151477384712,
  8667394845472799306618043913,
  4705114652637762712233870184056481107153456909240306108096636109274832580639605013230229203139581508925266468,
  3296635054498393427084213298804462011531233228140113171455755797,
  2792358506233615203450942973830321592600078,
  4487146999967348855708383651289389390724474124112487667391897339677504395152897038214291873296644310562,
  13775552345868868607003026099613146397404772748134524433838981003050526479629690854703628860789483642724899,
  9140479870034848762096415020961935294159252889101009180333782673969306158646509606456902147451978447952282641964717180178193956923479209087007707851110749340756196055025631804387910601865692736,
  9758619049086112507194365485605739547334158,
  3456772398905707386196910269428778579567592451631619888457066074571287,
  3711681100753869852866787870311301836468406627469623612742905135260337214331418,
  7928102712682919280120107622278158627100907551702745803147257186496940160966624846841103924732756609441878357034697536413393279794249169702497994060814498672586842112796919354,
  14688184845942469100153406899559750846487348937895458837783260344696136832923691852939142366532366472702741970519538232758650969408781030853880661387684343453635504451842842538614981921497544300795142446848205784121142064338468075725748138822228252821076,
  13358826644101488502415105944962251646065121798088049884780155167503586590489621712573027310359193360936791947175241669372020421919284003150567731300815216837221908750933038219385318576981588675123042417519767999738616147891253803789724949072,
  7560827934916419296379192280387344528706388048412721725701019108971800244184881216000024214908616310398536610113008255357295650658851248183800940598519914987041501218360,
  21110972543008675859098194150821288941593949659838816873900246756578590266871507205340380463652509242103967570628208193630159206652362265993915916492128634108469,
  148491258279701032571700682172798763492295230987047203126836320197851695027737,
]
def zc38E2Chunk_27 : List Nat := [
  3249047043,
  2726912532695859361134764496439721133581,
  53273790231658674270473553417,
  2726912603743764847121123220922709919245,
  4178981296687711827185362252676290823821419965580559957206152335448795536915742114034251068959,
  12149781738158790236175147832693590949303169663518787140133507933522529224937719117065063566926334380876142952003739242831478460436068256295056821517097155689407727429438774716336765911681036474109160271999602425915798485532149324,
  3985387131393157771744748742208922490205212531072138642806014300681109410732143375197725,
  7560827737924044990092643298328137836973048778573523350341336576867281127187803930805491235460151972287173284705282885805803821293327734045675315482600112089835593800248,
  235654838415025613053337247912999086400268876745005124854488379305123688323046895187485403691690172852455986664255573534931722786297616941,
  296716363885241418700607654494031928623518074681144764414277309288015431292826262353443619953430652282223546152775815512594206164523,
  378682725162809630383734661788111101033154397958350008130371729087283246928206825420931684865997282368946185198657233480352601775855356251500035192687182847848992561913695730320461816630745986238017,
  16537426380605581416661236390870520053554804005302823637090314039957549359795337359731676864461838610810272127356834874101524857267138973492079885933137753126243968879609254556319907787556514296494834652663222771726903623019560576145122863184074465002246564137943171673,
  14688184845942469100153406899559750846487348937895458837783260344696136832923691852939142366532366472702741970519538232758650969408781030853880661387686572261894406979093780825990682747648942705324602186555813323344856604465338000818793845167910891292244,
  11050162406457576287536361398399750013667997485540862590662757527270079326740721772209334767261131080942270753810845047178379132196967009177445188058290550838230426376035985815343772876410793883237027624357604339227208,
  1656528298340560171528498179605745921489051911886720206351064893350017329577244430219232519913348192435513402260346991419658483397539546375272735835422753122329291782825798484823973960885703901912220233449251991898650832008852002790278277925374012711847352203979028193170839663618693908162206816866,
  18310849835529472445694825411354336159442139000118694095158930788632715864753658379284942257170558798843738138432384108879213220511752073607727,
  20355745876307398033666043846489067037316063492213321818933336868067524991979251465382719075808506087611218776646994152394825859251913261,
]
def zc38E2Chunk_28 : List Nat := [
  3394765266128389,
  2859375035884093426699186910629649790819437071,
  4705114652637762795760310161919956147621215891421325892806367110727096274444843259502223093260478076497697316,
  94624088975804569094,
  6876532768659712740988113770247275167017807359404802172733832280473503446371485755186110233391885871002386688444650282781032760766249010630733217891885259316,
  10050063900555777405588041543788282121054072853207977037930219608703315554272554008944943346175767415484928653160896719083786103100624874203245303566231290892952386593810913037623550824491887320880608446020,
  7210567224430127071976500506910074133080159247988765859379470717360083350187856877535141225059587306188738102216245259831710421620088277199715929664803469524993590,
  4933670430547816824153931886406762810479784354860734771617653680855683496499257906370523784250521321292645793793574,
  27706805548924052724578775695336122856798584345403882226471406477941239702013469463147847101840169238869430187852950336602053998497341311383745798290981692298705119191544890938,
  14262237718327937429414607500950162650317757383782048684673925439899040995018515708209268254,
  235654838415025613053337247912999086400268876745005124854488379305123688323046895187485403691688785861601169922326779903593912524720834093,
  705343096817114575165470847050875127926975989088917898817640040963399769007911768085540036355920858947703448559262812538026417483845106515814352929456735483536995361850290757136931599681086,
  6876532768659712740988113770247275167017807527929172296032319674303200671046781729198066664649069150087819394744893032142540241292503388851860182611311729204,
  32710422467906349846179437367303235261622012467467835165996991038617497020710486075487783606205971908275325347183805053237189263572689270006392352635828124214994300737136904541071814345603457779265,
  19992521220598253592849993497173367801442651505210401439892274663182755893798691301075218720822417785452200318246629018082094987320324936915293673585204166450403714476506902821385023609347461935072390902040220041496034520270234834494217952991582515057919573003073167409193691276942646708067937,
  19661125301391515749598102784549155218138937522030118360727078367513724864829124509421772002435987309143820649081213621052267411690333323365059309602354,
  18957765657741015808345790809475879219655006651033947075655066285345260977725732573664480102995370395171517407227170936611412522,
]
def zc38E2Chunk_29 : List Nat := [
  3653374782057915428641288,
  3645101448904536998549000,
  68966670322554506984378888,
  9758619049086112507194365370637505206950414,
  5688134587820908533063676893769590211847848117111900945747172794150410925274599014396564717270768592819323594231045657136991838406188,
  6404270202535868494829295723062130098240474805582819722172639427551498542166978071147319241864931099168872583487343444665006185192831169748599982641,
  4487146999967348855708383651289389390724474124112487667391895952686649578410968271836752741225241511458,
  3985387235229787990874244864437331758390097893927559266782340180965727575902867749945885,
  21344546587994903442517903063102365075064209433052183822382512735510751336640295549173111466954799825098896141651424810071488701687748621970991,
  752085491677182741362919665946649565483207463128776930750527955077703176435775065105572332466212503298104674704571578309358859123836711806380273814202876897117525131925040891450,
  416366059554412451320829005496718863501299187443118708490567854272730489611607238427362053209509386971793032904202772132433861430939235941519535515550869805347478361422792747620529943255531860690728085815821893,
  676727773412428909277605041279710983903076329767450470564745863087057172337190086582186354243539843893684033976425282960006185527432971764920295284112706422819715164052618901258506812,
  6876532768659712863062142558316130437010026608372542231548823101833461898599711946681724335470348280055910131817292431189046810260232331929915366755246544436,
  13358826296046089944323984217117166990250011611135587310641241015436374572991152044651158762669574970430471312945167299789363522049501179671261024752015382742577338918141636126221745738835493992515075232000235470912970586047131707159636613712,
  44778144286713115031649766561007904877874471867860302959743202291627992608244475579535387815130231290248341447142911942428994191351794238887366379448773426619540604898363558686268219774056241053100363040308955467572475403685000224908862931041136477021715784427531924885508219371025906782545300874623235069232965875282535908501254598761922133418146213582047362794571128234662438009703949251750531,
  14444713576621794768456805095629848634102574575098858537437390039960695933323621435941717547270506879645353058853,
  17241987423168225912691733384750594522488078189698157693622667955568130441161359107005962293102037916973077719156262,
]
def zc38E2Chunk_30 : List Nat := [
  3636825765946375933003272,
  44998890558257172998,
  3375754207853307990098329674300780848343891292464688683886634342934,
  143211294898301080686199417166422923734923074918169069048565637858440355352,
  4178981296687711754808232264274608797863536779492718549322545163342311880654648743503892902431,
  3891979620501130660059502094044120286680244166585284378402695048048347514291188930076,
  3985387131393157830409661878341027722781354625840403881662362091135854237379041673523741,
  3711681100753869852865342855860788150117035850303567315106566461809096380127770,
  20355745876307395403402236044981350970329484398891624281294358001242400490417762326405631510691451859568496840422783569285907903302808109,
  7742287603634221868724641429699940887085236583116579443704438830251827391353703611207553324836657384937987575552103571292182684489374693889050465602861596915073621094533689,
  344409932188509292594730742883358380852909611310997213995844257703796071771836819080755671953738338904547917553877055138498486317516031321226671141036054065565789312113092737107484476989,
  4933670430547816824153931886406762810479784354860734771617653680855683496499257906370523784250521321292645796943398,
  14688184845942469360901949813510792299994895063771705862098859956786382644462608126510282535000000308779916819646049419111767047266228120262773293735733561469378610217966415272614532618125708291927230860127556054689127109121781081948134928381783146759764,
  15771318387731426112091394586095434892581050045326547019196825687936254503675037447503185561386692707194001485510480252906189129836218701070364896399390867677330571307001500650821747246299894234484649958098268363780982940365523982730878125388054710907755290202711,
  7560827737924044990092643298328137836973048778573523350341336576867281127187803930805491235460151972287173284705282885805803819906336879228933386688986068085650448455224,
  10538255804589174784967534653687011808759738265656219913077026363612683277372402944366144021239978851611371954471561292126933467785878541677635451577567399179975707109775546439435812411886932338802221593399395910,
  235654838415025613053337247912999086400268876745005124854488379305123688323046895187485403691688785861601169922326779903593912524723983917,
]
def zc38E2Chunk_31 : List Nat := [
  3399167611805189,
  9758619049086059222550384893471404335307278,
  90240563369476,
  7796686323610434541847960138395147,
  6876532768659712863062142558316130437010026608372542231548823101833461898599711946681724335470348280055910131817292431189046810260232331929772216938374634036,
  10050063900555777314244879616967365271889620246096478647145219161485572996151471979893375967579736092806888059424139819267548222298846767430334233743420979642224700133515332221950258358887102942804241811012,
  5173328270594455291815099275272214264848888085099953010055444605450621498016152163820948247754567253396584183230311171624,
  193616461498864187163620255487560015244043260273008497498823040978948045407769,
  15681496209406963030025170159507106055460372511025043858123573779933423545422629921074643351090694719010,
  6404270699847753543327208184454362991052470183145230290981477412379802940187443726916908025967474669295370282701862513019054893587043155686756945457,
  219470670833276224372291237034834070503962111421865527382575328745994426610923274594811167280832466531969594456493457346371764778,
  7928102712682919280117021089850386436759875632716334785021186971107765639858529621627690707434951716240081134251685134564480398714452500679735078381148487884858129430907717178,
  14688184845942469360901949813510792299994895063771705862098859956786382644462608126510282535000000308779916819646049419111767047266228120262773293735735790277633338858501844197999469399061555880604696141096542090535288197467923879757965557816496004007508,
  1267936006505082950779117606995025093625661403295801763326057105423308995737944909304160150851162351445999934076591685336023172593584021616759369011207578585196263635854243613884983708641252960022640238299787977666041413362638427724,
  8926249873080906994234780293908139935702395399512704164282868652433475619858718007026861144203020435856784728262596457328717375949992371497674115988106071316484468500882061656532047898666559,
  4279276847808216886952982176881114223707567037421054821907414273383418861023096803114291007854112,
  278212127614294765641628199246888553930127099959304014309957229098428816031631109966738998326255060551610094293230365441387141019200251184130891835291264182836,
]
def zc38E2Chunk : Fin 32 → List Nat
  | ⟨0, _⟩ => zc38E2Chunk_0
  | ⟨1, _⟩ => zc38E2Chunk_1
  | ⟨2, _⟩ => zc38E2Chunk_2
  | ⟨3, _⟩ => zc38E2Chunk_3
  | ⟨4, _⟩ => zc38E2Chunk_4
  | ⟨5, _⟩ => zc38E2Chunk_5
  | ⟨6, _⟩ => zc38E2Chunk_6
  | ⟨7, _⟩ => zc38E2Chunk_7
  | ⟨8, _⟩ => zc38E2Chunk_8
  | ⟨9, _⟩ => zc38E2Chunk_9
  | ⟨10, _⟩ => zc38E2Chunk_10
  | ⟨11, _⟩ => zc38E2Chunk_11
  | ⟨12, _⟩ => zc38E2Chunk_12
  | ⟨13, _⟩ => zc38E2Chunk_13
  | ⟨14, _⟩ => zc38E2Chunk_14
  | ⟨15, _⟩ => zc38E2Chunk_15
  | ⟨16, _⟩ => zc38E2Chunk_16
  | ⟨17, _⟩ => zc38E2Chunk_17
  | ⟨18, _⟩ => zc38E2Chunk_18
  | ⟨19, _⟩ => zc38E2Chunk_19
  | ⟨20, _⟩ => zc38E2Chunk_20
  | ⟨21, _⟩ => zc38E2Chunk_21
  | ⟨22, _⟩ => zc38E2Chunk_22
  | ⟨23, _⟩ => zc38E2Chunk_23
  | ⟨24, _⟩ => zc38E2Chunk_24
  | ⟨25, _⟩ => zc38E2Chunk_25
  | ⟨26, _⟩ => zc38E2Chunk_26
  | ⟨27, _⟩ => zc38E2Chunk_27
  | ⟨28, _⟩ => zc38E2Chunk_28
  | ⟨29, _⟩ => zc38E2Chunk_29
  | ⟨30, _⟩ => zc38E2Chunk_30
  | ⟨_, _⟩ => zc38E2Chunk_31

def W_ZeroC38E2 (w : Word) : Prop :=
  ∃ (c : Fin 32) (v : Nat), v ∈ zc38E2Chunk c ∧ w = decWord (unpack55Word v)

def B_ZeroC38E2 (w : Word) : Prop :=
  ∃ (c : Fin 32) (v : Nat), v ∈ zc38E2Chunk c ∧ w = invWord (decWord (unpack55Word v))

theorem ZeroC38E2_inv_iff (w : Word) : B_ZeroC38E2 w ↔ W_ZeroC38E2 (invWord w) := by
  constructor
  · rintro ⟨c, v, hm, rfl⟩; exact ⟨c, v, hm, invWord_invWord _⟩
  · rintro ⟨c, v, hm, heq⟩; exact ⟨c, v, hm, by rw [← invWord_invWord w, heq]⟩

def checkZc38E2Packed (v : Nat) : Bool := checkJointNfa4Only m4_13 zc38E2Nfa4OpNat v

def zc38E2ObsU : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 55, .neg 35, .neg 43, .pos 1, .pos 35, .neg 42, .neg 66, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 75, .neg 35, .neg 43, .neg 49, .neg 57, .pos 1, .pos 49, .pos 43, .pos 35, .neg 56, .neg 81, .pos 1, .pos 56, .neg 35, .neg 43, .neg 49, .pos 1, .pos 43, .pos 35, .neg 55, .neg 67, .neg 101, .neg 115, .neg 1, .pos 7, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 55, .neg 35, .neg 43, .pos 1, .pos 35, .neg 42, .neg 66, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1]
  | ⟨_ + 3, h⟩ => by omega
def zc38E2ObsV : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 57, .pos 49, .pos 43, .pos 35, .neg 75, .neg 82, .neg 87, .neg 96]
  | ⟨1, _⟩ => [.pos 210, .pos 182, .pos 66, .pos 42, .neg 35, .neg 1, .pos 43, .pos 35, .neg 55, .neg 1, .pos 67, .pos 55, .neg 35, .neg 43, .neg 1, .pos 49, .pos 43, .pos 35, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 81, .pos 56, .neg 35, .neg 43, .neg 49, .neg 1, .pos 57, .pos 49, .pos 43, .pos 35, .neg 75, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 82, .pos 75, .neg 76, .neg 155]
  | ⟨2, _⟩ => [.pos 92, .pos 84, .pos 66, .pos 42, .neg 35, .neg 1, .pos 43, .pos 35, .neg 55, .neg 1, .pos 67, .pos 55, .neg 35, .neg 43, .neg 1, .pos 49, .pos 43, .pos 35, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => by omega
def zc38E2ObsM1 : Word := [.pos 1]
def zc38E2ObsM2 : Word := [.pos 42]
def zc38E2ObsM3 : Word := [.neg 35]
def zc38E2ObsPre : Word := [.pos 3, .neg 5]
def zc38E2ObsTail : Word := [.neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
def zc38E2ObsP1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 7, .neg 2, .pos 1, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 56, .neg 35, .neg 43, .neg 49, .pos 1, .pos 43, .pos 35, .neg 55, .neg 67, .pos 1, .pos 55, .neg 35, .neg 43, .pos 1, .pos 35, .neg 42, .neg 66, .neg 84, .neg 92, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 35, .neg 42, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1]
  | ⟨_ + 3, h⟩ => by omega
def zc38E2ObsQ1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 82, .pos 75, .neg 76, .neg 94, .pos 1, .pos 76, .neg 35, .neg 43, .neg 49, .neg 57, .neg 1, .pos 6, .neg 7, .pos 1, .pos 57, .pos 49, .pos 43, .pos 35, .neg 75, .neg 82, .neg 110, .neg 150]
  | ⟨1, _⟩ => [.pos 66, .pos 42, .neg 35, .neg 1, .pos 43, .pos 35, .neg 55, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.pos 66, .pos 42, .neg 35, .neg 1, .pos 43, .pos 35, .neg 55, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 115, .pos 101, .pos 67, .pos 55, .neg 35, .neg 43, .neg 1, .pos 49, .pos 43, .pos 35, .neg 56, .neg 1, .pos 81, .pos 56, .neg 35, .neg 43, .neg 49, .neg 1, .pos 57, .pos 49, .pos 43, .pos 35, .neg 75, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => by omega
def zc38E2ObsP2 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 66]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 56, .neg 35, .neg 43, .neg 49, .pos 1, .pos 43, .pos 35, .neg 55, .neg 67, .pos 1, .pos 55, .neg 35, .neg 43, .pos 1, .pos 35, .neg 42, .neg 66, .neg 84, .pos 1, .pos 66]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 35, .neg 42, .neg 1, .pos 66]
  | ⟨_ + 3, h⟩ => by omega
def zc38E2ObsQ2 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 35, .neg 1, .pos 43, .pos 35, .neg 55, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 67, .pos 55, .neg 35, .neg 43, .neg 1, .pos 49, .pos 43, .pos 35, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 81, .pos 56, .neg 35, .neg 43, .neg 49, .neg 1, .pos 57, .pos 49, .pos 43, .pos 35, .neg 75, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 82, .pos 75, .neg 76, .neg 181, .neg 207, .neg 245, .neg 1, .pos 4, .neg 2]
  | ⟨1, _⟩ => [.neg 35, .neg 1, .pos 43, .pos 35, .neg 55, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.neg 35, .neg 1, .pos 43, .pos 35, .neg 55, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 115, .pos 101, .pos 67, .pos 55, .neg 35, .neg 43, .neg 1, .pos 49, .pos 43, .pos 35, .neg 56, .neg 1, .pos 81, .pos 56, .neg 35, .neg 43, .neg 49, .neg 1, .pos 57, .pos 49, .pos 43, .pos 35, .neg 75, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => by omega
def zc38E2ObsP3 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 66, .pos 42]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 56, .neg 35, .neg 43, .neg 49, .pos 1, .pos 43, .pos 35, .neg 55, .neg 67, .pos 1, .pos 55, .neg 35, .neg 43, .pos 1, .pos 35, .neg 42, .neg 66, .neg 84, .neg 92, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 66, .pos 42]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 35, .neg 42, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 66, .pos 42]
  | ⟨_ + 3, h⟩ => by omega
def zc38E2ObsQ3 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 1, .pos 43, .pos 35, .neg 55, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 67, .pos 55, .neg 35, .neg 43, .neg 1, .pos 49, .pos 43, .pos 35, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 81, .pos 56, .neg 35, .neg 43, .neg 49, .neg 1, .pos 57, .pos 49, .pos 43, .pos 35, .neg 75, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 82, .pos 75, .neg 76, .neg 181, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7]
  | ⟨1, _⟩ => [.neg 1, .pos 43, .pos 35, .neg 55, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.neg 1, .pos 43, .pos 35, .neg 55, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 115, .pos 101, .pos 67, .pos 55, .neg 35, .neg 43, .neg 1, .pos 49, .pos 43, .pos 35, .neg 56, .neg 1, .pos 81, .pos 56, .neg 35, .neg 43, .neg 49, .neg 1, .pos 57, .pos 49, .pos 43, .pos 35, .neg 75, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => by omega

section
set_option maxRecDepth 8192

private theorem zc38E2Chunk_0_ok : zc38E2Chunk_0.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_1_ok : zc38E2Chunk_1.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_2_ok : zc38E2Chunk_2.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_3_ok : zc38E2Chunk_3.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_4_ok : zc38E2Chunk_4.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_5_ok : zc38E2Chunk_5.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_6_ok : zc38E2Chunk_6.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_7_ok : zc38E2Chunk_7.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_8_ok : zc38E2Chunk_8.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_9_ok : zc38E2Chunk_9.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_10_ok : zc38E2Chunk_10.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_11_ok : zc38E2Chunk_11.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_12_ok : zc38E2Chunk_12.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_13_ok : zc38E2Chunk_13.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_14_ok : zc38E2Chunk_14.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_15_ok : zc38E2Chunk_15.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_16_ok : zc38E2Chunk_16.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_17_ok : zc38E2Chunk_17.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_18_ok : zc38E2Chunk_18.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_19_ok : zc38E2Chunk_19.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_20_ok : zc38E2Chunk_20.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_21_ok : zc38E2Chunk_21.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_22_ok : zc38E2Chunk_22.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_23_ok : zc38E2Chunk_23.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_24_ok : zc38E2Chunk_24.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_25_ok : zc38E2Chunk_25.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_26_ok : zc38E2Chunk_26.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_27_ok : zc38E2Chunk_27.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_28_ok : zc38E2Chunk_28.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_29_ok : zc38E2Chunk_29.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_30_ok : zc38E2Chunk_30.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_31_ok : zc38E2Chunk_31.all checkZc38E2Packed = true := Eq.refl true
private theorem zc38E2Chunk_all_ok (c : Fin 32) : (zc38E2Chunk c).all checkZc38E2Packed = true := by
  rcases c with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact zc38E2Chunk_0_ok
  | 1, _ => exact zc38E2Chunk_1_ok
  | 2, _ => exact zc38E2Chunk_2_ok
  | 3, _ => exact zc38E2Chunk_3_ok
  | 4, _ => exact zc38E2Chunk_4_ok
  | 5, _ => exact zc38E2Chunk_5_ok
  | 6, _ => exact zc38E2Chunk_6_ok
  | 7, _ => exact zc38E2Chunk_7_ok
  | 8, _ => exact zc38E2Chunk_8_ok
  | 9, _ => exact zc38E2Chunk_9_ok
  | 10, _ => exact zc38E2Chunk_10_ok
  | 11, _ => exact zc38E2Chunk_11_ok
  | 12, _ => exact zc38E2Chunk_12_ok
  | 13, _ => exact zc38E2Chunk_13_ok
  | 14, _ => exact zc38E2Chunk_14_ok
  | 15, _ => exact zc38E2Chunk_15_ok
  | 16, _ => exact zc38E2Chunk_16_ok
  | 17, _ => exact zc38E2Chunk_17_ok
  | 18, _ => exact zc38E2Chunk_18_ok
  | 19, _ => exact zc38E2Chunk_19_ok
  | 20, _ => exact zc38E2Chunk_20_ok
  | 21, _ => exact zc38E2Chunk_21_ok
  | 22, _ => exact zc38E2Chunk_22_ok
  | 23, _ => exact zc38E2Chunk_23_ok
  | 24, _ => exact zc38E2Chunk_24_ok
  | 25, _ => exact zc38E2Chunk_25_ok
  | 26, _ => exact zc38E2Chunk_26_ok
  | 27, _ => exact zc38E2Chunk_27_ok
  | 28, _ => exact zc38E2Chunk_28_ok
  | 29, _ => exact zc38E2Chunk_29_ok
  | 30, _ => exact zc38E2Chunk_30_ok
  | 31, _ => exact zc38E2Chunk_31_ok
  | _ + 32, h => omega

private theorem zc38E2_obs_diag : ∀ i : Fin 3, W_ZeroC38E2 (zc38E2ObsU i ++ zc38E2ObsV i)
  | ⟨0, _⟩ => ⟨⟨18, by decide⟩, zc38E2Chunk_18[3]'(by decide), List.getElem_mem (l := zc38E2Chunk_18) (n := 3) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨20, by decide⟩, zc38E2Chunk_20[17]'(by decide), List.getElem_mem (l := zc38E2Chunk_20) (n := 17) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨21, by decide⟩, zc38E2Chunk_21[16]'(by decide), List.getElem_mem (l := zc38E2Chunk_21) (n := 16) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem zc38E2_obs_upper : ∀ i j : Fin 3, i.val < j.val → B_ZeroC38E2 (zc38E2ObsU i ++ zc38E2ObsV j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨1, by decide⟩, zc38E2Chunk_1[14]'(by decide), List.getElem_mem (l := zc38E2Chunk_1) (n := 14) (by decide), by rfl⟩
  · exact ⟨⟨14, by decide⟩, zc38E2Chunk_14[4]'(by decide), List.getElem_mem (l := zc38E2Chunk_14) (n := 4) (by decide), by rfl⟩
  · exact ⟨⟨0, by decide⟩, zc38E2Chunk_0[5]'(by decide), List.getElem_mem (l := zc38E2Chunk_0) (n := 5) (by decide), by rfl⟩
private theorem zc38E2_obs_ann : ∀ i : Fin 3, B_ZeroC38E2 (zc38E2ObsU i ++ (zc38E2ObsM1 ++ (zc38E2ObsM1 ++ (zc38E2ObsM1 ++ (zc38E2ObsM2 ++ (zc38E2ObsM3 ++ zc38E2ObsTail))))))
  | ⟨0, _⟩ => ⟨⟨7, by decide⟩, zc38E2Chunk_7[1]'(by decide), List.getElem_mem (l := zc38E2Chunk_7) (n := 1) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨19, by decide⟩, zc38E2Chunk_19[2]'(by decide), List.getElem_mem (l := zc38E2Chunk_19) (n := 2) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨20, by decide⟩, zc38E2Chunk_20[16]'(by decide), List.getElem_mem (l := zc38E2Chunk_20) (n := 16) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem zc38E2_obs_pre : W_ZeroC38E2 (zc38E2ObsPre ++ zc38E2ObsTail) :=
  ⟨⟨1, by decide⟩, zc38E2Chunk_1[0]'(by decide), List.getElem_mem (l := zc38E2Chunk_1) (n := 0) (by decide), by rfl⟩
private theorem zc38E2_obs_p1_diag : ∀ i : Fin 3, W_ZeroC38E2 ((zc38E2ObsP1 i ++ zc38E2ObsM1) ++ zc38E2ObsQ1 i)
  | ⟨0, _⟩ => ⟨⟨6, by decide⟩, zc38E2Chunk_6[6]'(by decide), List.getElem_mem (l := zc38E2Chunk_6) (n := 6) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨0, by decide⟩, zc38E2Chunk_0[5]'(by decide), List.getElem_mem (l := zc38E2Chunk_0) (n := 5) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨20, by decide⟩, zc38E2Chunk_20[16]'(by decide), List.getElem_mem (l := zc38E2Chunk_20) (n := 16) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem zc38E2_obs_p1_upper : ∀ i j : Fin 3, i.val < j.val → B_ZeroC38E2 ((zc38E2ObsP1 i ++ zc38E2ObsM1) ++ zc38E2ObsQ1 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨7, by decide⟩, zc38E2Chunk_7[2]'(by decide), List.getElem_mem (l := zc38E2Chunk_7) (n := 2) (by decide), by rfl⟩
  · exact ⟨⟨7, by decide⟩, zc38E2Chunk_7[13]'(by decide), List.getElem_mem (l := zc38E2Chunk_7) (n := 13) (by decide), by rfl⟩
  · exact ⟨⟨21, by decide⟩, zc38E2Chunk_21[16]'(by decide), List.getElem_mem (l := zc38E2Chunk_21) (n := 16) (by decide), by rfl⟩
private theorem zc38E2_obs_p2_diag : ∀ i : Fin 3, W_ZeroC38E2 ((zc38E2ObsP2 i ++ zc38E2ObsM2) ++ zc38E2ObsQ2 i)
  | ⟨0, _⟩ => ⟨⟨12, by decide⟩, zc38E2Chunk_12[17]'(by decide), List.getElem_mem (l := zc38E2Chunk_12) (n := 17) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨13, by decide⟩, zc38E2Chunk_13[3]'(by decide), List.getElem_mem (l := zc38E2Chunk_13) (n := 3) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨22, by decide⟩, zc38E2Chunk_22[16]'(by decide), List.getElem_mem (l := zc38E2Chunk_22) (n := 16) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem zc38E2_obs_p2_upper : ∀ i j : Fin 3, i.val < j.val → B_ZeroC38E2 ((zc38E2ObsP2 i ++ zc38E2ObsM2) ++ zc38E2ObsQ2 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨27, by decide⟩, zc38E2Chunk_27[1]'(by decide), List.getElem_mem (l := zc38E2Chunk_27) (n := 1) (by decide), by rfl⟩
  · exact ⟨⟨22, by decide⟩, zc38E2Chunk_22[10]'(by decide), List.getElem_mem (l := zc38E2Chunk_22) (n := 10) (by decide), by rfl⟩
  · exact ⟨⟨23, by decide⟩, zc38E2Chunk_23[16]'(by decide), List.getElem_mem (l := zc38E2Chunk_23) (n := 16) (by decide), by rfl⟩
private theorem zc38E2_obs_p3_diag : ∀ i : Fin 3, W_ZeroC38E2 ((zc38E2ObsP3 i ++ zc38E2ObsM3) ++ zc38E2ObsQ3 i)
  | ⟨0, _⟩ => ⟨⟨3, by decide⟩, zc38E2Chunk_3[9]'(by decide), List.getElem_mem (l := zc38E2Chunk_3) (n := 9) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨0, by decide⟩, zc38E2Chunk_0[5]'(by decide), List.getElem_mem (l := zc38E2Chunk_0) (n := 5) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨20, by decide⟩, zc38E2Chunk_20[16]'(by decide), List.getElem_mem (l := zc38E2Chunk_20) (n := 16) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem zc38E2_obs_p3_upper : ∀ i j : Fin 3, i.val < j.val → B_ZeroC38E2 ((zc38E2ObsP3 i ++ zc38E2ObsM3) ++ zc38E2ObsQ3 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨27, by decide⟩, zc38E2Chunk_27[1]'(by decide), List.getElem_mem (l := zc38E2Chunk_27) (n := 1) (by decide), by rfl⟩
  · exact ⟨⟨22, by decide⟩, zc38E2Chunk_22[10]'(by decide), List.getElem_mem (l := zc38E2Chunk_22) (n := 10) (by decide), by rfl⟩
  · exact ⟨⟨21, by decide⟩, zc38E2Chunk_21[16]'(by decide), List.getElem_mem (l := zc38E2Chunk_21) (n := 16) (by decide), by rfl⟩
end


/-- Concrete `E2ThreeFactorObs15Schema` instantiation on `Cpl_H7jK1_ZeroC4e2(1996)` (`1,130` unfiltered words)! -/
def zc38E2Obs15Schema : E2ThreeFactorObs15Schema W_ZeroC38E2 B_ZeroC38E2 where
  u := zc38E2ObsU
  v := zc38E2ObsV
  hdiag := zc38E2_obs_diag
  hupper := zc38E2_obs_upper
  m1 := zc38E2ObsM1
  m2 := zc38E2ObsM2
  m3 := zc38E2ObsM3
  pre := zc38E2ObsPre
  tail := zc38E2ObsTail
  hann := zc38E2_obs_ann
  hpre := zc38E2_obs_pre
  p1 := zc38E2ObsP1
  q1 := zc38E2ObsQ1
  hdiag1 := zc38E2_obs_p1_diag
  hupper1 := zc38E2_obs_p1_upper
  p2 := zc38E2ObsP2
  q2 := zc38E2ObsQ2
  hdiag2 := zc38E2_obs_p2_diag
  hupper2 := zc38E2_obs_p2_upper
  p3 := zc38E2ObsP3
  q3 := zc38E2ObsQ3
  hdiag3 := zc38E2_obs_p3_diag
  hupper3 := zc38E2_obs_p3_upper

/-- `[机证]` 14TH ATLAS FAMILY `Cpl_H7jK1_ZeroC4e2(1996)` (`38`c / `44` AST, `1,130` UNFILTERED WORDS):
    Direct instantiation of `theorem_general_e2_3factor_obs15_forces_rK_ge_4_every_field` proves `4 <= r_K`
    over EVERY `[FieldK K]` (char 0 AND finite characteristic)! -/
theorem theorem_CplH7jK1ZeroC4E2_rK_ge_4_every_field (K : Type) [FieldK K] :
    utCplH7jK1ZeroC4E2.isClosed 0 = true ∧
    utCplH7jK1ZeroC4E2.astSize = 44 ∧
    (∀ w, B_ZeroC38E2 w ↔ W_ZeroC38E2 (invWord w)) ∧
    (∀ w, W_ZeroC38E2 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_ZeroC38E2 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_ZeroC38E2 B_ZeroC38E2) := by
  refine ⟨utCplH7jK1ZeroC4E2_isClosed, utCplH7jK1ZeroC4E2_astSize, ZeroC38E2_inv_iff, ?_, ?_,
    theorem_general_e2_3factor_obs15_forces_rK_ge_4_every_field K W_ZeroC38E2 B_ZeroC38E2 zc38E2Obs15Schema⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Only_sound m4_13 zc38E2Nfa4OpNat (List.all_eq_true.mp (zc38E2Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Only_sound m4_13 zc38E2Nfa4OpNat (List.all_eq_true.mp (zc38E2Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩

/-- `[机证]` 14TH ATLAS FAMILY CROWN JEWEL (`Cpl_H7jK1_ZeroC4e2(1996)`, `38`c / `44` AST, `1,130` UNFILTERED WORDS):
    Over EVERY `[OrderedFieldK K]`, EXACT Side-B `4 = r_K = r_+ = r_NFA` holds! -/
theorem theorem_CplH7jK1ZeroC4E2_exact_rK_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utCplH7jK1ZeroC4E2.isClosed 0 = true ∧
    utCplH7jK1ZeroC4E2.astSize = 44 ∧
    (∀ w, B_ZeroC38E2 w ↔ W_ZeroC38E2 (invWord w)) ∧
    (∀ w, W_ZeroC38E2 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_ZeroC38E2 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_ZeroC38E2 B_ZeroC38E2) ∧
    SignedPromiseCertifies (nfaToNonNeg K zc38E2NFA4).rep W_ZeroC38E2 B_ZeroC38E2 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_ZeroC38E2 B_ZeroC38E2) ∧
    NonNegPromiseCertifies (nfaToNonNeg K zc38E2NFA4) W_ZeroC38E2 B_ZeroC38E2 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_ZeroC38E2 B_ZeroC38E2) ∧
    NFAPromiseCertifies zc38E2NFA4 W_ZeroC38E2 B_ZeroC38E2 := by
  have hbase := theorem_CplH7jK1ZeroC4E2_rK_ge_4_every_field K
  have h4 := hbase.2.2.2.2.2
  have hnfa : NFAPromiseCertifies zc38E2NFA4 W_ZeroC38E2 B_ZeroC38E2 := by
    constructor
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointNfa4Only_sound m4_13 zc38E2Nfa4OpNat (List.all_eq_true.mp (zc38E2Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      exact (evalNfa4Nat_iff m4_13 zc38E2Nfa4OpNat (unpack55Word v) hpd.1).mp hc.2.1
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointNfa4Only_sound m4_13 zc38E2Nfa4OpNat (List.all_eq_true.mp (zc38E2Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff m4_13 zc38E2Nfa4OpNat (invWordNat (unpack55Word v)) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2.2] at ht; cases ht
  have hnn := theorem_nfa_compiles_to_nonneg K zc38E2NFA4 W_ZeroC38E2 B_ZeroC38E2 hnfa
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1,
    h4, hnn,
    fun r hr nn hcert => h4 r hr nn.rep hcert, hnn,
    fun r hr A hA => h4 r hr (nfaToNonNeg K A).rep (theorem_nfa_compiles_to_nonneg K A W_ZeroC38E2 B_ZeroC38E2 hA),
    hnfa⟩

end Track60EZeroC38E2

