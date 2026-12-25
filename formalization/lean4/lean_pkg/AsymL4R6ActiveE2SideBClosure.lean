/-!
# Sprint 63E Pillar 2B (20th Atlas Family — 20/20 Global Unfiltered Atlas Milestone!):
# `Asym_R4L6_n4e1_n4e2(2094)` (`64`c / `79` AST, `1,164` Unfiltered Words)
# Exact Side-B Closure `omega = 3 < 4 = r_K = r_+ = r_NFA` Over Every `[FieldK K]` — Pure-Kernel Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  clean standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
* Exact geometric mirror of Atlas #19 `Asym_L6R4_n4e1_n4e2(2512)` swapping `(L_6, R_4) -> (R_4, L_6)`
  while keeping `(n4_e1, n4_e2)` identical! (Swapping to `(L_4, R_6)` hits `K_4` at step 3,061;
  swapping to `(R_4, L_6)` stays strictly `K_4`-free with active `e2` core before `H_7` onset!)
* Direct instantiation of `theorem_general_e2_3factor_obs15_forces_rK_ge_4_every_field` proves
  `4 <= r_K` over EVERY `[FieldK K]` (char 0 AND finite characteristic), paired with exact `NFA4`
  achieving `4 = r_K = r_+ = r_NFA` across all `582` pos + `582` neg = `1,164` unfiltered words.
-/

namespace Track63EAsymR4L6SideB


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
-- SECTION 7: 20TH ATLAS FAMILY `Asym_R4L6_n4e1_n4e2(2094)` (`64`c / `79` AST, `1,164` WORDS)
--   EXACT Side B `4 = r_K = r_+ = r_NFA` (`4 <= r_K` OVER EVERY `[FieldK K]`)
--   DIRECT INSTANTIATION OF `theorem_general_e2_3factor_obs15_forces_rK_ge_4_every_field`!
-- ============================================================================

def utN4E1Body : UTerm := (.lam (.lam (.lam (.lam (.app (.app (.lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.var 0))))) (.app (.var 1) (.var 0))))) (.var 1))))))
def utN4E2Body : UTerm := (.lam (.lam (.lam (.lam (.app (.app (.lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.var 0))))) (.app (.var 1) (.var 0))))) (.var 2))))))
def utRightChain4 (idx : Nat) : UTerm := .app (.var idx) (.app (.var idx) (.app (.var idx) (.var idx)))
def utLeftChain6 (idx : Nat) : UTerm := .app (.app (.app (.app (.app (.var idx) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)

/-- `64`-cell / `79`-AST closed UTLC term `utAsymR4L6N4E1N4E2` (exact mirror of #19 `Asym_L6R4`). -/
def utAsymR4L6N4E1N4E2 : UTerm :=
  .app (.lam (.app (.lam (.app (utRightChain4 1) (utLeftChain6 0))) utN4E2Body)) utN4E1Body

theorem utAsymR4L6N4E1N4E2_isClosed : utAsymR4L6N4E1N4E2.isClosed 0 = true := rfl
theorem utAsymR4L6N4E1N4E2_astSize : utAsymR4L6N4E1N4E2.astSize = 79 := rfl

private def asymR4L6Nfa4OpNat_d8 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.id) (.id) (.id) (.id) (.id)
private def asymR4L6Nfa4OpNat_d64 : T64 (Nfa4Op) := T64.mk asymR4L6Nfa4OpNat_d8 asymR4L6Nfa4OpNat_d8 asymR4L6Nfa4OpNat_d8 asymR4L6Nfa4OpNat_d8 asymR4L6Nfa4OpNat_d8 asymR4L6Nfa4OpNat_d8 asymR4L6Nfa4OpNat_d8 asymR4L6Nfa4OpNat_d8
private def asymR4L6Nfa4OpNat_lo_8_0_0 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.id) (.id) (.mat m4_0 m4_4 m4_11 m4_12) (.mat m4_1 m4_6 m4_4 m4_10) (.id)
private def asymR4L6Nfa4OpNat_lo_8_0_1 : T8 (Nfa4Op) := T8.mk (.id) (.mat m4_1 m4_2 m4_0 m4_8) (.mat m4_1 m4_2 m4_6 m4_10) (.mat m4_4 m4_2 m4_4 m4_8) (.id) (.id) (.id) (.full)
private def asymR4L6Nfa4OpNat_lo_8_0_2 : T8 (Nfa4Op) := T8.mk (.zero) (.mat m4_3 m4_2 m4_4 m4_8) (.id) (.id) (.id) (.full) (.zero) (.mat m4_3 m4_4 m4_12 m4_8)
private def asymR4L6Nfa4OpNat_lo_8_0_3 : T8 (Nfa4Op) := T8.mk (.mat m4_4 m4_2 m4_12 m4_11) (.id) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_lo_8_0_4 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.full) (.zero) (.id) (.id) (.full)
private def asymR4L6Nfa4OpNat_lo_8_0_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_lo_8_0_6 : T8 (Nfa4Op) := T8.mk (.zero) (.mat m4_1 m4_0 m4_0 m4_8) (.id) (.full) (.zero) (.id) (.id) (.full)
private def asymR4L6Nfa4OpNat_lo_8_0_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_lo_64_0 : T64 (Nfa4Op) := T64.mk asymR4L6Nfa4OpNat_lo_8_0_0 asymR4L6Nfa4OpNat_lo_8_0_1 asymR4L6Nfa4OpNat_lo_8_0_2 asymR4L6Nfa4OpNat_lo_8_0_3 asymR4L6Nfa4OpNat_lo_8_0_4 asymR4L6Nfa4OpNat_lo_8_0_5 asymR4L6Nfa4OpNat_lo_8_0_6 asymR4L6Nfa4OpNat_lo_8_0_7
private def asymR4L6Nfa4OpNat_lo_8_1_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.mat m4_8 m4_1 m4_5 m4_4) (.mat m4_1 m4_2 m4_0 m4_8) (.full)
private def asymR4L6Nfa4OpNat_lo_8_1_1 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_lo_8_1_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def asymR4L6Nfa4OpNat_lo_8_1_3 : T8 (Nfa4Op) := T8.mk (.mat m4_1 m4_0 m4_4 m4_8) (.mat m4_1 m4_2 m4_0 m4_8) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_lo_8_1_4 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_lo_8_1_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.mat m4_1 m4_2 m4_6 m4_8) (.mat m4_4 m4_0 m4_1 m4_8) (.id) (.id) (.full)
private def asymR4L6Nfa4OpNat_lo_8_1_6 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def asymR4L6Nfa4OpNat_lo_8_1_7 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.id) (.full) (.zero) (.id) (.id) (.full)
private def asymR4L6Nfa4OpNat_lo_64_1 : T64 (Nfa4Op) := T64.mk asymR4L6Nfa4OpNat_lo_8_1_0 asymR4L6Nfa4OpNat_lo_8_1_1 asymR4L6Nfa4OpNat_lo_8_1_2 asymR4L6Nfa4OpNat_lo_8_1_3 asymR4L6Nfa4OpNat_lo_8_1_4 asymR4L6Nfa4OpNat_lo_8_1_5 asymR4L6Nfa4OpNat_lo_8_1_6 asymR4L6Nfa4OpNat_lo_8_1_7
private def asymR4L6Nfa4OpNat_lo_8_2_0 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.id) (.id) (.full) (.id) (.full)
private def asymR4L6Nfa4OpNat_lo_8_2_1 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.mat m4_4 m4_10 m4_1 m4_8) (.full) (.zero) (.mat m4_3 m4_2 m4_4 m4_12) (.mat m4_1 m4_2 m4_1 m4_12) (.mat m4_5 m4_2 m4_12 m4_8)
private def asymR4L6Nfa4OpNat_lo_8_2_2 : T8 (Nfa4Op) := T8.mk (.mat m4_1 m4_0 m4_4 m4_8) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_lo_8_2_3 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.id) (.mat m4_1 m4_2 m4_1 m4_8) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_lo_8_2_4 : T8 (Nfa4Op) := T8.mk (.zero) (.mat m4_1 m4_2 m4_6 m4_12) (.mat m4_1 m4_0 m4_4 m4_8) (.id) (.id) (.mat m4_1 m4_0 m4_4 m4_0) (.mat m4_5 m4_2 m4_0 m4_12) (.full)
private def asymR4L6Nfa4OpNat_lo_8_2_5 : T8 (Nfa4Op) := T8.mk (.zero) (.mat m4_5 m4_2 m4_4 m4_8) (.mat m4_1 m4_2 m4_6 m4_10) (.full) (.zero) (.mat m4_3 m4_2 m4_4 m4_8) (.mat m4_1 m4_2 m4_1 m4_8) (.mat m4_0 m4_2 m4_4 m4_8)
private def asymR4L6Nfa4OpNat_lo_8_2_6 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_2 m4_5 m4_8) (.mat m4_1 m4_4 m4_4 m4_0) (.mat m4_0 m4_2 m4_0 m4_8) (.id) (.mat m4_1 m4_0 m4_10 m4_0) (.mat m4_1 m4_2 m4_2 m4_8) (.mat m4_2 m4_2 m4_4 m4_8) (.mat m4_5 m4_2 m4_4 m4_8)
private def asymR4L6Nfa4OpNat_lo_8_2_7 : T8 (Nfa4Op) := T8.mk (.mat m4_1 m4_2 m4_6 m4_8) (.full) (.zero) (.id) (.id) (.full) (.zero) (.mat m4_1 m4_3 m4_4 m4_8)
private def asymR4L6Nfa4OpNat_lo_64_2 : T64 (Nfa4Op) := T64.mk asymR4L6Nfa4OpNat_lo_8_2_0 asymR4L6Nfa4OpNat_lo_8_2_1 asymR4L6Nfa4OpNat_lo_8_2_2 asymR4L6Nfa4OpNat_lo_8_2_3 asymR4L6Nfa4OpNat_lo_8_2_4 asymR4L6Nfa4OpNat_lo_8_2_5 asymR4L6Nfa4OpNat_lo_8_2_6 asymR4L6Nfa4OpNat_lo_8_2_7
private def asymR4L6Nfa4OpNat_lo_8_3_0 : T8 (Nfa4Op) := T8.mk (.mat m4_5 m4_2 m4_4 m4_8) (.id) (.mat m4_5 m4_2 m4_0 m4_8) (.mat m4_0 m4_2 m4_4 m4_8) (.mat m4_1 m4_4 m4_11 m4_12) (.mat m4_8 m4_3 m4_13 m4_1) (.mat m4_0 m4_3 m4_4 m4_0) (.mat m4_0 m4_2 m4_4 m4_8)
private def asymR4L6Nfa4OpNat_lo_8_3_1 : T8 (Nfa4Op) := T8.mk (.mat m4_1 m4_2 m4_0 m4_8) (.mat m4_5 m4_2 m4_4 m4_8) (.mat m4_1 m4_2 m4_6 m4_8) (.full) (.zero) (.mat m4_1 m4_0 m4_8 m4_12) (.id) (.mat m4_1 m4_0 m4_4 m4_8)
private def asymR4L6Nfa4OpNat_lo_8_3_2 : T8 (Nfa4Op) := T8.mk (.mat m4_1 m4_2 m4_6 m4_8) (.full) (.zero) (.mat m4_1 m4_2 m4_7 m4_10) (.mat m4_1 m4_2 m4_0 m4_8) (.mat m4_1 m4_2 m4_1 m4_8) (.id) (.id)
private def asymR4L6Nfa4OpNat_lo_8_3_3 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_2 m4_0 m4_12) (.full) (.zero) (.id) (.mat m4_0 m4_9 m4_0 m4_2) (.mat m4_0 m4_10 m4_0 m4_8) (.mat m4_1 m4_6 m4_11 m4_8) (.mat m4_5 m4_10 m4_4 m4_8)
private def asymR4L6Nfa4OpNat_lo_8_3_4 : T8 (Nfa4Op) := T8.mk (.mat m4_1 m4_3 m4_8 m4_5) (.mat m4_1 m4_3 m4_4 m4_8) (.id) (.id) (.mat m4_1 m4_2 m4_4 m4_10) (.id) (.mat m4_1 m4_2 m4_0 m4_8) (.mat m4_5 m4_2 m4_0 m4_8)
private def asymR4L6Nfa4OpNat_lo_8_3_5 : T8 (Nfa4Op) := T8.mk (.mat m4_9 m4_2 m4_4 m4_8) (.mat m4_5 m4_2 m4_4 m4_8) (.mat m4_1 m4_2 m4_6 m4_8) (.full) (.zero) (.mat m4_1 m4_4 m4_4 m4_0) (.mat m4_7 m4_0 m4_4 m4_8) (.id)
private def asymR4L6Nfa4OpNat_lo_8_3_6 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.mat m4_5 m4_0 m4_0 m4_4) (.mat m4_1 m4_0 m4_0 m4_10) (.full) (.zero) (.id)
private def asymR4L6Nfa4OpNat_lo_8_3_7 : T8 (Nfa4Op) := T8.mk (.mat m4_5 m4_2 m4_0 m4_8) (.full) (.zero) (.full) (.zero) (.id) (.mat m4_1 m4_6 m4_0 m4_8) (.full)
private def asymR4L6Nfa4OpNat_lo_64_3 : T64 (Nfa4Op) := T64.mk asymR4L6Nfa4OpNat_lo_8_3_0 asymR4L6Nfa4OpNat_lo_8_3_1 asymR4L6Nfa4OpNat_lo_8_3_2 asymR4L6Nfa4OpNat_lo_8_3_3 asymR4L6Nfa4OpNat_lo_8_3_4 asymR4L6Nfa4OpNat_lo_8_3_5 asymR4L6Nfa4OpNat_lo_8_3_6 asymR4L6Nfa4OpNat_lo_8_3_7
private def asymR4L6Nfa4OpNat_lo_8_4_0 : T8 (Nfa4Op) := T8.mk (.zero) (.mat m4_0 m4_2 m4_4 m4_8) (.mat m4_1 m4_2 m4_4 m4_10) (.mat m4_1 m4_2 m4_0 m4_8) (.mat m4_1 m4_11 m4_9 m4_9) (.id) (.mat m4_1 m4_2 m4_0 m4_10) (.mat m4_5 m4_2 m4_4 m4_8)
private def asymR4L6Nfa4OpNat_lo_8_4_1 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_2 m4_4 m4_8) (.full) (.zero) (.full) (.zero) (.id) (.id) (.mat m4_14 m4_10 m4_8 m4_5)
private def asymR4L6Nfa4OpNat_lo_8_4_2 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_lo_8_4_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.mat m4_0 m4_2 m4_4 m4_9) (.full) (.zero) (.id)
private def asymR4L6Nfa4OpNat_lo_8_4_4 : T8 (Nfa4Op) := T8.mk (.mat m4_2 m4_2 m4_4 m4_8) (.mat m4_2 m4_2 m4_6 m4_10) (.mat m4_1 m4_2 m4_1 m4_8) (.full) (.id) (.full) (.zero) (.mat m4_1 m4_10 m4_4 m4_8)
private def asymR4L6Nfa4OpNat_lo_8_4_5 : T8 (Nfa4Op) := T8.mk (.full) (.full) (.zero) (.full) (.zero) (.mat m4_1 m4_2 m4_0 m4_10) (.mat m4_0 m4_2 m4_0 m4_8) (.mat m4_7 m4_2 m4_0 m4_8)
private def asymR4L6Nfa4OpNat_lo_8_4_6 : T8 (Nfa4Op) := T8.mk (.mat m4_8 m4_11 m4_13 m4_1) (.mat m4_0 m4_4 m4_0 m4_10) (.mat m4_1 m4_2 m4_4 m4_9) (.mat m4_0 m4_2 m4_4 m4_8) (.id) (.full) (.zero) (.id)
private def asymR4L6Nfa4OpNat_lo_8_4_7 : T8 (Nfa4Op) := T8.mk (.id) (.mat m4_5 m4_2 m4_4 m4_8) (.mat m4_0 m4_2 m4_4 m4_8) (.full) (.zero) (.mat m4_2 m4_4 m4_0 m4_12) (.mat m4_8 m4_6 m4_0 m4_8) (.full)
private def asymR4L6Nfa4OpNat_lo_64_4 : T64 (Nfa4Op) := T64.mk asymR4L6Nfa4OpNat_lo_8_4_0 asymR4L6Nfa4OpNat_lo_8_4_1 asymR4L6Nfa4OpNat_lo_8_4_2 asymR4L6Nfa4OpNat_lo_8_4_3 asymR4L6Nfa4OpNat_lo_8_4_4 asymR4L6Nfa4OpNat_lo_8_4_5 asymR4L6Nfa4OpNat_lo_8_4_6 asymR4L6Nfa4OpNat_lo_8_4_7
private def asymR4L6Nfa4OpNat_lo_8_5_0 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.mat m4_8 m4_2 m4_4 m4_8) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_lo_8_5_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.full) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_lo_8_5_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.mat m4_1 m4_2 m4_4 m4_10) (.full)
private def asymR4L6Nfa4OpNat_lo_8_5_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.mat m4_0 m4_2 m4_0 m4_8) (.full)
private def asymR4L6Nfa4OpNat_lo_8_5_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.mat m4_1 m4_2 m4_0 m4_8) (.id) (.full) (.zero) (.mat m4_5 m4_2 m4_4 m4_8)
private def asymR4L6Nfa4OpNat_lo_8_5_5 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_2 m4_4 m4_8) (.full) (.zero) (.full) (.zero) (.id) (.id) (.full)
private def asymR4L6Nfa4OpNat_lo_8_5_6 : T8 (Nfa4Op) := T8.mk (.zero) (.mat m4_4 m4_2 m4_0 m4_8) (.mat m4_1 m4_0 m4_4 m4_8) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_lo_8_5_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_lo_64_5 : T64 (Nfa4Op) := T64.mk asymR4L6Nfa4OpNat_lo_8_5_0 asymR4L6Nfa4OpNat_lo_8_5_1 asymR4L6Nfa4OpNat_lo_8_5_2 asymR4L6Nfa4OpNat_lo_8_5_3 asymR4L6Nfa4OpNat_lo_8_5_4 asymR4L6Nfa4OpNat_lo_8_5_5 asymR4L6Nfa4OpNat_lo_8_5_6 asymR4L6Nfa4OpNat_lo_8_5_7
private def asymR4L6Nfa4OpNat_lo_8_6_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_lo_8_6_1 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.mat m4_0 m4_2 m4_8 m4_0) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_lo_8_6_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_lo_8_6_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.mat m4_8 m4_2 m4_0 m4_8) (.full) (.mat m4_8 m4_2 m4_4 m4_8) (.full)
private def asymR4L6Nfa4OpNat_lo_8_6_4 : T8 (Nfa4Op) := T8.mk (.zero) (.zero) (.full) (.full) (.zero) (.full) (.zero) (.mat m4_3 m4_2 m4_0 m4_8)
private def asymR4L6Nfa4OpNat_lo_8_6_5 : T8 (Nfa4Op) := T8.mk (.mat m4_1 m4_6 m4_0 m4_8) (.full) (.id) (.mat m4_1 m4_2 m4_0 m4_8) (.full) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_lo_8_6_6 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.mat m4_8 m4_2 m4_4 m4_8) (.mat m4_5 m4_2 m4_4 m4_8) (.mat m4_0 m4_2 m4_4 m4_8) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_lo_8_6_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_lo_64_6 : T64 (Nfa4Op) := T64.mk asymR4L6Nfa4OpNat_lo_8_6_0 asymR4L6Nfa4OpNat_lo_8_6_1 asymR4L6Nfa4OpNat_lo_8_6_2 asymR4L6Nfa4OpNat_lo_8_6_3 asymR4L6Nfa4OpNat_lo_8_6_4 asymR4L6Nfa4OpNat_lo_8_6_5 asymR4L6Nfa4OpNat_lo_8_6_6 asymR4L6Nfa4OpNat_lo_8_6_7
private def asymR4L6Nfa4OpNat_lo_8_7_0 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.id) (.mat m4_0 m4_0 m4_4 m4_0) (.mat m4_1 m4_0 m4_0 m4_10) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_lo_8_7_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_lo_8_7_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_lo_8_7_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_lo_8_7_4 : T8 (Nfa4Op) := T8.mk (.zero) (.mat m4_5 m4_2 m4_4 m4_12) (.mat m4_1 m4_2 m4_6 m4_8) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_lo_8_7_5 : T8 (Nfa4Op) := T8.mk (.full) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_lo_8_7_6 : T8 (Nfa4Op) := T8.mk (.zero) (.mat m4_1 m4_2 m4_4 m4_10) (.mat m4_0 m4_2 m4_0 m4_8) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_lo_8_7_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_lo_64_7 : T64 (Nfa4Op) := T64.mk asymR4L6Nfa4OpNat_lo_8_7_0 asymR4L6Nfa4OpNat_lo_8_7_1 asymR4L6Nfa4OpNat_lo_8_7_2 asymR4L6Nfa4OpNat_lo_8_7_3 asymR4L6Nfa4OpNat_lo_8_7_4 asymR4L6Nfa4OpNat_lo_8_7_5 asymR4L6Nfa4OpNat_lo_8_7_6 asymR4L6Nfa4OpNat_lo_8_7_7
private def asymR4L6Nfa4OpNat_lo_512 : T512 (Nfa4Op) := T512.mk asymR4L6Nfa4OpNat_lo_64_0 asymR4L6Nfa4OpNat_lo_64_1 asymR4L6Nfa4OpNat_lo_64_2 asymR4L6Nfa4OpNat_lo_64_3 asymR4L6Nfa4OpNat_lo_64_4 asymR4L6Nfa4OpNat_lo_64_5 asymR4L6Nfa4OpNat_lo_64_6 asymR4L6Nfa4OpNat_lo_64_7
private def asymR4L6Nfa4OpNat_hi_8_0_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_hi_8_0_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_hi_8_0_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def asymR4L6Nfa4OpNat_hi_8_0_3 : T8 (Nfa4Op) := T8.mk (.full) (.full) (.zero) (.id) (.full) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_hi_8_0_4 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_hi_8_0_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_hi_8_0_6 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_hi_8_0_7 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_hi_64_0 : T64 (Nfa4Op) := T64.mk asymR4L6Nfa4OpNat_hi_8_0_0 asymR4L6Nfa4OpNat_hi_8_0_1 asymR4L6Nfa4OpNat_hi_8_0_2 asymR4L6Nfa4OpNat_hi_8_0_3 asymR4L6Nfa4OpNat_hi_8_0_4 asymR4L6Nfa4OpNat_hi_8_0_5 asymR4L6Nfa4OpNat_hi_8_0_6 asymR4L6Nfa4OpNat_hi_8_0_7
private def asymR4L6Nfa4OpNat_hi_8_1_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_hi_8_1_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.zero) (.full) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_hi_8_1_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_hi_8_1_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_hi_8_1_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_hi_8_1_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def asymR4L6Nfa4OpNat_hi_8_1_6 : T8 (Nfa4Op) := T8.mk (.full) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def asymR4L6Nfa4OpNat_hi_8_1_7 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_hi_64_1 : T64 (Nfa4Op) := T64.mk asymR4L6Nfa4OpNat_hi_8_1_0 asymR4L6Nfa4OpNat_hi_8_1_1 asymR4L6Nfa4OpNat_hi_8_1_2 asymR4L6Nfa4OpNat_hi_8_1_3 asymR4L6Nfa4OpNat_hi_8_1_4 asymR4L6Nfa4OpNat_hi_8_1_5 asymR4L6Nfa4OpNat_hi_8_1_6 asymR4L6Nfa4OpNat_hi_8_1_7
private def asymR4L6Nfa4OpNat_hi_8_2_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.id) (.id) (.full)
private def asymR4L6Nfa4OpNat_hi_8_2_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_hi_8_2_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def asymR4L6Nfa4OpNat_hi_8_2_3 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.full) (.zero) (.full) (.zero) (.id)
private def asymR4L6Nfa4OpNat_hi_8_2_4 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_hi_8_2_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.id) (.id) (.full)
private def asymR4L6Nfa4OpNat_hi_8_2_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.id)
private def asymR4L6Nfa4OpNat_hi_8_2_7 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.id) (.id) (.id) (.id) (.id)
private def asymR4L6Nfa4OpNat_hi_64_2 : T64 (Nfa4Op) := T64.mk asymR4L6Nfa4OpNat_hi_8_2_0 asymR4L6Nfa4OpNat_hi_8_2_1 asymR4L6Nfa4OpNat_hi_8_2_2 asymR4L6Nfa4OpNat_hi_8_2_3 asymR4L6Nfa4OpNat_hi_8_2_4 asymR4L6Nfa4OpNat_hi_8_2_5 asymR4L6Nfa4OpNat_hi_8_2_6 asymR4L6Nfa4OpNat_hi_8_2_7
private def asymR4L6Nfa4OpNat_hi_8_3_0 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.id) (.id) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_hi_8_3_1 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_hi_8_3_2 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.id) (.id) (.full) (.zero) (.id)
private def asymR4L6Nfa4OpNat_hi_8_3_3 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.id) (.id) (.id)
private def asymR4L6Nfa4OpNat_hi_8_3_4 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.id) (.id) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_hi_8_3_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.id) (.id) (.full)
private def asymR4L6Nfa4OpNat_hi_8_3_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_hi_8_3_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.id)
private def asymR4L6Nfa4OpNat_hi_64_3 : T64 (Nfa4Op) := T64.mk asymR4L6Nfa4OpNat_hi_8_3_0 asymR4L6Nfa4OpNat_hi_8_3_1 asymR4L6Nfa4OpNat_hi_8_3_2 asymR4L6Nfa4OpNat_hi_8_3_3 asymR4L6Nfa4OpNat_hi_8_3_4 asymR4L6Nfa4OpNat_hi_8_3_5 asymR4L6Nfa4OpNat_hi_8_3_6 asymR4L6Nfa4OpNat_hi_8_3_7
private def asymR4L6Nfa4OpNat_hi_8_4_0 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.id) (.id) (.id) (.id) (.full)
private def asymR4L6Nfa4OpNat_hi_8_4_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.full) (.zero) (.full)
private def asymR4L6Nfa4OpNat_hi_8_4_2 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.id) (.id) (.id) (.id) (.id)
private def asymR4L6Nfa4OpNat_hi_64_4 : T64 (Nfa4Op) := T64.mk asymR4L6Nfa4OpNat_hi_8_4_0 asymR4L6Nfa4OpNat_hi_8_4_1 asymR4L6Nfa4OpNat_hi_8_4_2 asymR4L6Nfa4OpNat_d8 asymR4L6Nfa4OpNat_d8 asymR4L6Nfa4OpNat_d8 asymR4L6Nfa4OpNat_d8 asymR4L6Nfa4OpNat_d8
private def asymR4L6Nfa4OpNat_hi_512 : T512 (Nfa4Op) := T512.mk asymR4L6Nfa4OpNat_hi_64_0 asymR4L6Nfa4OpNat_hi_64_1 asymR4L6Nfa4OpNat_hi_64_2 asymR4L6Nfa4OpNat_hi_64_3 asymR4L6Nfa4OpNat_hi_64_4 asymR4L6Nfa4OpNat_d64 asymR4L6Nfa4OpNat_d64 asymR4L6Nfa4OpNat_d64
private def asymR4L6Nfa4OpNat_tbl : T1024 (Nfa4Op) := T1024.mk asymR4L6Nfa4OpNat_lo_512 asymR4L6Nfa4OpNat_hi_512
def asymR4L6Nfa4OpNat (k : Nat) : Nfa4Op := getT1024 asymR4L6Nfa4OpNat_tbl (.id) k

def asymR4L6NFA4 : PromiseSafeNFA 4 :=
  nfa4OfOp m4_6 (fun l => asymR4L6Nfa4OpNat (encLetter l))

def asymR4L6Chunk_0 : List Nat := [
  204496793202505336733255835899360585857426212353207789796954695541851684339151065048307707518241936702275064240763725478314482790216270224921800444213140740830818628254530824387035903937312450303758203901314273291181809761183580659718585947760239163657714794227542884797888365525538227098026575320326087244089291984660396444800701612836203207252455751700738451501365378200789200478252358147403678570767034248656672089064940781558844337283495889727651496657225236868581702891717027407613771451067171095947280729016805614670085016113306413181185840263743369269453423915772359791166866747075,
  469245690519576528835784097279619376269086127838527408743162026110168914665781243607021435080195991583894952300322061638327586879913042623771039996169307251648634443387093925711332650308708558696532695248827299741823264967147198984822457935,
  11598230849458557124203367951905367207352572334610756809724622301507981313994462726650860837423836621759146079046710704584727385412396843552183699035816080061965321590174743895924808302339281487178368673313167903052156372554,
  63692661505060643315200955318455370811192767584666759381555534321894393128216196881783784556491530791123244847101940301728682441068779739513249741608496256173378158657740569254025378866729321922144603715,
  8934952037955216867787215016376936242378775801607106964146240967546366792092446591843356529312319398636774228006271162011713912188529055043453713896692230142305648597892174381917759768124991,
  15490232461792846278271254425231809517986138138698597131089256548994395839872804574263924951886510520954288787775791061988470408153933676776846892358514774942543510161601081,
  7217596777234100847584843528010349431137181996283833047764305740053425850748810633221384649821010406056778436498335725939632081420535229421982282976187434531817014,
  312609996465490130379100280512500138604794524376675552116032759216593624905680005630085844433105294831332760665483150685292344880041801076606346682982744003124,
  317332676116306803954729785461902477710952135952447992523353908515900361658308135020477524223128489943162807314134380281082857719943012163590703,
  230156670106273103161932519619253744207511052464840184524488887425884579618820557252638492946501261666670290770270323541516704383939116,
  9870945614577406609940613022184378249648459505026508918332349724233811711814493410813149288150230825089683825466918,
  27549982529509217470742621102947520195867669753682871070158072160991481283193005925448024429484013688358435,
  157479584167008804522855627915839425682677622989227454396714055252348351676486920045084,
  21733104157051701877720247803277902734756664309579825904093282974937818878489,
  106539790738689407297164999611396619,
  15592737525907378096235091946217995,
  5659774266426885
]
def asymR4L6Chunk_1 : List Nat := [
  72025855106024812456112401850236185144982943329932357074652312975142100968535792990447486290864617755220702482017787932314256243899105870161686392432823163552398502492715679055531989416218539891967255569365929383625746268744432321898394179582709992491550151423468967378853547063927975150498552305779063374906672689899002816602296124172040753522878364561297373979176210266315977347444597924181461621236756528144873758709192701578137972715473724117355459223,
  667730899749568441012759794446626949283716055383809163450021005024740444300048503168674207980381105717828585330115210689606133501191124002281588862988249066964245259700584199907601363495336458687576658702220536636004906773543695016844285812541648157741652,
  11598230849458557043964299591452233430112689349499393216471975673686368281405558874414538299202846194250892803196526179413903569024504088196500245223814227957657708689675878821912116674129953414652256573080919735545905546826,
  21084211865017700861993709231761629775498967504799565924451625521840877777649035168807950522236714585944630973162665253874128475598331519636845116040787592008727507819723871615877452484440608094620557000524275270,
  315049211100227566688284833554941981520940776508096385264956190355838627908450054780961463749067249357259136415633009169079664462608331896081319270174382170883593413164025418953518060978296245824,
  16242685993856895579084558881480132850956124072492959446992649659764566025445074921149439050188164175575085322948172210238321858237294336082187224927937546576777100873147562853947,
  7390819323191585101174813138600877378088742604867246030153402213334123826125781607787022598852332079518344213654376952783222714423491578341621016570692362649026106935,
  44626214377900935726929616777838911376689054002012780673653096523981051952167638569107821628898038648787563136765104405430470859776004455165165855762949342772,
  6410514006551650234934136607012117843882855133179587220612661026073970534877424324035950112420798726413721704289382633904478997047732263169474515505,
  241336760513355425421126553692278614086135109349372261327950459621484348958384384641742660379870506954736974050556735965835954647099464478254,
  34378785030017445670159429197931726730838856505572081344689749262774309729374538265053343043864755360128239652722234804189737,
  4709701875355383388492054676632762748483352657261636194773215014007581702909385335239640952937085885303390756,
  4183055368640380813856666862886628112162296771138497091409576717773870400326416985362411380255,
  155708078605487329042559589167235106018529664173035244740411026378222109179608313371,
  6142704536645163819036461535646044654997785558729637394,
  16742574432221035412109115159139808592277006,
  6077095944667127243345416,
  6067680071938780035038728
]
def asymR4L6Chunk_2 : List Nat := [
  445333987586762836399548704559528340028799438494504736593663299554979965161734520294003061700811489461488484852500720033736837119065399313096722855271163023220655960014830511255296785748184320726907582003783833501435531333333138832354860796527331307901312428564459181118251017780093020677550899529238159160348767214039524399455709687906082056555982137477019193600460522010434237532773481953233593758551130552197467878446363951479751145141135546912405,
  14702504297901706898823200012651699791130584909377656311471818880070279654513618710866796187445083957553127983331165114137973281846614325115359530257617561252346062183803842378039465115233635871354465768245657535543266515074994271025981485622117514872404,
  11598230849458557124203367951905367207352572334010955253254316545836924237326707820651831918810010431359608417350087871720559899512126671202792521538504773799402000142308473200129600029839791267114588261117185210074217317962,
  10801694542061377371952078011636329412242941871486806564535233925563729093036753444179634168206980324440426311962096326563323772000238436066456781510230691722880785256734494179222692406485624330159915027766594887239,
  9149390886866142009316644328502445568196110545739016982618986191910242379094178265100024948543275345373601689856084680780404705928986915554477577001084533326069669004605022530906108950134916672,
  328490576370065056662541812790434995078215309516265361340019661351438381201471276757211527405121657622949669926647830369867344991354413772480170584278432976485026909161784812242491,
  497669938914832373739765838918574946215457227928742648364319837966882867306467812418275900841595979178808215426698652302722621613257517303008370601535202230047338410551,
  44626214377900935726929616777838911376689054002012780671437412730957199981193066638552254329648213800368261820612416385961405564521282422190524063312651486772,
  6410513699636500498738685977992430087404380999659518700540166521745553949171680388999995452420436352286843988303201743337334829225546368789844148785,
  50621411239636251566754407667216762492064900756693976712031464016213307437873447673962817720942948185236881017959414542557177831261229257262,
  34378785030017445670179589085705205465437929693041868268489996176713849409374455477794885946952232556670556112810245800664617,
  4709701792167175910564362278352909539110946272265051747875533742731475328194249893977151284249366725761446436,
  4283448697487749981179328385517549552808150731202006326190082663993484011556126373569312307818016,
  150184234778412632487159374156798768694570181836345152279581122639034606625067546,
  19924687638515836895614018764916429926327892671450853906,
  5586757230635306613915671660460983298093582,
  6351272555499970255088095609354,
  3412376798416389
]
def asymR4L6Chunk_3 : List Nat := [
  61008270485682845586036601954688807980657767808523233974396482424454356810913644103816280558209187905031381842612845237954456078336121768690068545814656115130603843766509989701700313232536377698744070291603828960613102828129965079552919183613762912373728658213447576732268067310837576728346028073774753415257984972784233937170530373672974510351789724226091759526162820643786406656658838789436401871070271474029969808527222601167144592,
  15055364401051347864394956812955340586117718947202720062947142533191966366221945559927599295943765970638720378658495869238270803814623763381444904785191721631806969465289142065953952702450104099254051814902885277392838230340706959258386468410662622034941525,
  11876588748681039932735642301239998021392982360285406487325485004014912408627485299792258199501758371386912041437394871434145945952131492107707843152067016039595381959184888481531233913096188779114471767537587139569865681857099,
  10801694215702411890403224223811950481291758047679614930757060624270767424410543564225044953879615791679581180972544584323631496777382278294043752466759283340174101069198133231694470602453801747899026839512793301575,
  9149390886866142064699535114201045147878707624757752798089757219311919176756820121640409946936452701050173637226186961922252790517902802620101651329265817156942444895637902457078268804783408704,
  8321322787472071026788708503005033209747198017026314386129483680061282283969055913417530035431444405194954761753919966683390419680281313308354694650487030680534187562948630044214844,
  302489240575118814549419856475476540863723469497183410457028228945553492451969480651567560498417226485523548441540242199265073500472559057279669980556492315108130686519,
  6883236880592615437856701080636073250038716542981089980244837816887313989377268760360431844885546044165696057875850454801514421040345772088301721288836133428,
  291140746758775906990375631034840027433628704749676679408501439010725852873314243810923105723079272283849350995291698070304867779717890928888671897137,
  214536763070968212026038267296387960632788880260225489977520364345991224214641710906031122250034197277277121532011207752156544220052667895342,
  217025386645859399964240059064391345943214852480950752704126933901167838708815244640939239372378695966429212349654875383018025,
  30534494959171217294410842056190815024442436703086728530106919138096764265900727080005525957243006902612275748,
  27770961386678406865404069372917379063840086658353110150156577916926032229896864456696750947708448,
  3895774013386936807472206246517874145001842328470388375793836172406922961168405366300,
  6142704536645163829683278920589808524624481107305303570,
  2795080776865609671673403848756396937971214,
  3830842324396981473973939221002,
  3422280999298565
]
def asymR4L6Chunk_4 : List Nat := [
  3367729436416896551393396677557958696839699601561190305884677294384814948300051189335002296077366049220659982432504861034784484163877630079302076502284802812969331689592721472924170606646623667728088009557018170072178198384903788486771275508940248487507019783447624955135161611647158741323339277240686569579134782668181977780654484551412722866487943683372794581423377504182548387779376571474734699860914762943615538676277657255566,
  99951329016203150608835206497020509187410889773667632098554907187021177331561571696766861754322585197330705156622256617780616582115268694162247658750271770466269580040067461238703375239489034388780716531358848358201543994359908197686022838818774051718065817174,
  11876588389845562556826466379322191813406607526176960801053389652310478325214750081869825240205253689945265686324328130756863713963043294750663949774551712450514424595773271093917942395320424046977790178479755654322833908858443,
  10801694542061377371952078011636329412242941871486806565050093750073523027429489447218894433926558736059004766365771872147000976615767417147279606790260014605160636036214907076565779668656243773729622083213693905479,
  9368976268150929530983982346074119622058236050709755421033124292664081623006319298808471230064986820240316764557331704058415041533136485748769130682162764711130594151736193999045380168334234655297,
  49844844305366148024711881616035978211947658367398138445005405527135794936790104329620582556448493712178654569563630876928760028852062409914888800904485164187823278844173782630794812,
  7390819323191585101174813260663265381394225128921025337041455664575672143533106811654919400403297665058983623905260144266215645269272015750015260286338171685858516535,
  6883236672624684224172426349625812340998464509353589429702997545759398267681782984527336516135793914751584658424032349238187514541063608419907287656398063156,
  6410513893321729672936744930204032941227667634177648863298532865512348774073634064385478361097188044363768256982056736508939747665076550730743619121,
  271145949846856209440506651098690952578213722211938984141220747503196683594318333837132068093008615340897209006633328339368913117533448086062,
  240825981243070161355485448860750132896247885671616019653664446100794799710208951878192920813443303616472111379104219577463337,
  4709701649869742953070656961292529538813469517751580542683120807193292385221185025340989134909190024947838500,
  4283448697487749936715070606736349078906979650972325875557411193693493683617195874056362576064032,
  155708078605487329042559589167235106018529664173035244740411026378222109179600963099,
  6142704536645163819036461535646044654997785558721236498,
  19001662863269650359772779732023449258918784544272,
  3663966671920738535998984,
  3653375977813094530297352
]
def asymR4L6Chunk_5 : List Nat := [
  52916241118922986816512620325276922047506594638362852381881401794694904489460805556567422006220355900649704427938284879101138957502932282814128291061735720233125934218204588806303614923055712324143754775585484339917955633601942429213703722438384789851954775166458657463208151056772320874246822769873614037837267128007479083486073422837640183824096143086712955866205258969285926240538820049612795648854165709333213834,
  15416693146676580213140435776466268760184544203032686111621828802814861225709249568016119772787157697038664781983818065140514214248722576903935481710341049810415760892306620528870674222540737051059935187790900502265674892382442931234603737344261273650586453590,
  12161626511201856058190301572425924416928366106805210141836108821259250525856225849737384214312819259431103411766822375713834977349370815716005710398792964685666309385700916780312022591885919266725712657604957338265051230583653964,
  10801694215702411890403224223811950481291758047679616565016499426529650774370084542519329508433173987472672049588315485979339912329128545088659581059877501180851276646242781864734895052381466987221775266177405774407,
  9368976551222209039157596762271576322017361634463336748693986227139633264843169988839543187344131445725240232186345643457819169217228005738782271244922970213707241437059631352327355524153272428097,
  336374350202946618022442816297405434960092476944655730012180133223872902350306587399384604062844577405900462004887378298744161271145439202657015335267308935705215861839178747874143804,
  7390819099887719306286925959152881460505401263472586788656690498330698610199697023232795262728042257404118587949000713072656349287652488059704679710597962811655655991,
  6883236672624684140827130030790242373038620460753577167413956192037886782995669945175024408314097236199622833491684392342675980952530135468661011859220989492,
  6410513699636500609645473893928122651543964308302387899831431172938903298028582397462627512664509003776507896470896172206261818364349952380307667505,
  5970256123353261970248097104183061382544130124753957466877165449311429661178238662752466217856066180138361878164332358717559196547368879662,
  217025386645858015390485443100768041527216806164867527724756265881150121936424506562900088999531530750898450169686453622146601,
  4709701649869742953070656961292529538813469517751580542683120807193292385221185025340989134909190024940488228,
  222338895860932640049499654928821609697616282883328653742517025989325986915729406694287839006309920,
  3895774013386936807473721455564208904659249322202358625141612990335411877134576136732,
  19302874105388402872414353164680896917278719999636378955558420,
  5720839404170553962734026401905384524723315215,
  6362423699066011801769698411018,
  5508850802180,
  3229103619
]
def asymR4L6Chunk_6 : List Nat := [
  44821799672580533047996057838954813724705524372841760329441940617748367744936171327918017712318264543874315828868721874780200684409336732631796132954031024018049041869877766163254324283319579708247265050216022172295133340968917428698348148354146632068974223279402320145501721997181607290936345364069929609069181534006572260041083451684762407190506686965622086589963288916848874169216963433818755,
  892359026753199784871418037513061410593482552221621080009055514772329325306503684086907624394736975372213914452470144767124121237291668887606977684626931560308814357561770391412433192430878390033073565043320948517170595625413817072429102905712019668761611858518,
  12161626511201856058190301572425924416928366106805207860278671003965929805019904083834701045970179778503952062796112005895028443098156333824679884569140953549326770786071829600171973012806735400695767467306792058376520069120263756,
  70030821928815001993049264550169433583953841105915860758832097242901433347217667197083047334001553353527741976023702478645949041114266370749381110184420545685277344303101654610233764934133144799373166228956563437127,
  9368976268150929474252323956941870231425900925075666248036272378738608927693447121305581225165307906268668622354325091892637065079164187715366758048747656336393964473912243790587057830410715896385,
  49844844305366148024711881616035978211947658367013676082412139226131790145950916494228739740561936742354138871105725048602313085517511859094525640526690014970139994069186060830639676,
  305930689321891457459462632229956793671674383353689090665448141611589473859845919549906646313323653718272760372710818165141693281413648305392412068548518076982572336671288,
  7048434565726838208365261906571339008039645740012636139712480561195987786438124828987253411903553712428273480861713418921326362904316272587381703767805903052341,
  6564366226761451185089779930721352813228804838556082584810690637466605846548457423236420231051588665549088715792884131244620672943849181121345941942834,
  11933241017474420781475727814240111327218105473103971522119830036842663625783825707495563510321433689042852373585069127404553768896983731758,
  306931578122093639025464946474236019527785961638394164920183416472069704095567610271482861693111376234333460227865191039108649,
  4822734720363912589815863988871949054446953121035915463447772174343763663779210583285392335807371456485850628645,
  4283448697487749981179328385517549552808150731202006326190082663993484011556126373569312300467744,
  207069232930366545961703783766200402469948197606325758381296904747677954766647337651148317,
  7082056156744247057094499913122075331938256148790633890868868240762736152,
  2729570988687429202341459488177995190797,
  3841994665082926428110603694602,
  5518522877444,
  3236451843
]
def asymR4L6Chunk_7 : List Nat := [
  238461011611203024826392648149061242082998754211138056976789561953806927113875400980020644729527900027629672896372014405004500987299216170097791696353660020703790799689775833719679763862451615123350687950199424716782989968489268705467376650233424426887652444230130714965621639597030118525933697663698811458686119686873911873902465923737037876641362261118111091023949332508326233726,
  15416693146676580293156608971415362088821707467678171317604693551252713002455191176801038803106051685202265268712542265120260763560611323132080869372429940392766867361079624209189600052410749630000807375706235852665342429256122089018447026912443971226816218710,
  12161626511201856058190301572425924416928366106805208301823558917116995813157224234596392936680398034386013410624572349106595183621409676397874666127451868115880982006785830975922372805715926059636523144531925485640097111165896268,
  70030821928815001993386992088075451309012298185797433863661576484521062084968330031865859529714156703774748425851948514338751700107539305536011763539718153575886569561112859538247022680335481316105048674251812152903,
  344747286470916027200929905065330992813129813583517948958081698163454867981492337309433009103090472007277288235732806786855330499319445553886376963821058806352370894951484052268799383377825577994951234,
  8321322787472071026785472035826097562521603371472805307554676123966944503520087391552666839223890390607656039456874906457726402830203546741579897960267770343565609225980929642595900,
  7568198758285024523810343493235514160070061207295221849024645480140372361881478106923900684186501963704233667987074786129386905317877620471731212016418350565622252843576,
  474615038790542958965078200262618013587434032372229240764922941176302783304660618227268124429317454508598533083628322890017148602731244376190539184071617227523637,
  6564366028427776550457407331109821644781555661538684976947069403446287525660538107559456533415735763807069414310522650974422890731566432710042347122226,
  5970256123353261965083597207434875972013067380466775976344084856224543767849792682923466094484383823853839578506820956309812177039853094446,
  5429916572384417491677819304460715064197850601015053269579560358475274701369468313903521940588910388531852879231050966656254506,
  4938480266423488647595936740208581004648403897020541615586718897197584005479351853977234778424151909506363701593638,
  188239516548942518980227995882259854773919024594410937554291821182302222315522266093093306486234205856466467,
  3895773895681259052339168032674195600736391671843556230984223378808442607119786585628,
  3543185717427385564005024237427224406923185004271772329757648944730485272,
  17696677579795616082604342591470218852877,
  6372339319263815576717340197386,
  5527123307012,
  3244849667
]
def asymR4L6Chunk_8 : List Nat := [
  38876712889168826800014720160285960915014701843533212427887647939949372077304614352769202389109770584262241638269916183664614735834588011922906896975530341102160194164689018093916604474758873039609144627877121307554990283715127651214684583106613391358627939799862735333722305034765498593721811255912011350936375636409464749622913158595203732747380042456720471333381945541112445,
  567283231012011682154454403807417162644820886429926548513225585089605325043541441174337157860780370535144767424145573117748610273467133367647648322978110223869821156593199662710190266125061732771267982601568091679511195280531294247512682220348558207106691188655703,
  12161626511201856058190301572425924416928366106805208301823558917116995813157224234596392936680398034386013410624572349106595185837093469421726637102023798671448281256610679395223688958403945528701818399253958460281889561463752268,
  388150937721851764274689569729801448992958995167651077922215210125408841328887626994447917095490386604971636025206490724782699230749882819751338248644650013655362449146871941997539610536896592001835048245011528299079,
  9368976551222209039157596762271576322017361634463336748816048615142938747367223768146431240795372994042614964814592188481989839671754095098456330942107308164542843627278355495246787945891136872001,
  53949782793102037537859688947772243855240522112790139903113472139807668552328076032272376067739929232572987254517917653461465772552524494315824213006954476685043013584052393389077052,
  7568198986948183143600064828320093578898836099682931263479618940705258428262721470935890515085866979352534045463263195528776233097502134251905021909947090034323236074040,
  59763213938404743066511891138126700271497175143258282719760529319941369396407605702207818791471069174078275004652040514339805058144666957940701019142922688279093,
  6564366028427776553296621097889534681817313612442592359113820120926852464890819057429663686686149002027710691866500152409075545956709410771884207769138,
  39636040563363060342298653162841503118486711445112274418034392847471636384065144865609167819919015148884088738419025937048439466214296709055023,
  35203875870737864366243255498682293708194916449852865462944470493954130346643829136775779813119673417812482452174224242786698794,
  202120641847940176157732906845182219079897558470133252185542384051857629731692845526058309711079607485698955291590182,
  233139230066273303972544150166644048210287691440669226426713533043783486056147878353716229883205504746018,
  163271754231827481538130963770622718528485761139904604788921232395402789808202566833549853,
  145014448655291766899227713390472443791599631470660906974609034488184479256,
  89914370003161375499106702694808259932685,
  3853145796843051767618093462026,
  60525814281732,
  3254296067
]
def asymR4L6Chunk_9 : List Nat := [
  38876712889168826800014720160285960929442642771834994379051304773059898479233662315268372104422718067119785871350240349663737743001832232844931920707057176419558960256646717275874502116557127184631512975414774071433741566889458178652401075079543659930168221354647600938789409312124858022928565435180261907546796422828538566835606219670386365270378118395694498614548607784569469,
  567283231012011682154454403807417162644820886429926548513225585089605325043541441174337157860780370535144767424145573117748610273467133367647648322978110223869823372276992686562161240696992288338567232426416510980827347968550763312807936942381532848899141486511703,
  12161626511201855984548398664085329872850663661934257330150065970473511092016061153024251640147616403918965141884956692626130270852363301774645238965529833877853304314460522970968105475712354717651560428249656262679752143032824396,
  70030821928815001993049264550169433583953841105915860758832097242901433347217667197083047334001553353527741976023702478645949041114266370749381110184420545685277344303101654610233763650003777133356408295783544975943,
  18726541974894051689298732226238914344931450701054195283519228755129157561875713074095850272810127203462091321520853801671869302362001267325733195672269976972043479973653848599389319683326368297537,
  8321322787472071026785472035826097562521603371142288006530224396870897339047587392694883343075845308015929662313292435619498223273216808923346264328358952058468531929909649395942972,
  45333621806427025171353199417694225677400050801098218907007073192627608249610952253433780170851351794845342399587533773334313728891040946362472002419993743123002351945272,
  45697243522970558184372915478393934434185837230838816642475291382695328191424905573691421009795530109307948105663822113871582788653067803827060024875236355528245,
  6564366028427776550457407331109821644781555661538686208441731973418615596467764839675270572807550196053155746745473918188454818772642532127344947114546,
  247128842765675955631233590980893300824202351973757195599821270652399973333385609873144484228987399120271838018280422172538285891679536024661551,
  10598847148801145562547290358151781563519728487754723068481343482895377248078079204092914764964952615368144582934214708561449,
  5178371727387593897180912819336891744895325538966176632784160230382640450652701953122087711899293279251192887031791366696,
  28437464459958688630171892602120559517984400026886244707886615970375260651234061733807525048471900705,
  25863723258188373283859406945218685142546972873018225794803889390943601941593796440117789,
  3460142406718824055177316139588058613179067173110301889301423239808535,
  2795080776865609671672316739580199832651278,
  5081126290403711098955569827338,
  90242712949252,
  3263741443
]
def asymR4L6Chunk_10 : List Nat := [
  2817938546030869759236133362992484947271459752382289225781325458823429535991047476803147493786485380161984367678133115308609743017974990167100934709276162948957189968656706868851646406631201811533134654878104721390539613053088543791679789770494666285006294222047424541533985097173172863220448332856285281563003387447332788368200726335514439510293117283199434530926501498,
  15786693782196818124599712304853416944451558379339886727342902988875531916908783922876938211646790730561188420259644295854716391284971888262110610107008161208496193855644066941517573131013175362454532495683422273637532966607258889299090461537347241411183112939095,
  12453505547470700528177560232023377789798128044873844899647875046901646735473770570248791998651713700322417569967696600130583295572093794042885871936879936687135719619766642884524057882687080055362334729163221528760799260802987748941,
  70030821928815001993035537128511600669379032081643300496535584812790726756867997744506513994611979862748407372436600988677420358396395650301479906784976488822676421278152736362047495543947440034880566865716374627911,
  62199864751035784487541507094188665213288847803393682213848646835171201969468122235006910258453005591877853610193217145721643277226704311949589816788257588497501329986296591869808251682059117578433090,
  8321322536054269287537052311354257392118476146899374069677109193370149385738739857688721702312928948628852581364798079724753557353399488151851002548074119181766548306115911118500412,
  49067041612126593043218709935295450226037508060346438885321565143513236604324569482205248921676211838313894821923760840836572466385594266655442161178734189660089981339192,
  45697243522970558184402724667727435218205217328245228980967369995557923432741844544378341102671075461724675094637797065858331011967355633764939532781703574266421,
  6564366028427776510708414441464248409502086143651347149353130518267447243951800718335995343278526809775229291815219084166397791696298226571260387668530,
  250213235309626934380579754903040491390722843883685674103925153523666264535927474189135475956951119139335109338549974649050828318692080659477039,
  368337811353451333504690773352402556649258223376234211623712541921083192671710895366262456180794306978185631643692519758421047850,
  33573032255876411787262854632968913361499875592655032787987368184844760275874126255701402067722557610790197647646952272424,
  8561680543848869577878817254365482498979210836796412103485064866506225339195734451378260844482080,
  4183055368640380813856666862886628112162296771138497091409575433644502734309659052189408683551,
  3222508637397718796410196393287937274768749952782661763215892,
  139573939198770221426183615233332975514105153587537099282,
  3635647483551865023507976,
  177166469489156,
  2102786
]
def asymR4L6Chunk_11 : List Nat := [
  32158063181710856584679331112543401714754120284772036665363213980585746717177609528998637654389926678478056767373535524720588595217385137640134007455953968019969485005245840287034605847287873914763545930159000341484431755750988887764494852228324301254780959956114238571005107779124674716464207511899010190881660768698381600194759456353039486947459719797,
  15786693782196818124599712304853416944451558379339886727342902988875531916908783922876938211646790730561188420259644295854716391284971888262110610107008161208496193855644066941517573131013175362454532495683422273637532966607258888014961093871330483478010094477911,
  503410343503590418999743651953194621483888420274145604711430920843958824064054804015271899224654930533928395418010710660420638864632290469743516996313182741065447825443194524010448335657799298949433046313919072324311196300843054794317,
  371944458738559510503297414388917618521439353741386899021482865043182990294453910279352936389096343935763783646354870912470515494995985259304732265282484105135870300056151547398377028027736615819072027412596204253767,
  1072112155464569837313224262436247689018728940865865391908966965518771683567388108534464416792595513087896399076375414171317142362815642405406603599833557902058457153163186597008398182965718222192323138,
  8321322536054269330726624739179903775417411582812970235275006818533044870461807195390654383673189560468867366933426858162916633467920127973389500483367713064451329865195309376746044,
  7749835899521514059358516020015098190816464232907256088550743706310198988959761751046544095068780536316679212420905428494541282769141700080805573874049571436359142276599353,
  7217596777234100847584843528010349431137181997698724476141168079283418316901866769059810245246754170387632721006349097676486960944855169693261197268849072529212982,
  398419967217120957585467483609173328245033229736365608733404934046456496061760121299666774592941977510126679705389783455114611338784435759653232034395541017140,
  36620208061608984058288547293820493430876313275340949151016551394618212086660863353991674091419821580883840426095565680350565286089468205951535,
  230156670106273103161932519619253744207511052464840184524488887425884579618820557252638492946501261667954420137936340299449877402400300,
  32017738586307918345702032692879594193935275643019707477557533440441856647371412521077539508554990543788437084833318,
  4491521501416914895125061951916245974362821119071560423548812257187039333510640691515966873324746704418,
  25863723258188373283859406945218685142546972873018225796088018758609618699526969458578973,
  3460142406718824055175970363611769671232070003404136194363825904580119,
  16742574432221035412109115159139808584926734,
  68146008591043868170129507849,
  3674646242427379078137352
]
def asymR4L6Chunk_12 : List Nat := [
  58459555262557084049401281767255447842396724814854372444018755778602107339324795045835775710246075391398539648453859089435334636964979595931073920499279654841712105531261671438371091779287227568610047402863176945852330865955243138962536354142536207212723422313880776571106825111353278547669284568298730896646118166608636416388149089650049649,
  716970594238262761065877108962986291171452770805896271230739686773577969789304483080802023738609764668598094531697548456001987627156463658820013387363088643728486847934258972674368519504369584644899207654747751857802732671974762031086094172335791368859671488104023,
  515492191747676589055737499600071292399501742360725099224505262944213835841592117335508728149184698021571304518622583305406286037846971226534031360147679276630453047010317290527487784902517873516696866807144303321635084078889248648694350,
  10801694215702411834339953914196572459631201191442792126652432886425388338039128786559087072893825007378259747332623884626410329167169373065404313649810925183785447469143889747489997820148888022502721427981587921479,
  330353041578632220967734957629706843215301995667753675275586702258563845097730924642001447812141940062037356226158798222476878243543994226265365435042372959216434846801881117704604154308377964420272706,
  57928138180669196404055722792749198684891105834916739151363030495011105139043738556714474983118963340626850985977935585941585974312618257363384606072467909874126328313793435517990980967754303,
  15127180138469576443624271900840227353345718302291780195192107613910516747688013055469900605037715244607686166455292104229009337793543596334536280302065763027830600998456,
  47917032824342376018708912386554249578587880365168185561864675161387755288736013199255459997996035455057206368783366959595207543778383025237687509629362449357306812983,
  6721910813110043152780126340696913591713814061399393759448365997572826082584271797185190627184706186928579990284830076565044843433448024912234409364140595,
  40587305536883773790603727030208695054680694822549441597607976553928676683567936191998895821542284109247606111102122562793493058346165168274146864,
  5560234303915185854989193045885601668338802479608720022267898522568530634048101753802425879549436288520225890001417789704846797355,
  5178371727387593861355817731745307153801909920241769411161221283217216374904111580159259315165322363042929353421026756136,
  8561680543848869592718314859172795455465407356792400925575692273586558527220904376993387606183456,
  4183055568911860600859901883404001975182631285276390004999682593840388114356252678085149335071,
  3222508734761573425659273068631099407808906292740808001991188,
  3001195040901860982108254468031623691808981425668625,
  3635647483551865016157704,
  6077136344261460648541704
]
def asymR4L6Chunk_13 : List Nat := [
  172459679973610442684432455182777360243184174764057598415004364656998844200075752050891334927490125237875395699206168754738939720965826675087183801651134856016659162816798683683874605186492128743576486134167947849881654464700350817991003022729327116587481732321327691183148864529990842165613839765614183274294666095153295770111597,
  15786693782196818220192367586729330778953428446902447701480333913341953782260662437550923181810293751455920933845313675983309631544072093771872671552791110261496461693549152412931868563027926604455844753649024023640717584850903798154454975704521344020962573313623,
  25489248109845013202008744280032310511352717091554353020984815452525748906031093372685498454810232362827771260966083377086633078382642592944042711152644651428074179591064451567617741081145939788618341512716075222094152114266746867496526,
  75195022474065018398624452157885111951189836191096264219458522509658839074668652141895117256308027175314619061687215137959089906410515747055366619934884634493513525732820965993382149738731363109816278303014336258894706247242,
  710850358529290518734253889224022073115012090955876498601488122534085440357230016233521270560328637317110012416072190567833946367039416104729120112008616633890348905341272583802539693919116264446980261443,
  8934952037955216914161665292810554143961177874288327063109618621963856292806104136264313227965100928039499510939711932066255299053243068941838468707482820381142448915943447608923304746379839,
  7568198758285024530357124887226980165104101748935316521892504655682261064874784858540746630570715807541392505829678882164321450543048194657836088296698103293658940835384,
  7390819323191585101171938308906341385643394628596612561991815371782478933850313936460830581138541972023959028941439255411258731795577998362686902563096673420601551415,
  6721910813110043152780126340696913591713814061399393759448365997572826082584271797185190627184706186928579990284830076563760714065782008154301236361439795,
  53080396912012822122861069774059483946879445375851143324795104412264885059975588268173235554555472836282947750287811063376435301592574729899560496,
  5560234303915185821320486448178883615894499587977149995584597136481745963443729445681292186346962190596836905852589401784119435819,
  351274310449076970581713460304644161843546126724466525672638456269343559905730147711050468617243105867562896388714332349992,
  4283448697487749927460749724722718774378442493337076306356923738604586771754886702432517395318304,
  169092415946245554392430451607018743423630716112437419234804569293093299412504523441321134786079,
  3222508734761573425658019598095989544125148754174032843114004,
  3001195131579016731733474506154646672424998836753937,
  3674591996507195237729800,
  3664011687706889018158600
]
def asymR4L6Chunk_14 : List Nat := [
  25368238831678917266327218121869072487863053119420524443974300032202029491859794374125006401931481360655135152135677052960744484982929611022445890208786172915020520257641300135479336391485259036893710984118585204535577454028329955815212446730713113526766764479072601751784856794817972244746555622464422258811955717055814251,
  16165574432969541773573945584743894231479268624257803975609780311372758358076406858821298990581321397872397982601981714840528030596557719767486301492110715270332041379157341324124842953192078369526292102242002687105052136504742650692201277914147773868006726162187864,
  13058447032944637412586983412969118836513249608092406821381668440124826759730836410826728627553147841564285986362633667862122989420529078004752592570431388930100989220560985750842159071771534176613542832984029557885047369239441030173734479,
  75195022474065018398624452157885111951189836191096264219458522509658839074668652141895117256308027175314619061687215137961305590203539599026341191865440201792763350581240267309534837758200428405071000335988978051345004103242,
  715653403912454624534350434364652946209593178976319254808290028348085195686943854487590957299910028421010973892877278877369706979332085848604108678139460688714782938487918481618786704563384433469502260803,
  8725539099565641517736001262510306781212087767859692760630804787806005516412991418303453338719757487713842680338863260113961517512555324431921589909185311088204837331384694231616213496382,
  369064742379657212145952521782985000376535658462435180835830466945605254994452535937115210154334582334979222152699822477237752160998911483861330799108409845307057258288896075117115,
  7048434352767676645552564582016831837182427657578074509611827698343508439528212914216327296363381518227805053196485691123787728314220742213925879771221702885941,
  271721036179687531717041999206291785703792370435473460568552309989688952160809804636715588722249895532438711390474556293977839635065865727741658111882048051,
  40587305536883773790513820838749697808756637903831345699651220229494872432303337674325203617747498508814053368051036458796570198885364920462870064,
  5560234303915185854989193045885601668338802479608721065384452087152295640519419560013852070095239191136228450287818236521143145003,
  5178371883845276032143571021771034303745839017024453796067269987948050586252083511509300564699832487654373769538674099752,
  4283448697487749979326654957720491325983087519607016369329699212571985853312818380676442252903968,
  27120079479178131704496161496989627992031334627297959132358790357827839537475191526999054821919,
  19302874105388402872414353164680896917278719999636378948208148,
  17977202409308778934566632997878731151371002196926993,
  6057045512711391797054984,
  3674646242427379085487624
]
def asymR4L6Chunk_15 : List Nat := [
  1152127324496440042982491888032522450995572598607811625096127949465667247318511005074426695766128592927205362697195549138774904394710993363138285359022298602872796493891225715767662801838848817336320223186525104692528626661017044432470857382801921325908232842626413607619472192276593247006510808269843581783705973644033263211,
  16165574921391084164193940226957796784703279209215677464638961005969937969309784930699283331014347861356988110910171575160076775143869528052739386965887141089523680439723029727571260036298952946651177069171981840061026556812204778288791168375857668010029290788750936,
  12752389680609997351885126504060941578867238123168657763219596173037831994005843081230447336187533102413479525988416853136517473643988970503745908926243019913487029687276349429292207425438193920241016831037395436543539811097676924072526,
  11598230849458557124203367951905367207352572334010955253254316545836924237326707820651831918810010431359608417350087871718344215719102819231817949635142749699431238510959428525411497531552434385207340508723971162753265043018,
  10548529507521886556972611244332590292608594912972835348459117581875874964068050595098458796937857577994898388018792172657373614823800013891277029603403350791908554977021329125711074273476901245644544235123246662,
  8521034534371400731431638332829097912784595470048388162088806684939115464029055154554596754261641039390220857532628368888363993604826542542560665076044524578155422342287984142967204413,
  7568198758285024569637812182172550615557530893795929146358509404793080530418417033970994801778205838189812645335611576377156445188927824883414572346356293965079988143672,
  829729745719378130477559449750180440664882718572178386788009012376537871963005320722759434187625630016410159940382556332565942930631756284323039198418877210618566097463,
  43580287478418882545826831320184645113168561201895538942790309317298248473572640966121121415896921262081096749938795198316799432198751490248769273800115763,
  40587305536883773790537621433329671577010715324935955710976438477961923896090490920999519096642656113220855326271342449058918670763683062355079728,
  5560234471910342820535157999974666373308538871387166914944480219347687210301402473085770991341314062705152171275695290238076984875,
  211938854146347070277578182680069673772670754375928469437623958887859217503693108977682127806044657257224016472091807793704,
  222338895860932640049499654928821609697616282883328653742517025989325986915729406694287838997909024,
  169092415946245554392430451607018743423630716112437419234804569293093299412504523441321142136351,
  3222508734761573425658019598095989544125148754174032850464276,
  19001662863269650359739321484406484646581036385808,
  68146008661447595509254456841,
  79860003057740214764654088
]
def asymR4L6Chunk_16 : List Nat := [
  24773670734061442642897673947137766101428762811934105902318652375197294425644330443481451564386212266264780422007497122031977036116142198264107314657017746987324726815954084777101517186644797728212910439116473104232798485838395010007469317068127787759926957681703538454259770057955610423376585944839008299905825699268202,
  16165574432969541857476984408810834717648310729628105580614832735325248064588814424629286195770556033254050407128327196307460522109253049533111405353065592158961618678037143123132765682224360261149837035058788713133990211138689427687403016197754737066357783225435736,
  14021400735761362932990264904643726149683556470277458487960642700262336401475542746416851222462734181931617720919766534936879426809896779170379190690629795452089880063024252378709874582101151782877376308895755672895877186335976051297004665880708690,
  11060934876879269780556967338247245942523515775904214793359768508765023122576872336235498865454464155515673397632482013124051998784973937653540515756423399900775877623383101617512391680089751821441418466067698065344072,
  353021221346218011853752222786898936640644929109522379733075658919377784813048153404859401321564643335451943153390394149739858431303112247179650010952764217704826417606910179847794090847226441436185495107,
  8725539363196314348985997213469946014332404002487898336769772140133795025994206277018245688489156686885599890420945297542368577531007966222609030557304045038970024728696363172308250003006,
  52685334758888708533131368436851058704606726197131087360629704183730724727324692541304634699961360605224687886538181852126565502429572156911529676058261393844966930109735875948091,
  7048434352767676645552564582016831837182427657578074509611827698343508439528212914216327296363381518227805053196485691123787729598350109879942637704394721347125,
  43580287478418882545826831320184645113168561201895538942790309317298248473572640966121121415896921262081096749938795198318083561566417507006702446818576947,
  40587305536883773790513820838749699193330392519794969004067218275810955657282708342383787847582105013505099608640071526548796159521394332281090608,
  5560234471910342820537320578789974081607111006390009291622066987772042991947522107847984683797461900074523193226837975571473449515,
  5178371883845276032143571021771034303745839017024453796067269987948050586252083511509300564699832487654373769538681450024,
  4283448697487749979326654957720491325983087519607016369329699212571985853312818380676442260254240,
  8165054839943761422995393041959269045810028698032331005620611139388014696033646044188249630,
  20726303250362111928673026850965407118565239247875047592252047514855959,
  2795080776865609671672316739580199840001550,
  68146008661447595509261807113,
  4732167618725179786759
]
def asymR4L6Chunk_17 : List Nat := [
  24193039445319625181595159547756618054202950939546394842435196569364448068485591668584277516154433657589884413660622589749305831224270979466078731694921631629513304686959568328593709485706616752807063584812243168015604997594368643926745163583666403500688423038144247488934008493346008351407627996413575653104300180073,
  16553548219360810862056432034622294750871870187139180114549588720973054018138945970820389064469049378052147616899407049018839574639875122721906079081539166370776697526310034558087952058597744907417433123900199642249204495705655294608866882154303532950102100560606691929,
  13371849761735308583250298409122205877002293084169506122346116396742070689107418730329777916783395888384957539438988898994176228224522497233666423651293604159124656699620274903670843437043108734642122132417349990009923946454100963992948180560,
  23182336108079665156203078357653980126032979015373178560838572642136302500799596021467689586553452405963032481976182046189869169102726416941776108430274652917525112075680538405364089982618258165063303117112899621609534094922,
  9593831698586551789933411095564761392423492828104677163045487379236760683914372380148469162066119295554834377998115244424637798896401376524660945145483256480536884697664909379347186242954285230851650,
  662030986071834823800487340636571937347773547243211882749095673238938153122765958526657214910098013763418432712622164346123064278661660947584658965476431542905372479317032344455402059405219056192,
  589025883686218874980743390784571521181096892631299534935779432670194270885321157334366113256289073588185047238674902768072467808108204430642429313148231105587704885890616,
  44271115045338891768899608806342017263113065269545044750260592625886888590853187143298564741699555065437894831767154209219711545590964267023800266492386155954878114359,
  241546921555921206695016073391634547958340309743076232144886363597055390306766535445417872384871579566084582515410352052888936355595298015414789074734548531,
  40587305536883773790603727030208695054680694822549441597607976553928676683567936191998895821542284109247606111102122562793493058346165168281497136,
  33305885209855645424148449177275121698527107576179019629384675908687169709311955773661738261235690349755325697659318662204997067307,
  5057003882140310007778759397995392851715768315843356093000211155484686327510949516579063553911813159986766959487225383,
  4491521501416914895125061951916245974362821119071560423548812257187039333510640691515966873324754054690,
  3989272469177609250615416659728017709131333651926671970223459595528891015441339345701405,
  6753975064033743924493260032506728612832339610755686913832616201750,
  5720839404170553972649647780312046897247881743,
  101604262102884856971424433673,
  190231048100922963004935
]
def asymR4L6Chunk_18 : List Nat := [
  24193038557192654580841301217198510564582420054692950022674871107460744519319856252725815652975197616842789299226741861710760520308208014516172596589023353865649574574080896848077391641131149586165040287811325317079311755684814737943220969983386025176037705961674149573632594625628792140679822029486186182312454918761,
  958163209048845534844244009065774982834658878134618670685773204948899834483294624814195967137111775936404047422375254547795909171726693371383167214218618253089152331565763532744379952318874356436295830055798074278236850665998252698152365064662924017859968938053348623961,
  13371849761735308583250298409122205877002293084169506122346116396742070689107418730329777916783395888384957539438991577591521716435154158532050374768615214073230855094033953981630130081020244271447882356784023089126308725622130062784360089168,
  11326397313924372250391451243707839787870986486603699494412793781576612782683134157056641807751897516198411642383888369328368867838900847197212171339561188173784660907529135793607656855887486972562752167979992980488129097,
  10548529507521886556972611244332590292608594912972835348459117581875874964068050595098458796937857579323106999572781088971482145752000014210187100284331562470357011121901127104082329593762555312801939713716924998,
  8321322536054269330726624739179903775417411582812969933157734668546681896603576105407193506927258956636278801288488764695240201655396795586212278842387877758181961202650498973304380,
  632461726732452498485051373296970616211445611814663722132295530896979586854754834301993248331598409345848037471580953441212780548459385414722883542490848849687278836149842301945403,
  7048434352767676608969573757822606866344904293557531947465062340044330577919215825417109870071092742714639558586114538803603417792100080663857800452124670807605,
  6721911016203726013529320251691888175721942044260389573712065316484693256231077753600384141506277143135528651536615838426027936732303110260047996829376051,
  6113542270313740289264737936770377349836337996217128799247620071700110589769238706267864008821300942271081185257549072591981748800320953792047,
  309895191519830863237040806115139138389601695266062492698587801285058946931941538105935082249148915960119929017709355743244978242131847815726,
  4822734635179188132419782710979724585773273387015288505765860889058607245098877243240643818583183444714521774629,
  183827652879646362309837787328619587862043068655853025048667290654180754464854473509995169992055153475106,
  3989272469177609292025983692628843293346605013312777808113100625568520288501052533806621,
  3379045216967950387587621447512370790406184265543138784083934458390,
  2862162629033909765750278370238356487336959503,
  101604262102884856971431783945,
  63465916236348073478
]
def asymR4L6Chunk_19 : List Nat := [
  23626013502179567827526703914792660374414332915499083714441930871941824892920435790484313596225772048518670388946681140869284422551098901761740166089018355903371537966544034629364459069283398361770143683284392986694350463881070708746433741212868545840203757544233738366450338729335337777052602134226267415041279592,
  16950833376625470234767073565468413637667605576949751061529000999778001468078326398395402410347799666095447587004855578620621520210816107562911716073391485377739860618688200781645753109431693383891834258127415024289295254219873288778158891121552467758074896167369070085722,
  13371849761735308652653265458674360512838451508081461965409031528544551631562789035296482115169002173418239466614026081605659231256672863148098227684739954255005082455927480432543585296846192567286910538198693585456372539974271812280399180368,
  11326397313924372250391451243707839787870986486603699494412793781576612782683134157056641807751897516198411642383888369328368867838900847197212171339561188173784660907529135793607656855888771101930418184737926153490861641,
  10301298347189342331882548594448037073165504576822746767928450082717771346008335355108210711365542698366847586393866497125184886047955533073241163886226553183426185647306441779117491265818173258247312168873541,
  8725539099565641412083286357738758110334362438457181684836479599023039888724479725440256593666668483181166587605760568023775077221773630052115305645671503112321052572044084038200522180158,
  309748982348919689968909276168937132673080443344731401443548747013840495355010136667504734704313886835897330912517728042253771659596279444711443932436948181987220845734456,
  7390819099887719267926879772682597817484474365643493863568556113186220356507511571517245691132676270476935906310499995520359968664497887333702148197453180807725028919,
  241546921555921206695016073391634547958340309743076232144886363597055390306766535445417872384871579566084582515410352052888936355595298015414789074741898803,
  6113542270313740228447452489282873378971384495056260285075854488932675253767979123538439854017543417018661147055551200526392868740413037145647,
  5830328421617859633387741463225275864759011606318498784593222538842688217081941766127179014526404366573292356763981908499308244573438509,
  29581568492403360991847848617619762111387788983949076700428360370466614761477518726433369768110724236578916524885542,
  203987540667726570787276571064778730356808405253788151611566985999420190810161564149347533512929136156194,
  3989272589708223290851539196434303124496502265986692598669344327618797841480348007481885,
  3379045216967950364210656236667579385498916933659899949770071868950,
  5586757230635306626013143268802965875461646,
  85749025347863555519551403138756107,
  323518668322308,
  4203010
]
def asymR4L6Chunk_20 : List Nat := [
  2428192498520405437809561809501123786270565046738525260110722017955867457481265663632939464742413991891168202909586253522013393757119371719615863260739021786593514718099404996039610172579620238621185481436888216652160175540513840427281620146393285852312162064860727093869775821606881920509666189354702745392184686184,
  16950833888772577468553825067422498721317025700082538213495218683913436813334693009177225326820160796471902827377570927569080331585271201481781716482333610446587077467504058305781939278521880224648948215828111969147333993837266570407825435893520096546320134840701495030362,
  13371849761735308490740951355985565224804374521557171681905599631187890682309195121194192220728195305734015088121859114108481525627810375018503017903301965187282387863073176713798862418859941112626986694568033277396700290183080744496280908368,
  11326397313924372113246386632543332515517272776711124134168867261800096603344978827191197445554691886987376978670682832057960828338768832565872484425048322633470269328534104440333805924425856391165964588275002174770733641,
  10301298658429505702922703587574810746200558913043402960179696203145713054982062928394297188148800640937197970182169657078765226064517592855697911535012995135123153803918334274335500992681737685457119798432325,
  72249292393290384422232290761728215325830686602327250619292948643341151595325418569868841829539888657219822965419012015676785401383339555111108841956053673352805240919988956777769087549,
  916349764627813093470525486656246189976475931667835759459802841822831051905110045364816598257410938738760488668599088780586861862588592415828601696520506101002120418077841738778171,
  253280304817421635231433174172706587759964648629155903197556363595145952946308026671214490953839101415086707195678925314210069328004695211629563846180010889065013,
  13120737255766630853883139476469463357900903410990433034624225495313387969014363412543996238694593227700901782086729248521641203716443518822458627984946,
  38399071288409702067903971767165117719774561069003911096976331395163186356982501452275173497389079585310595429599484737323587252586011648315582127665,
  5429916312417173620765038083823617249214110218134866936808210125865020737762779781365520679815315323398750045454585857111492138,
  306931578122093639025464946474236019527785961638394164920183416472069704095567610271482861693111376234333460227865191046458921,
  27770961386678406865404069372917379063840086658353110150156577916926032229896864456696750940358176,
  8165054839943761437147440776036067443337925431269976613549088417677303761665619430187470366,
  138296555190364615344264710798714106030552287712955206878732875330070,
  5586757230635306604232447658110727074925070,
  3812252672068767321154482352650,
  76160433824291433990
]
def asymR4L6Chunk_21 : List Nat := [
  2439743378888386150235068075725290687008778462978824682013726971342536513690446532072438420293349163384732470242750006811044141921148127249733082543469847867461683724311424621417926837020441848845021805916606295254846304056890294720219050945011938020622289773125859363492189024693654952049145337340210664606693982824,
  16950833376625470117497543778759910686032624264632391287351578556291584659023117045825479947428999542418038621033056916128890768581759734981695519135814750511966997045424712680203685603451948292907745194374714606604866532845115194594517590764588660864263443190206198461018,
  13371850165748139202017919754042694583724158477916757621713203800952407373943864468265014101738718875469189970798188963097529135235400881805793801042038544984036770596629423604407583205316549957556490231150140888169991878435679880386002825808,
  11326397656136550839172022972433299488493408378770595291905851159613525402609618828466702640798097711842808829727535470671831484195328819661057469701263608861063812346699521304341756896795701515250555779160763233189040713,
  10301298347189342340793565668293545207625580969700034519979607013550659144597705659275838668884626542307721679270294032198713032960937513877135840121417541474972634395364584339436856080839029746616329768092229,
  8521034276919571750437941566826759569529319573981387104173890082880739646007508457242130946597016788124026237675610164752286547665553778161590656991375374130714300592936487309041847869,
  332590437289472832336731149484154288977723390935700555776072264651555646727552111683855815370046093519705988770738369740425513852654416194578172961688581505920442455589677818709563,
  45697243522970558184346115480951547220790748944442925989021945153606181420074475478415927885051761107499319428237311324687202018526442551839530477170336198193717,
  6564366028427776550457407331109821644781555661538684976947069403446287525660538107559456533415735763807069414310522650974422890731566432710042339771954,
  291140746758775906990375631034840027433628704749676679408501439010725852873314243810923105723079272283849350995291698070304867779717890928888679247409,
  5429916312417173686512883833872657879237111796492890845653560297707436475428207210312935545288124011102682853375716511893697066,
  31762967309814114975117158105374648982948816318329206878156700150917932373597289628707177003864200069986471929577158759769641,
  4283448697487749936715070606736349078906979650972325875557411193693493683617195874056362568713760,
  4085015131861220649833564948989695917928009320097616151162027173019480018382644995436851742,
  138296555190364615344264710798714107314681655378971964811905893791254,
  2795080692415927486278533741015463675037198,
  3820927923750321900112173871626,
  94626342973564618246
]
def asymR4L6Chunk_22 : List Nat := [
  23072279507820753651467610566328535618383808188145589849932364155429218494464715794977589170793377791511014786274528956541980190115619195384179743152431820721186577614149727358121681946963493405915607978515972334998460213653095922555850924433419947710675173742068007506921514226074564666756391297413812229812839,
  112535192028139588408479972563612412068831843249931146738292898923153813062946038500512717585451296788154943265455618279050096141180650423813265390519698084371514013160766686567809820541698454250290527615032363495162157081268394470632915039260910287724464843882175816923865691,
  113379039665595696496211025314742739865039952592899408659392154356873112515806433891600102148475276484235286650669611163597617373498106551817594123757525928771229511784377127898249303477901695258273994480741266247293059070469569260225580312144,
  73432639134829119529849231380066180183494787944041205461455297380656849099809617602943662418414251396561274008960081318303414729725858965410524594736963506743726751118160283683570314687490230882014925281785413242036486729,
  10059861667177092181894205719057424442183001011311649398216056726684948141646514733222578405020616244451129003249563110880169616960203776984953344561879497639432614257729805788411395737437974895378976212548,
  56570447442059762113335666789794141270528127433377626949740627816827626513582213590035083233221222332446495248741456079693342106153212067488171547249031936950177257389675097567560640497214,
  7935831581167477881943752585748917953604198595491598457259954961836682578362142407829221938897318898608523188192861363544335529324627303761535134121798366165666105825335194170,
  374640298402744006889562542526962227720726216355950098232616844687870137997204819469204126759835866993963429587895062186011772725559163158361575895617324097245023798,
  6564366028427776550457407331109821644781555661538684976947069403446287525888701808151604908012079468788773977656994895518258387686389967005739009454642,
  259133373431861430851976393896381173805038805423234425133278188695610954438028149258342350694894691021383963957285457891443099627557855298254809335345,
  5429916476474944160680977382704991168412153944483473110136546133580385581517920411719655963539438369014521987253124993208300074,
  10350436668751118713425088241203527699584365180725625007458365567223335190613566861797177539730040819555459664852766690856,
  29119963606997697157297937446776213669245182707869270830256384981247677102947928504949310370730559407650,
  23895800728345269080563265370136175064398317667923132472276752512161484062356647109542429,
  149866376058152636111034276379553134727862605340882228631939581461,
  19001662863269650359739321484486119632753922147856,
  3635632473023520664716808,
  3653375977813094522947080
]
def asymR4L6Chunk_23 : List Nat := [
  1630334313462973930647831502057525333520889126832533777484099622168090689731879484205024914897130936659107959045327895383607219903784246911890939129445212206461333599083363043063677415599217934424154640966131347551997782365853490864784012144188971788406241637730912115489134573604517242005748341796605867626086,
  18200819298051680452266287434132693355943883027653514496785352524174999679466292305863581064583893004340389862642759039647962343422004768425907207645126104181068562447012699195386246446602146127843232692358096364466162475664928018023728748631717210320104995343170880883071236425309,
  12752390065906657411592406673514543977948209047508994996471018869869646045976831890524059417449046958404658066220977695375436347710329203667403330686436491283767157493005613575339931470693081490567737541748567446317287878161286027019854,
  11598230849458557184400846073556827942779890162282188282278700832334451489972950076254416794812209544841884428603325986458044869959747672615643136874113227523985181342031557933825533499380217725566440287166164373647273231946,
  10059861667177092181894205719057424442183001011311648915136623988765596478141558873404052760982005946209493567509346414162726350119591415883142422715516344457056075778249316347510633860801488396826450069060,
  8725539363196314348985997357575778495794163139387959911086378557053780846602473431026822623712079192769194668426366424173847228815012017226420670316157397204731369072655183469749286744638,
  15861998040875874588949764531434251197867489461795981865005605539864512741887086912895399993772161401718371953062290672076942917013187581336599380528018824419341998882361629242,
  7217596777234100847584843528010349431137181996283833047764305740053425850748810633221384649821010406056778436498335725939632081420535229421982282976187434539167286,
  442019699877633674969038181251490501302698657263283842024321613066180407353360781657759216082578016918709998096924575874597903902392130695460866376824370,
  12512910133139258245356692768544638975049052164565470042778322900712332854069900825064454540010790553415953076866432484698320186852004081213378096,
  238621936139704641705112223532715312376711696513829874137807038806598029486675402876302050371386196803563652127993072504097938355567724077,
  4938480266423488647595936740208581004648403897020541615586718897197584005479351853977234778424151909506363708943910,
  4386251466227455956064843595824320879858778307122891468959326069321786561910321264233331134712844833,
  4085015131861220649831976137148726399469451821418165961536397558317548891949709631537820190,
  3299848944395851187875095500553187000174463123479236343308568085,
  19001662863269650359739321484486119632753929498128,
  6057025887114931251187208,
  6057045512711391805455880
]
def asymR4L6Chunk_24 : List Nat := [
  1641350091401798310020911055875433525905812505052423820650264929581829947743869905919329796518429890186142973515584465521614143735751367588043377562835663714857643457607704269048552774601163733211352220672303704775306184185612470126677143871877610561156687646781315902048156693215050103091844992482834061762150,
  118001701516098497055202488141679844904755441290931197232873575486976347047024369878892029070207954683963351982848651745202236723238645978134929354203523321951760430036586788448404222007310851468591636827827395896860299216294701182726555072092832730314019692434138708554603352084061,
  82677801561112131123066265819708441284772729508623038685738982654836901119810429892928194063251138918102597298704445664556150284431456548145489077495113183083831453080048068226453841929620423169210669772086164681710684276025686088495694,
  780981209303019425638437657864433366264237135769817714479919719323265541686069836762320691697038460753332228508425663062298452535497132347974227387581566174803237612465460413482912779853428188163640277375984967673656021624394,
  10059861667177092129681216472942915241821856415722689960917584974171071882405658774081551414372254185197198981003613327620022179876381051409218903570720666876754927242742422001658259276117332301363200143940,
  8725539099565641464900527109337849758032519936330559537973172396957320381886310693397912928719015186733951651679510674184902177901311747263640763304449727641694111923653536051150859535934,
  51450522225477254426852539825618719342486207933404130869712493209648379963416719413449266622061372366247937260045275850195608802694635482646515927395358599410330780124902863418,
  46793977367521851580797865449875388860606297324378948241894698375880016068019103307460015114030622831931338860199753844603121952171251755662431733805291656557102646,
  13120737255766630853883139475428812831266383124161804090588225121308384591725473934885523421787585667176916294073253619276438573240337271050446422380082,
  12512910133139258245356692768544638975048926745405610117553925986588848084463466084045406567676598182409286773616431108881570666078214112989417008,
  238621936139704641705112223532715314592395489537681845112378969362165328736500251295603366524074216272628947382715105478739730805865580077,
  32017738586307918345702032692879594193935275643019707477557533440441856647371412521077539508554990543788437092183590,
  4386251466227455952270568312418208959338692499093320726121888316416453928892673016843375875530010145,
  24469299945825555538496783739019443265928910793001080392110383539324318430895864158114296350,
  149866376058152636111034276379553134727862605340882228631946931733,
  19001662863269650359772779732023449258918777194000,
  3643896614368542543840776,
  6077136344261460640140808
]
def asymR4L6Chunk_25 : List Nat := [
  1517187900725807002641028472454964506857122871303193382196199952401610600388472901129527249795377258645956929368494014019120836361773562156129414130867449604999380488205074786502576583775853680477671868349709533528183402971216941740454980099108560419705190686222675330214474629944638628186326967831169312038502,
  1028819911773800709677914118195357766042455314226059169006597451932157535071390867977390438847246456385833789880834430488828526072564143066320542343939037816658323119496483418489487817877167238430167747204590196250950112111291442493172030381084418976978881371975450261529537932892,
  13371850165748139202017918582097175314166596921283237665434719955699583507914312615363021538853440972603556787592334238412601282729639004640460595460238143157978423434588583567855116843383340058956859127818729718949288808877041227624576190032,
  67845286396142614689240894884887674353926205809595470006150194463245122687445266451632320859077069967178161570483783309307477670802838676021624089807667105475298497236884329008558458132633071879663219246887275362859703881,
  10059861667177092120979051361765661204262548980134033215181703522107612769244246024878204046089152412798541280618300198457767734428108459312976295616228989430364812996809733063637621505618684755660974851652,
  8725539363196314348985996807247005702943877907901384633680792736950920210073860351778141397372010579076819607496248232015731685690735285096499054991006238685036892477122193449912671143486,
  7935831820938178087986668402300470883949344118416668030273673092351019238506155596970890248820923353715739957429096414865019433983310955777171045449349442413634763825493313082,
  7217596995304282325363221004791349009417377566988879455070132199006327083838197203575030063300673041316253267316232114227811377559746774620711185955481046772363830,
  6564366028427776485155344323995932913897777631527027901116107977305158540180492776902085742967090796588809862077359775378598839021923677018096840738354,
  421542835118898081749952489139070988943766267073901979469606030527286918023453504235991684038713471335134504410671783327672866728202944465123049008,
  37799873889315662710558368852556399120651832616468371448673286059804890941426098525523111057972800088345637648461500706890125813285042733,
  29581568492403360991847848617619762111387788983949076700428360370466614761477518726433369768110724236578916532235814,
  177306249143250378442597153224281285904177001778315179311554436051074599524766208436989162303977959969,
  3989272469177609290300547105931203184633597284189440653966459643628435072780417632941597,
  3628222174645642798709839612873453275055057994875643617458849566810245259801,
  2729571071157821944993558539043196192269,
  6067651211701387952918024,
  3643920858411918523641352
]
def asymR4L6Chunk_26 : List Nat := [
  20984115336179669908523888229372297762840541924680809090365809420353125782529166056669913959059482225970253531747268636275098106708431510712294725956621810614352401278428939590175135423098370817735735713561471027105936834693956071760672731965703824110897919358567098774164142283816328881365748322915,
  18637638398093221247730181924176115582664386473246597136285262534121849658535744600047239176406598677955354748610586185998978031962132718528958089808700559890690174334141871516824916985250487854941422837203179906715512492871780753653947986546096363620630897670050809133569123045869150,
  14357914353419635544050875823993509705051667615779689022229601650762574469360740043372090241382704368276239243658142859126208751291008063396636663949503230194202812446274487662817135222755943238855738591423051962227071404778996385078270411140985789011,
  11060934876879269775772901605183437292842760240823925689095230079253265842596396609766446032772726570679891129315885654347398652700039452973100802525961506140338279479892389477047878395901659991371343044698569151885896,
  62199864751035784487500932928179073057805437094401132208550326486224993289273629767366977105948760538206293795997988575906916446356230214368407950789548570970450037110131226256094561093624815255815746,
  666504170664078206321550937709075348646932448238431713365288477715184163010626895807302517164414775018590478126776664403611521217349996649291467553134505347083120549552066700177999869513683424832,
  64170262342324932467214440700445457222605482352342010638406709549156260759273190226065290379810946903322686343623903595980082849144689620778255838079265836662306468801080,
  7217596777234100841341346257434381637640057761473867272400520137265416446361620353275879684939060180380777161823171437035025466941367552210153756167473477999134262,
  6883236672624684301577843132210764940764532652587504327120530200161877467784825667585814637280972997779410477107063218859369669072093814443144696535934043700,
  6113542270313740252245603540413312995341380997597978599776342892773932818278187707313629279271508672946988694584552461943441821019347250508335,
  37799873889315662710474637186852933660854248240433023962798733477941595420523861119826513917881528389466976158368435184281850418900479533,
  4822734489466616813147300598772078465292444878980485120530725363382123569120658575551678713580602933292114189861,
  28211182110217438690040444009609864813164609338171837217377358798648880735385451721568464761569182400963949092,
  25257542244324583285033763241309456932171367744038536589105522455929245286837715469852,
  6441092552217239296709976691201586920158893429795668076020244,
  6142704536645163829683278920589808524624481107313704466,
  3643920858411918516291080,
  3385960574775813
]
def asymR4L6Chunk_27 : List Nat := [
  20984115336179669908523888229372297762840541924680809090365809420353125782529166056669913959059482225970253531747268636275098110531453391748652226628969809138462196061166030605626475039395812542281349544433621814999638711752987517161028901351201155189435842296831102448571766668139154711156507845219,
  120833742352484860984330542807923147363827116920463157373186267935994811070762706193114750315399351276478830376466831761994991218006673099571628615812692929042375350132801627273756416393555966324687503651287219798326429720215642112448900628693041424241631690893922702752521519018018398,
  1517779717010395962875877604359094031877057183396468584566201190102732409321865908999230451125004772336031575593251091323935224743141492815632088475778069192535093981644269257068773609455210603100255492879538379497975574770163320172190151915293440594,
  11060935211070850428878927883915601318136772476402489922171948949826928558328955542810938734435552286515249334557304735690654236317095848891121851201026938803764156923660955994967062950348690945384697971684930568062536,
  10059861667177092181894205719057424442183001011311650802396702977390634617181573568395645831207742665279267664067243093289435116716212070728063767786219716274970057117924032929786719407743758788945663493700,
  8725539363196314348982603125752177176874796728287715132431763938523259359620642329894244638399849495926001254893213204155458933837305022282511099397119683485809797450876791191239229715006,
  51450522225477254426822365710994953017464182007589473631967041148955982734993053467056633060207299454281794790761869100057092449715160841289352620131449200330022245041480664634,
  327795339653797778952395455738675345337661023192796943735621144129770647696677819682089714129999597900226168925197198757748530938193197922335758320063456712789436982,
  6564366028427776510708414441464248409500757935039793160436816409736519043951481808265314442384795113721919096230596282710841805739195456050154627401266,
  224958100873903563893415102168577302208487232907746203378668393564462093922092146655002490044451858444218134987550184179925300512085946291140084272,
  5830328245462169887776950397885621066420190799962728033770114526983483255363972047234706635590952225967268855391284784565184821780640301,
  197383439304629078279036041840998260820212459443489504087443734427088017670285340390492912037628223269714702370341,
  192757264945928064005400467685894612962029672758879741593431352964998238793739244415216695369589224610581028388,
  25257542244324583285033763241309456932171367744038536589105522455929245286837722820124,
  6441092552217239307873973877436379063516563812132708721639956,
  19924687638515836895649102280286103321270561119794115090,
  6067680071938780026637832,
  5641063221461509
]
def asymR4L6Chunk_28 : List Nat := [
  20012011848621053556506826512265826713263528769665554350716547338892143781496279102765463263139057474904518998338353968049362832328999178205989019501137982878608428559461613844457743847899846666150504245533057030968330425129914398180721962198547874906758462253245075679526690409186806053277281,
  19542980911384411015081548403233918022043866203755327095788746555790668251029552047015127427458171075501290127985145551624091404509257801786331213991624447813394584510913318985217360644088106985624929857149013251549666082900815422901503381837057541661301161571287807583075640121147210597984,
  1517779717010395962875877604359094031877057183396468584566201190102732409321865908999230451125004772336031575593251091323935224743141492815632088475778069192535093981644269257068773609455210603100255492879538379497976858899530986188948085088296173138,
  11060935211070850428878927883915601318136772476402489922316054782308390317465855604385255340852472272335857601711313312625877158822979443669127272327658417455048160938746903395681646184740693840893285300918173428625992,
  10059861971122564163014365370977976743358133241056284461668910389359788124483780417758630745305661414228776449745950279100852421817471051105842543465386340776763683222636789765015561365600810792444531574340,
  8725539099565641412083286357738758113572587697886234407034954444634106131458257290454466906029302565010051738981083774173966556337705911746171710921915445441822989374428372441829358962238,
  538326314383950366178553913549635205270649042495811262719920408235431617137701225778013299314631472629590401434845334245033443090585275023595359492143350884958700816833945881146,
  7048434352767676608969573757822606866344904293245930710707329824270923682371885384005258447090830474664822691892905982364268461748071196170371108033413163659829,
  312609996465490130379100280512500138604794524376675552116032737855692527481725520784463609819411847973085564542004774816273241937821576998077162094176727974452,
  6113542270313740291908961811931370461189480137492150402733888589708928451771679387828021949796144852440534803892020278059947812889431985814063,
  5693679927209150315508933678986856108378933739119329302802328087110175369092485593881331392397453023373224945046787913109390367928876,
  9870945614577406609940613022998359393677205014250854326730840782106043787464507179212094546904490890369183209492006,
  4599318017450920880458164786121443238537258986454472804285313236301786420969732014720311933919087885380131,
  3895773895681259033804117831765642295519369154888686527372941203951852405967579776540,
  23522919271443582405367645659772173438380814850366242778585778973930743790105,
  17696677579795616082635503012708806673933,
  3653341347334281834268168,
  3664011687706889010808328
]
def asymR4L6Chunk_29 : List Nat := [
  20012011848621053617095870175271641970650021660139205809759914794234627709453431374806050201744017275664297003954748348542925390849463810048613002916571853524474222000061248800448510118869386979390938193444373509584469213672090966005270513207362366298468515992285902703833635599306694949982817,
  19084942296273838881915574804725553885798520357627234908376308429750030195315667789479370930290076506577811796270237372822077565078682253690921534932635034567078260146117561687046886601357005921603238684316435715749546194194023729107133688557747682357160596995568555571499188256201556575,
  29387102282099742963732939364468757069177021393498453583853721610375162738435075260632540204269193068196660557896167399202500547371928090803259811775211826293649176557384154726669604799314422176572432561699866960140161372971399298297736209903239545299540,
  10801694215702411834339953914196572459631201191442792126652432886425388338039128786559087072893825007378259747332623884626410329167169373065404313649810925183785447469143889747489996536019520356485963494808569460295,
  9824083659352629032891812961858315665841656655979189414958579076338442940328317317272032421955706158648150403070070010290829106069915009561252807828973374135707090587375060772254200906936918614101171779,
  328776632758060481263093857827502243817453206618802975614625642932371967298023545560296067336168739325787819133503729616980867862052388719450356448956545645096177624172447416789637963145250865728,
  7568198758285024530357124887226980165104101748935316521892504655682261064874784858540746630570715807541392505829678882164321450543048194657836088296698103293658948185656,
  7217596995304282325366028192329051144232597237772939407065580094664691493312639824882947493789239001526551821544843898925023873151356518233516998120095329483228726,
  6883236672624684301577843132210764940764532652587504327120530200161877467784825667585814637280972997779410477107063218859369669072093814443144696535941393972,
  414711507489466869122396568719593901610854360563053662715298034655187782970969990093858456482386965108959968841370723166777041210976101994607151,
  5693679927209150315508933678986856108378933739119330370953678937243950735891885629295713710077412090065985609035323427676915790513708,
  4938480117213815591030991381966487641234708347302733848475296410404782283453461497063036030153128945799494774031910,
  4599318156413257725162299066891782135774122103410734017235681446385371411813289468336228908838167446635043,
  3895773895681259074244124699832854780104595093742305509687043790058802178701125486108,
  148494795423018769304809178511843781063774613136281312264267984365650884691481,
  71456269178106890107980547597808139,
  16876866893573394854197981846531595,
  3393665755551237
]
def asymR4L6Chunk_30 : List Nat := [
  719116928291785928383090866881948259623858921850558457130188349610498337776275003933590961930294059885690742813464055169102343991559376590700724626298059836663336931238357098025891896970693504889305811545919097636600132033051192283747328497380592929998385869309313028385687567273176160127682145,
  18637638398093221247730181924176115582664386473246597136285262534121849658535744600047239176406598677955354748610586185998978031962132718528958089808700559890690174334141871516824914769566694831089451862631249351148213243046932334352631833858076894555335642948017834491776672748013150,
  95321015373423719986814331827974847303169422985056386686041746943817169594215682086860244567450191373820659276444580430535473357712341464603896682950468046326636088292926451164088645927140986164587166926447766130547288208697031939569367454754442066265684,
  22108398540572800699065915651403682703473383753838244158955137985987807119896571178321719272214515180467040216549468028398739421318912464610670282624507729926664394213928730653125617640350795921408033663435080520539720,
  397120739273862837562133933010889634380767235430005359945804499593576317231866889105313321339544301918292240263956581525503011111570641590789163115179180503756289196685498866070339829356080816188945335875,
  328776632758060481263093857827502243817453206618802975614625642932371967298023545560296067336168739325787819133503729616980867862052388719450356448956545645096178908301815082806395896318269326912,
  7568198758285024569637812182172550615557530893795929146358509404793080530418417033970994801778205838189812645335611576377156445188927824883414572346356293965079995493944,
  7217596777234100841341346257434381637640057761473867272400517921581623422509649378703976329982348468732683131111686721904201242894421232464877195439850962217338422,
  357284830477470404519617598082506396980978218418073747856728405654783380505757159680561186561427943223918370807547628580104611135062373623376988434806029173300,
  247128842765675955631233590980893300824202351973757195599821270652399973333385609873144484228987399120271838018280422172538285891679536017311279,
  5693680099236191048230216480416304803668282321871559519181850605097859110963538468313935679640074564089850661895455789033222368658988,
  4938480117213815586759017193844275453690872613045881319124496083523513756125689309131953023014259274149299467858470,
  4599318156413257725160510037288610827781636171993372603866009877247348432875566048526423776917301034095139,
  3895773895681259052339168032674195600736391671843556230984223378808442607119779235356,
  3628222284267597652480198299994574994781839035889495514141243111721168236057,
  16876866893573394854168264953107979,
  2603121825368711419098374191280651,
  5650967426541061
]
def asymR4L6Chunk_31 : List Nat := [
  19542980320918997664492473219868073019050566409417249568279930526105027890618575337518337622315567834430114080329018105122830244473540247306300454587237035390721016114462035369301145083072995829139322810256724847972648626332597637816065579642863686891848869942547054757316845439732183729760,
  19542980320918997664492473219868073019050566409417249568279930526105027890618575337518337622315567834430114080329018105122830244473540247306300454587237035390721016114462035369301145083075211512932346662227699419876065422691576529361631706540104819864126878825257446697411829279293207217760,
  14357914787225109311380624379024514767081014818131448031801374157689890485821267446090919814072947203063584929554041854716350976604217635054031318029193471743770599300207019681980960416878399721067675827031591697668364745547387538130407889612612112979,
  11060934876879269665739143109764614096447567151024467193103604300196670125634118227927748758026377538373670183595461908814192145772216935714903566999317477581607356272692434801680768752161679736258428307502948553852488,
  397120739273862837562133933010889634380767235430005359945804499593576317231866889105313321339544301920507924056980433496477583042126208890038987963598481819908977216154564161325061862330722608639243191875,
  57928138180669196404334999694061894435089031844313878407407139231006979616420255635783559001611553374524415165239103518941743037470349474914183497386141813161854938974980972292060702127688255,
  7749835762634939539049480578866818183797596038343677656845640093145223598898440518805319476343173911045263299489319293464897591322922439601602679724327317141493957082693177,
  61197531072926456896986427975125748846631510116903315199286183880954991111062231279435434703646609214136778205512908550243456696648301716593032682494417034780794422,
  6883236672624684140827130220863104471694174550516102711093599918416015594297112454823146692152575284880664550608418999388694979840393568227421229332400440884,
  6113542455026368782936806612209351483562152513673447478579075685036038183282503189454535022537936490106608091369777563118578758721938243807791,
  36913939345034826865697887877786068028177976797297874963670638162052339277855333124832025799066609113770295498617077028734706366023212,
  285852307567460126267247783461805451221564748919004728011957757614617891698673004537339193460635259965745229486250534,
  29818842733565641889071122457161167817130010242592270930816916227752209312628407516588959385226471856039459,
  202216047783561080040726351334180080537058786724927498419235258542654252701804040674844,
  148494795423018769304809178511843781063774613136281312264267984365650892041753,
  85749025347863468961401205512209931,
  85749025347863555519551403131405835,
  3402471521695237
]

def asymR4L6Chunk : Fin 32 → List Nat
  | ⟨0, _⟩ => asymR4L6Chunk_0
  | ⟨1, _⟩ => asymR4L6Chunk_1
  | ⟨2, _⟩ => asymR4L6Chunk_2
  | ⟨3, _⟩ => asymR4L6Chunk_3
  | ⟨4, _⟩ => asymR4L6Chunk_4
  | ⟨5, _⟩ => asymR4L6Chunk_5
  | ⟨6, _⟩ => asymR4L6Chunk_6
  | ⟨7, _⟩ => asymR4L6Chunk_7
  | ⟨8, _⟩ => asymR4L6Chunk_8
  | ⟨9, _⟩ => asymR4L6Chunk_9
  | ⟨10, _⟩ => asymR4L6Chunk_10
  | ⟨11, _⟩ => asymR4L6Chunk_11
  | ⟨12, _⟩ => asymR4L6Chunk_12
  | ⟨13, _⟩ => asymR4L6Chunk_13
  | ⟨14, _⟩ => asymR4L6Chunk_14
  | ⟨15, _⟩ => asymR4L6Chunk_15
  | ⟨16, _⟩ => asymR4L6Chunk_16
  | ⟨17, _⟩ => asymR4L6Chunk_17
  | ⟨18, _⟩ => asymR4L6Chunk_18
  | ⟨19, _⟩ => asymR4L6Chunk_19
  | ⟨20, _⟩ => asymR4L6Chunk_20
  | ⟨21, _⟩ => asymR4L6Chunk_21
  | ⟨22, _⟩ => asymR4L6Chunk_22
  | ⟨23, _⟩ => asymR4L6Chunk_23
  | ⟨24, _⟩ => asymR4L6Chunk_24
  | ⟨25, _⟩ => asymR4L6Chunk_25
  | ⟨26, _⟩ => asymR4L6Chunk_26
  | ⟨27, _⟩ => asymR4L6Chunk_27
  | ⟨28, _⟩ => asymR4L6Chunk_28
  | ⟨29, _⟩ => asymR4L6Chunk_29
  | ⟨30, _⟩ => asymR4L6Chunk_30
  | ⟨31, _⟩ => asymR4L6Chunk_31
  | ⟨_ + 32, h⟩ => absurd h (by omega)

def W_AsymR4L6 (w : Word) : Prop :=
  ∃ c : Fin 32, ∃ v ∈ asymR4L6Chunk c, decWord (unpack55Word v) = w

def B_AsymR4L6 (w : Word) : Prop :=
  ∃ c : Fin 32, ∃ v ∈ asymR4L6Chunk c, invWord (decWord (unpack55Word v)) = w

theorem AsymR4L6_inv_iff (w : Word) : B_AsymR4L6 w ↔ W_AsymR4L6 (invWord w) := by
  constructor
  · rintro ⟨c, v, hmem, rfl⟩; exact ⟨c, v, hmem, (invWord_invWord _).symm⟩
  · rintro ⟨c, v, hmem, heq⟩; exact ⟨c, v, hmem, by rw [← invWord_invWord w, heq]⟩

def asymR4L6ObsU : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 6, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 63, .neg 49, .neg 55, .pos 1, .pos 49, .neg 54, .neg 69, .neg 1, .neg 1, .neg 2, .neg 7, .pos 1, .pos 2, .neg 13, .pos 1]
  | ⟨2, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 77, .neg 49, .neg 55, .neg 60, .neg 66, .pos 1, .pos 60, .pos 55, .pos 49, .neg 65, .neg 81, .pos 1, .pos 65, .neg 49, .neg 55, .neg 60, .pos 1, .pos 55, .pos 49, .neg 63, .neg 72, .neg 97, .neg 110, .neg 1, .pos 13, .neg 12, .pos 1, .pos 1, .pos 1, .pos 1, .pos 63, .neg 49, .neg 55, .pos 1, .pos 49, .neg 54, .neg 69, .neg 1, .neg 1, .neg 2, .neg 7, .pos 1, .pos 2, .neg 13, .pos 1]
  | ⟨_ + 3, h⟩ => absurd h (by omega)
def asymR4L6ObsV : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 66, .pos 60, .pos 55, .pos 49, .neg 77, .neg 82, .neg 86, .neg 93]
  | ⟨1, _⟩ => [.pos 212, .pos 178, .pos 69, .pos 54, .neg 49, .neg 1, .pos 55, .pos 49, .neg 63, .neg 1, .pos 72, .pos 63, .neg 49, .neg 55, .neg 1, .pos 60, .pos 55, .pos 49, .neg 65, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 81, .pos 65, .neg 49, .neg 55, .neg 60, .neg 1, .pos 66, .pos 60, .pos 55, .pos 49, .neg 77, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 82, .pos 77, .neg 78, .neg 156]
  | ⟨2, _⟩ => [.pos 89, .pos 83, .pos 69, .pos 54, .neg 49, .neg 1, .pos 55, .pos 49, .neg 63, .neg 1, .pos 72, .pos 63, .neg 49, .neg 55, .neg 1, .pos 60, .pos 55, .pos 49, .neg 65, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨_ + 3, h⟩ => absurd h (by omega)
def asymR4L6ObsM1 : Word := [.pos 1]
def asymR4L6ObsM2 : Word := [.pos 54]
def asymR4L6ObsM3 : Word := [.neg 49]
def asymR4L6ObsPre : Word := [.pos 3, .neg 15]
def asymR4L6ObsTail : Word := [.neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
def asymR4L6ObsP1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 65, .neg 49, .neg 55, .neg 60, .pos 1, .pos 55, .pos 49, .neg 63, .neg 72, .pos 1, .pos 63, .neg 49, .neg 55, .pos 1, .pos 49, .neg 54, .neg 69, .neg 83]
  | ⟨2, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 49, .neg 54, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1]
  | ⟨_ + 3, h⟩ => absurd h (by omega)
def asymR4L6ObsQ1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 82, .pos 77, .neg 78, .neg 92]
  | ⟨1, _⟩ => [.pos 69, .pos 54, .neg 49, .neg 1, .pos 55, .pos 49, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨2, _⟩ => [.pos 69, .pos 54, .neg 49, .neg 1, .pos 55, .pos 49, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1, .pos 12, .neg 13, .pos 1, .pos 110, .pos 97, .pos 72, .pos 63, .neg 49, .neg 55, .neg 1, .pos 60, .pos 55, .pos 49, .neg 65, .neg 1, .pos 81, .pos 65, .neg 49, .neg 55, .neg 60, .neg 1, .pos 66, .pos 60, .pos 55, .pos 49, .neg 77, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨_ + 3, h⟩ => absurd h (by omega)
def asymR4L6ObsP2 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 69]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 65, .neg 49, .neg 55, .neg 60, .pos 1, .pos 55, .pos 49, .neg 63, .neg 72, .pos 1, .pos 63, .neg 49, .neg 55, .pos 1, .pos 49, .neg 54, .neg 69, .neg 83, .pos 1, .pos 69]
  | ⟨2, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 49, .neg 54, .neg 1, .pos 69]
  | ⟨_ + 3, h⟩ => absurd h (by omega)
def asymR4L6ObsQ2 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 49, .neg 1, .pos 55, .pos 49, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 72, .pos 63, .neg 49, .neg 55, .neg 1, .pos 60, .pos 55, .pos 49, .neg 65, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 81, .pos 65, .neg 49, .neg 55, .neg 60, .neg 1, .pos 66, .pos 60, .pos 55, .pos 49, .neg 77, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 82, .pos 77, .neg 78, .neg 180]
  | ⟨1, _⟩ => [.neg 49, .neg 1, .pos 55, .pos 49, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨2, _⟩ => [.neg 49, .neg 1, .pos 55, .pos 49, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1, .pos 12, .neg 13, .pos 1, .pos 110, .pos 97, .pos 72, .pos 63, .neg 49, .neg 55, .neg 1, .pos 60, .pos 55, .pos 49, .neg 65, .neg 1, .pos 81, .pos 65, .neg 49, .neg 55, .neg 60, .neg 1, .pos 66, .pos 60, .pos 55, .pos 49, .neg 77, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨_ + 3, h⟩ => absurd h (by omega)
def asymR4L6ObsP3 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 69, .pos 54]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 65, .neg 49, .neg 55, .neg 60, .pos 1, .pos 55, .pos 49, .neg 63, .neg 72, .pos 1, .pos 63, .neg 49, .neg 55, .pos 1, .pos 49, .neg 54, .neg 69, .neg 83, .pos 1, .pos 69, .pos 54]
  | ⟨2, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 49, .neg 54, .neg 1, .pos 69, .pos 54]
  | ⟨_ + 3, h⟩ => absurd h (by omega)
def asymR4L6ObsQ3 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 1, .pos 55, .pos 49, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 72, .pos 63, .neg 49, .neg 55, .neg 1, .pos 60, .pos 55, .pos 49, .neg 65, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 81, .pos 65, .neg 49, .neg 55, .neg 60, .neg 1, .pos 66, .pos 60, .pos 55, .pos 49, .neg 77, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 82, .pos 77, .neg 78, .neg 180]
  | ⟨1, _⟩ => [.neg 1, .pos 55, .pos 49, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨2, _⟩ => [.neg 1, .pos 55, .pos 49, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1, .pos 12, .neg 13, .pos 1, .pos 110, .pos 97, .pos 72, .pos 63, .neg 49, .neg 55, .neg 1, .pos 60, .pos 55, .pos 49, .neg 65, .neg 1, .pos 81, .pos 65, .neg 49, .neg 55, .neg 60, .neg 1, .pos 66, .pos 60, .pos 55, .pos 49, .neg 77, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨_ + 3, h⟩ => absurd h (by omega)

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private def checkAsymR4L6Packed (v : Nat) : Bool := checkJointNfa4Only m4_6 asymR4L6Nfa4OpNat v
private theorem asymR4L6Chunk_0_ok : asymR4L6Chunk_0.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_1_ok : asymR4L6Chunk_1.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_2_ok : asymR4L6Chunk_2.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_3_ok : asymR4L6Chunk_3.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_4_ok : asymR4L6Chunk_4.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_5_ok : asymR4L6Chunk_5.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_6_ok : asymR4L6Chunk_6.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_7_ok : asymR4L6Chunk_7.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_8_ok : asymR4L6Chunk_8.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_9_ok : asymR4L6Chunk_9.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_10_ok : asymR4L6Chunk_10.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_11_ok : asymR4L6Chunk_11.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_12_ok : asymR4L6Chunk_12.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_13_ok : asymR4L6Chunk_13.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_14_ok : asymR4L6Chunk_14.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_15_ok : asymR4L6Chunk_15.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_16_ok : asymR4L6Chunk_16.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_17_ok : asymR4L6Chunk_17.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_18_ok : asymR4L6Chunk_18.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_19_ok : asymR4L6Chunk_19.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_20_ok : asymR4L6Chunk_20.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_21_ok : asymR4L6Chunk_21.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_22_ok : asymR4L6Chunk_22.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_23_ok : asymR4L6Chunk_23.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_24_ok : asymR4L6Chunk_24.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_25_ok : asymR4L6Chunk_25.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_26_ok : asymR4L6Chunk_26.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_27_ok : asymR4L6Chunk_27.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_28_ok : asymR4L6Chunk_28.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_29_ok : asymR4L6Chunk_29.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_30_ok : asymR4L6Chunk_30.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_31_ok : asymR4L6Chunk_31.all checkAsymR4L6Packed = true := Eq.refl true
private theorem asymR4L6Chunk_all_ok (c : Fin 32) : (asymR4L6Chunk c).all checkAsymR4L6Packed = true := by
  rcases c with ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact asymR4L6Chunk_0_ok
  | 1, _ => exact asymR4L6Chunk_1_ok
  | 2, _ => exact asymR4L6Chunk_2_ok
  | 3, _ => exact asymR4L6Chunk_3_ok
  | 4, _ => exact asymR4L6Chunk_4_ok
  | 5, _ => exact asymR4L6Chunk_5_ok
  | 6, _ => exact asymR4L6Chunk_6_ok
  | 7, _ => exact asymR4L6Chunk_7_ok
  | 8, _ => exact asymR4L6Chunk_8_ok
  | 9, _ => exact asymR4L6Chunk_9_ok
  | 10, _ => exact asymR4L6Chunk_10_ok
  | 11, _ => exact asymR4L6Chunk_11_ok
  | 12, _ => exact asymR4L6Chunk_12_ok
  | 13, _ => exact asymR4L6Chunk_13_ok
  | 14, _ => exact asymR4L6Chunk_14_ok
  | 15, _ => exact asymR4L6Chunk_15_ok
  | 16, _ => exact asymR4L6Chunk_16_ok
  | 17, _ => exact asymR4L6Chunk_17_ok
  | 18, _ => exact asymR4L6Chunk_18_ok
  | 19, _ => exact asymR4L6Chunk_19_ok
  | 20, _ => exact asymR4L6Chunk_20_ok
  | 21, _ => exact asymR4L6Chunk_21_ok
  | 22, _ => exact asymR4L6Chunk_22_ok
  | 23, _ => exact asymR4L6Chunk_23_ok
  | 24, _ => exact asymR4L6Chunk_24_ok
  | 25, _ => exact asymR4L6Chunk_25_ok
  | 26, _ => exact asymR4L6Chunk_26_ok
  | 27, _ => exact asymR4L6Chunk_27_ok
  | 28, _ => exact asymR4L6Chunk_28_ok
  | 29, _ => exact asymR4L6Chunk_29_ok
  | 30, _ => exact asymR4L6Chunk_30_ok
  | 31, _ => exact asymR4L6Chunk_31_ok
  | _ + 32, h => omega

private theorem asymR4L6_obs_diag : ∀ i : Fin 3, W_AsymR4L6 (asymR4L6ObsU i ++ asymR4L6ObsV i)
  | ⟨0, _⟩ => ⟨⟨30, by decide⟩, asymR4L6Chunk_30[16]'(by decide), List.getElem_mem (l := asymR4L6Chunk_30) (n := 16) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨10, by decide⟩, asymR4L6Chunk_10[2]'(by decide), List.getElem_mem (l := asymR4L6Chunk_10) (n := 2) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨5, by decide⟩, asymR4L6Chunk_5[2]'(by decide), List.getElem_mem (l := asymR4L6Chunk_5) (n := 2) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem asymR4L6_obs_upper : ∀ i j : Fin 3, i.val < j.val → B_AsymR4L6 (asymR4L6ObsU i ++ asymR4L6ObsV j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨18, by decide⟩, asymR4L6Chunk_18[6]'(by decide), List.getElem_mem (l := asymR4L6Chunk_18) (n := 6) (by decide), by rfl⟩
  · exact ⟨⟨30, by decide⟩, asymR4L6Chunk_30[13]'(by decide), List.getElem_mem (l := asymR4L6Chunk_30) (n := 13) (by decide), by rfl⟩
  · exact ⟨⟨5, by decide⟩, asymR4L6Chunk_5[9]'(by decide), List.getElem_mem (l := asymR4L6Chunk_5) (n := 9) (by decide), by rfl⟩
private theorem asymR4L6_obs_ann : ∀ i : Fin 3, B_AsymR4L6 (asymR4L6ObsU i ++ (asymR4L6ObsM1 ++ (asymR4L6ObsM1 ++ (asymR4L6ObsM1 ++ (asymR4L6ObsM2 ++ (asymR4L6ObsM3 ++ asymR4L6ObsTail))))))
  | ⟨0, _⟩ => ⟨⟨21, by decide⟩, asymR4L6Chunk_21[15]'(by decide), List.getElem_mem (l := asymR4L6Chunk_21) (n := 15) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨13, by decide⟩, asymR4L6Chunk_13[12]'(by decide), List.getElem_mem (l := asymR4L6Chunk_13) (n := 12) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨28, by decide⟩, asymR4L6Chunk_28[5]'(by decide), List.getElem_mem (l := asymR4L6Chunk_28) (n := 5) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem asymR4L6_obs_pre : W_AsymR4L6 (asymR4L6ObsPre ++ asymR4L6ObsTail) :=
  ⟨⟨24, by decide⟩, asymR4L6Chunk_24[16]'(by decide), List.getElem_mem (l := asymR4L6Chunk_24) (n := 16) (by decide), by rfl⟩
private theorem asymR4L6_obs_p1_diag : ∀ i : Fin 3, W_AsymR4L6 ((asymR4L6ObsP1 i ++ asymR4L6ObsM1) ++ asymR4L6ObsQ1 i)
  | ⟨0, _⟩ => ⟨⟨29, by decide⟩, asymR4L6Chunk_29[16]'(by decide), List.getElem_mem (l := asymR4L6Chunk_29) (n := 16) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨29, by decide⟩, asymR4L6Chunk_29[11]'(by decide), List.getElem_mem (l := asymR4L6Chunk_29) (n := 11) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨28, by decide⟩, asymR4L6Chunk_28[5]'(by decide), List.getElem_mem (l := asymR4L6Chunk_28) (n := 5) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem asymR4L6_obs_p1_upper : ∀ i j : Fin 3, i.val < j.val → B_AsymR4L6 ((asymR4L6ObsP1 i ++ asymR4L6ObsM1) ++ asymR4L6ObsQ1 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨10, by decide⟩, asymR4L6Chunk_10[14]'(by decide), List.getElem_mem (l := asymR4L6Chunk_10) (n := 14) (by decide), by rfl⟩
  · exact ⟨⟨9, by decide⟩, asymR4L6Chunk_9[8]'(by decide), List.getElem_mem (l := asymR4L6Chunk_9) (n := 8) (by decide), by rfl⟩
  · exact ⟨⟨27, by decide⟩, asymR4L6Chunk_27[4]'(by decide), List.getElem_mem (l := asymR4L6Chunk_27) (n := 4) (by decide), by rfl⟩
private theorem asymR4L6_obs_p2_diag : ∀ i : Fin 3, W_AsymR4L6 ((asymR4L6ObsP2 i ++ asymR4L6ObsM2) ++ asymR4L6ObsQ2 i)
  | ⟨0, _⟩ => ⟨⟨1, by decide⟩, asymR4L6Chunk_1[4]'(by decide), List.getElem_mem (l := asymR4L6Chunk_1) (n := 4) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨29, by decide⟩, asymR4L6Chunk_29[11]'(by decide), List.getElem_mem (l := asymR4L6Chunk_29) (n := 11) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨31, by decide⟩, asymR4L6Chunk_31[8]'(by decide), List.getElem_mem (l := asymR4L6Chunk_31) (n := 8) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem asymR4L6_obs_p2_upper : ∀ i j : Fin 3, i.val < j.val → B_AsymR4L6 ((asymR4L6ObsP2 i ++ asymR4L6ObsM2) ++ asymR4L6ObsQ2 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨6, by decide⟩, asymR4L6Chunk_6[15]'(by decide), List.getElem_mem (l := asymR4L6Chunk_6) (n := 15) (by decide), by rfl⟩
  · exact ⟨⟨14, by decide⟩, asymR4L6Chunk_14[10]'(by decide), List.getElem_mem (l := asymR4L6Chunk_14) (n := 10) (by decide), by rfl⟩
  · exact ⟨⟨27, by decide⟩, asymR4L6Chunk_27[4]'(by decide), List.getElem_mem (l := asymR4L6Chunk_27) (n := 4) (by decide), by rfl⟩
private theorem asymR4L6_obs_p3_diag : ∀ i : Fin 3, W_AsymR4L6 ((asymR4L6ObsP3 i ++ asymR4L6ObsM3) ++ asymR4L6ObsQ3 i)
  | ⟨0, _⟩ => ⟨⟨1, by decide⟩, asymR4L6Chunk_1[4]'(by decide), List.getElem_mem (l := asymR4L6Chunk_1) (n := 4) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨29, by decide⟩, asymR4L6Chunk_29[11]'(by decide), List.getElem_mem (l := asymR4L6Chunk_29) (n := 11) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨31, by decide⟩, asymR4L6Chunk_31[8]'(by decide), List.getElem_mem (l := asymR4L6Chunk_31) (n := 8) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem asymR4L6_obs_p3_upper : ∀ i j : Fin 3, i.val < j.val → B_AsymR4L6 ((asymR4L6ObsP3 i ++ asymR4L6ObsM3) ++ asymR4L6ObsQ3 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨6, by decide⟩, asymR4L6Chunk_6[15]'(by decide), List.getElem_mem (l := asymR4L6Chunk_6) (n := 15) (by decide), by rfl⟩
  · exact ⟨⟨14, by decide⟩, asymR4L6Chunk_14[10]'(by decide), List.getElem_mem (l := asymR4L6Chunk_14) (n := 10) (by decide), by rfl⟩
  · exact ⟨⟨27, by decide⟩, asymR4L6Chunk_27[4]'(by decide), List.getElem_mem (l := asymR4L6Chunk_27) (n := 4) (by decide), by rfl⟩
end

/-- Concrete `E2ThreeFactorObs15Schema` instantiation on `Asym_R4L6_n4e1_n4e2(2094)` (`1,164` unfiltered words)! -/
def asymR4L6Obs15Schema : E2ThreeFactorObs15Schema W_AsymR4L6 B_AsymR4L6 where
  u := asymR4L6ObsU; v := asymR4L6ObsV; hdiag := asymR4L6_obs_diag; hupper := asymR4L6_obs_upper
  m1 := asymR4L6ObsM1; m2 := asymR4L6ObsM2; m3 := asymR4L6ObsM3; pre := asymR4L6ObsPre; tail := asymR4L6ObsTail
  hann := asymR4L6_obs_ann; hpre := asymR4L6_obs_pre
  p1 := asymR4L6ObsP1; q1 := asymR4L6ObsQ1; hdiag1 := asymR4L6_obs_p1_diag; hupper1 := asymR4L6_obs_p1_upper
  p2 := asymR4L6ObsP2; q2 := asymR4L6ObsQ2; hdiag2 := asymR4L6_obs_p2_diag; hupper2 := asymR4L6_obs_p2_upper
  p3 := asymR4L6ObsP3; q3 := asymR4L6ObsQ3; hdiag3 := asymR4L6_obs_p3_diag; hupper3 := asymR4L6_obs_p3_upper

/-- `[机证]` 20TH ATLAS FAMILY `Asym_R4L6_n4e1_n4e2(2094)` (`64`c / `79` AST, `1,164` UNFILTERED WORDS):
    Direct instantiation of `theorem_general_e2_3factor_obs15_forces_rK_ge_4_every_field` proves `4 <= r_K`
    over EVERY `[FieldK K]` (char 0 AND finite characteristic)! -/
theorem theorem_AsymR4L6_rK_ge_4_every_field (K : Type) [FieldK K] :
    utAsymR4L6N4E1N4E2.isClosed 0 = true ∧
    utAsymR4L6N4E1N4E2.astSize = 79 ∧
    (∀ w, B_AsymR4L6 w ↔ W_AsymR4L6 (invWord w)) ∧
    (∀ w, W_AsymR4L6 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_AsymR4L6 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_AsymR4L6 B_AsymR4L6) := by
  refine ⟨utAsymR4L6N4E1N4E2_isClosed, utAsymR4L6N4E1N4E2_astSize, AsymR4L6_inv_iff, ?_, ?_,
    theorem_general_e2_3factor_obs15_forces_rK_ge_4_every_field K W_AsymR4L6 B_AsymR4L6 asymR4L6Obs15Schema⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Only_sound m4_6 asymR4L6Nfa4OpNat (List.all_eq_true.mp (asymR4L6Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Only_sound m4_6 asymR4L6Nfa4OpNat (List.all_eq_true.mp (asymR4L6Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩

/-- `[机证]` 20TH ATLAS FAMILY CROWN JEWEL (`Asym_R4L6_n4e1_n4e2(2094)`, `64`c / `79` AST, `1,164` UNFILTERED WORDS):
    Over EVERY `[OrderedFieldK K]`, EXACT Side-B `4 = r_K = r_+ = r_NFA` holds! -/
theorem theorem_AsymR4L6_exact_rK_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utAsymR4L6N4E1N4E2.isClosed 0 = true ∧
    utAsymR4L6N4E1N4E2.astSize = 79 ∧
    (∀ w, B_AsymR4L6 w ↔ W_AsymR4L6 (invWord w)) ∧
    (∀ w, W_AsymR4L6 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_AsymR4L6 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_AsymR4L6 B_AsymR4L6) ∧
    SignedPromiseCertifies (nfaToNonNeg K asymR4L6NFA4).rep W_AsymR4L6 B_AsymR4L6 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_AsymR4L6 B_AsymR4L6) ∧
    NonNegPromiseCertifies (nfaToNonNeg K asymR4L6NFA4) W_AsymR4L6 B_AsymR4L6 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_AsymR4L6 B_AsymR4L6) ∧
    NFAPromiseCertifies asymR4L6NFA4 W_AsymR4L6 B_AsymR4L6 := by
  have hbase := theorem_AsymR4L6_rK_ge_4_every_field K
  have h4 := hbase.2.2.2.2.2
  have hnfa : NFAPromiseCertifies asymR4L6NFA4 W_AsymR4L6 B_AsymR4L6 := by
    constructor
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointNfa4Only_sound m4_6 asymR4L6Nfa4OpNat (List.all_eq_true.mp (asymR4L6Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      exact (evalNfa4Nat_iff m4_6 asymR4L6Nfa4OpNat (unpack55Word v) hpd.1).mp hc.2.1
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointNfa4Only_sound m4_6 asymR4L6Nfa4OpNat (List.all_eq_true.mp (asymR4L6Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff m4_6 asymR4L6Nfa4OpNat (invWordNat (unpack55Word v)) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2.2] at ht; cases ht
  have hnn := theorem_nfa_compiles_to_nonneg K asymR4L6NFA4 W_AsymR4L6 B_AsymR4L6 hnfa
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1,
    h4, hnn,
    fun r hr nn hcert => h4 r hr nn.rep hcert, hnn,
    fun r hr A hA => h4 r hr (nfaToNonNeg K A).rep (theorem_nfa_compiles_to_nonneg K A W_AsymR4L6 B_AsymR4L6 hA),
    hnfa⟩

end Track63EAsymR4L6SideB
