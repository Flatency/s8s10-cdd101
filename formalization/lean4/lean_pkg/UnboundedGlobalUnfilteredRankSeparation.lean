/-
  Track 53E:
    EXACT FULL_1464 `r_K = 3 < 4 = r_+ = r_NFA` CLOSURE,
    SECOND CLOSED-UTLC FAMILY `utNestLK4D5E2(1681)` (`E2_alone`, `E2_sym`, `E2_cone`),
    UNIVERSAL `r_+ = r_NFA` EQUIVALENCE, AND GENERAL `CausalDAG` TRIANGLE-FREE DICHOTOMY!

    Standalone pure-kernel Lean 4.24.0 formalization over EVERY ordered field `[OrderedFieldK K]`
    (zero external dependencies, zero placeholders, zero trusted escape hatches):
      1. `theorem_nonneg_iff_nfa`:
         Universal equivalence `r_+(W, B) = r_NFA(W, B)` over EVERY `[OrderedFieldK K]`.
      2. Pillar 1 — EXACT TIGHT `r_K = 3 < 4 = r_+ = r_NFA` CLOSURE ON ALL FOUR TIERS OF `utNestLK4D5E1(1464)`:
         * `theorem_H7_alone_exact_3_vs_4` (Chen-2 3D WFA + 8-custom-letter 4-state NFA),
         * `theorem_H7_sym_exact_3_vs_4` (`24` words, Chen-2 3D WFA + 15-custom-letter 4-state NFA),
         * `theorem_H7_cone_exact_3_vs_4` (`148` words, Chen-2 3D WFA + 17-custom+8-full 4-state NFA),
         * `theorem_Full1464_exact_rK_3_vs_rplus_rNFA_4` (HISTORIC CROWN JEWEL: ENTIRE UNFILTERED
           1,464-step FIFO trace, `499` pos + `499` neg = `998` words, ZERO filtering, ZERO truncation:
           EXACT `r_K = 3` via 90-matrix `Z^(3x3)` WFA AND EXACT `r_+ = r_NFA = 4` via 4-state NFA
           with `52` custom + `16` full + `120` zero + `160` identity letters!).
      3. Pillar 2 — BRAND-NEW SECOND 32-CELL CLOSED-UTLC FAMILY `utNestLK4D5E2(1681)`:
         * `theorem_H7E2_universal_lower_bounds` (7-vertex 12-edge 4-critical `H_7^(E2)`),
         * `theorem_E2_alone_exact_3_vs_4` (EXACT `r_K = 3 < 4 = r_+ = r_NFA` via Chen-2 + 9-letter 4-state NFA),
         * `theorem_E2_sym_exact_3_vs_4` (`28` words involution-symmetric, EXACT `r_K = 3 < 4 = r_+ = r_NFA`),
         * `theorem_E2_cone_142word_lower_bounds` (`157` causal steps, `71` pos + `71` neg = `142` words, `K_3` + `H_7^(E2)`).
      4. Pillar 3 — GENERAL `CausalDAG` CONFLICT PROPAGATION & TRIANGLE-FREE SCHEDULE DICHOTOMY:
         * `theorem_causal_cone_is_valid_schedule`, `theorem_causal_cone_minimality`,
         * `theorem_causal_cone_conflict_propagation`,
         * `theorem_trifree_schedule_iff_cone_trifree` (exact IFF dichotomy over all valid schedules),
         * `theorem_three_real_utlc_causal_cones_contain_K3` (instantiated across `utNestLK4D5E1`,
           `utMut9_MixL3R4_Dkeep1`, and `utNestLK4D5E2`).
-/

namespace Track53E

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

-- ============================================================================
-- SECTION 4: TWO GENERAL 3D SIGNED WFA FAMILIES OVER EVERY `[OrderedFieldK K]`
--   4A. 3D Unipotent Chen-2 WFA `chen2Rep3Gen K x y z` (exact `UT_3(Z)`)
--   4B. General 3D Integer Matrix WFA `intMat3Rep K opFn` (exact `M_3(Z)`)
-- ============================================================================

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

-- 4A. 3D Unipotent Chen-2 WFA: M(a) = [[1, x(a), z(a)], [0, 1, y(a)], [0, 0, 1]]
def chen2Rep3Gen (K : Type) [OrderedFieldK K]
    (x y z : SignedLetter → Int) : LinearRep K 3 where
  alpha := vec3 FieldK.one FieldK.zero FieldK.zero
  mat := fun a =>
    fun i j =>
      match i.val, j.val with
      | 0, 0 => FieldK.one
      | 0, 1 => OrderedFieldK.intCast K (x a)
      | 0, 2 => OrderedFieldK.intCast K (z a)
      | 1, 1 => FieldK.one
      | 1, 2 => OrderedFieldK.intCast K (y a)
      | 2, 2 => FieldK.one
      | _, _ => FieldK.zero
  omega := vec3 FieldK.zero FieldK.zero FieldK.one

def chen2EvalAux (x y z : SignedLetter → Int) : Int → Int → Word → Int
  | _, s, [] => s
  | ax, s, a :: rest =>
    withStrictInt (Int.add s (Int.add (z a) (Int.mul ax (y a)))) fun s' =>
    withStrictInt (Int.add ax (x a)) fun ax' =>
    chen2EvalAux x y z ax' s' rest

def chen2EvalInt (x y z : SignedLetter → Int) (w : Word) : Int :=
  chen2EvalAux x y z (Int.ofNat 0) (Int.ofNat 0) w

theorem chen2Rep3Gen_fwd (K : Type) [OrderedFieldK K]
    (x y z : SignedLetter → Int) (w : Word) :
    ∀ (ax s : Int),
      fwdVec { chen2Rep3Gen K x y z with
        alpha := vec3 FieldK.one (OrderedFieldK.intCast K ax) (OrderedFieldK.intCast K s) } w 2 =
      OrderedFieldK.intCast K (chen2EvalAux x y z ax s w) := by
  induction w with
  | nil => intro ax s; rfl
  | cons a rest ih =>
    intro ax s
    have hvec : FieldK.vecMat
        (vec3 FieldK.one (OrderedFieldK.intCast K ax) (OrderedFieldK.intCast K s))
        ((chen2Rep3Gen K x y z).mat a) =
        vec3 FieldK.one
          (OrderedFieldK.intCast K (Int.add ax (x a)))
          (OrderedFieldK.intCast K (Int.add s (Int.add (z a) (Int.mul ax (y a))))) := by
      funext j
      have fin_cases_3 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
      rcases fin_cases_3 with hj | hj | hj
      · have hj' : j = 0 := Fin.ext hj
        subst hj'
        rw [FieldK.vecMat3_eq]
        simp only [vec3, chen2Rep3Gen, FieldK.one_mul, FieldK.mul_zero, FieldK.add_zero]
      · have hj' : j = 1 := Fin.ext hj
        subst hj'
        rw [FieldK.vecMat3_eq]
        simp only [vec3, chen2Rep3Gen, FieldK.one_mul, FieldK.mul_one, FieldK.mul_zero, FieldK.add_zero]
        rw [OrderedFieldK.intCast_add, FieldK.add_comm]
      · have hj' : j = 2 := Fin.ext hj
        subst hj'
        rw [FieldK.vecMat3_eq]
        simp only [vec3, chen2Rep3Gen, FieldK.one_mul, FieldK.mul_one]
        rw [OrderedFieldK.intCast_add, OrderedFieldK.intCast_add, OrderedFieldK.intCast_mul]
        rw [FieldK.add_comm (OrderedFieldK.intCast K s)]
        rw [FieldK.add_assoc]
    change fwdVec { chen2Rep3Gen K x y z with
      alpha := FieldK.vecMat (vec3 FieldK.one (OrderedFieldK.intCast K ax) (OrderedFieldK.intCast K s))
                             ((chen2Rep3Gen K x y z).mat a) } rest 2 = _
    rw [hvec, ih]
    change OrderedFieldK.intCast K (chen2EvalAux x y z (Int.add ax (x a)) (Int.add s (Int.add (z a) (Int.mul ax (y a)))) rest) =
      OrderedFieldK.intCast K (withStrictInt (Int.add s (Int.add (z a) (Int.mul ax (y a)))) fun s' =>
        withStrictInt (Int.add ax (x a)) fun ax' => chen2EvalAux x y z ax' s' rest)
    rw [withStrictInt_eq, withStrictInt_eq]

theorem chen2Rep3Gen_eval (K : Type) [OrderedFieldK K]
    (x y z : SignedLetter → Int) (w : Word) :
    evalRep (chen2Rep3Gen K x y z) w = OrderedFieldK.intCast K (chen2EvalInt x y z w) := by
  unfold evalRep
  rw [FieldK.dot3_eq]
  simp only [chen2Rep3Gen, vec3, FieldK.mul_zero, FieldK.mul_one, FieldK.zero_add]
  exact chen2Rep3Gen_fwd K x y z w (Int.ofNat 0) (Int.ofNat 0)

def chen2EvalAuxNat (x y z : Nat → Int) : Int → Int → List Nat → Int
  | _, s, [] => s
  | ax, s, k :: rest =>
    withStrictInt (Int.add s (Int.add (z k) (Int.mul ax (y k)))) fun s' =>
    withStrictInt (Int.add ax (x k)) fun ax' =>
    chen2EvalAuxNat x y z ax' s' rest

def chen2EvalNat (x y z : Nat → Int) (ns : List Nat) : Int :=
  chen2EvalAuxNat x y z (Int.ofNat 0) (Int.ofNat 0) ns

theorem chen2EvalAux_decWord (x y z : Nat → Int) (ns : List Nat)
    (h : ns.all (fun k => Nat.ble 1 k) = true) :
    ∀ ax s,
      chen2EvalAux (fun l => x (encLetter l)) (fun l => y (encLetter l)) (fun l => z (encLetter l)) ax s (decWord ns) =
      chen2EvalAuxNat x y z ax s ns := by
  induction ns with
  | nil => intro ax s; rfl
  | cons k rest ih =>
    intro ax s
    have hcons : Nat.ble 1 k = true ∧ rest.all (fun m => Nat.ble 1 m) = true := by
      simpa [List.all, Bool.and_eq_true] using h
    have hk : encLetter (decLetter k) = k := encLetter_decLetter (Nat.le_of_ble_eq_true hcons.1)
    unfold decWord
    simp only [List.map_cons, chen2EvalAux, chen2EvalAuxNat, withStrictInt_eq, hk]
    exact ih hcons.2 _ _

theorem chen2Rep3Gen_eval_decWord (K : Type) [OrderedFieldK K]
    (x y z : Nat → Int) (ns : List Nat) (h : ns.all (fun k => Nat.ble 1 k) = true) :
    evalRep (chen2Rep3Gen K (fun l => x (encLetter l)) (fun l => y (encLetter l)) (fun l => z (encLetter l))) (decWord ns) =
    OrderedFieldK.intCast K (chen2EvalNat x y z ns) := by
  rw [chen2Rep3Gen_eval]
  exact congrArg (OrderedFieldK.intCast K) (chen2EvalAux_decWord x y z ns h 0 0)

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
-- SECTION 4C (NEW IN 53E): FAST PURE-KERNEL 4-STATE NFA EVALUATOR & SOUNDNESS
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

def Mask4.acc11 (m : Mask4) : Bool := m.b0 || m.b1 || m.b3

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

def nfa4OfOp (opFn : SignedLetter → Nfa4Op) : PromiseSafeNFA 4 where
  init := fun q => q.val = 0
  accept := fun q => q.val = 0 ∨ q.val = 1 ∨ q.val = 3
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

theorem Mask4.acc11_iff (m : Mask4) :
    m.acc11 = true ↔ ∃ q : Fin 4, m.get q = true ∧ (q.val = 0 ∨ q.val = 1 ∨ q.val = 3) := by
  unfold Mask4.acc11
  constructor
  · intro h
    simp only [Bool.or_eq_true] at h
    rcases h with (h0 | h1) | h3
    · exact ⟨⟨0, by decide⟩, h0, Or.inl rfl⟩
    · exact ⟨⟨1, by decide⟩, h1, Or.inr (Or.inl rfl)⟩
    · exact ⟨⟨3, by decide⟩, h3, Or.inr (Or.inr rfl)⟩
  · rintro ⟨⟨v, hv⟩, hget, hacc⟩
    rcases hacc with rfl | rfl | rfl
    · simp [Mask4.get] at hget; simp [hget]
    · simp [Mask4.get] at hget; simp [hget]
    · simp [Mask4.get] at hget; simp [hget]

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
    · intro h
      exact ⟨q2, h, Nat.beq_eq.mpr rfl⟩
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
    cases hop : opFn a with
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

theorem evalNfa4Aux_get (opFn : SignedLetter → Nfa4Op) (w : Word) :
    ∀ (s : Mask4) (qf : Fin 4),
      (evalNfa4Aux opFn s w).get qf = true ↔
      ∃ q0 : Fin 4, s.get q0 = true ∧ nfaRun (nfa4OfOp opFn) q0 w qf := by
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

def evalNfa4Bool (opFn : SignedLetter → Nfa4Op) (w : Word) : Bool :=
  (evalNfa4Aux opFn m4_1 w).acc11

theorem evalNfa4Bool_iff (opFn : SignedLetter → Nfa4Op) (w : Word) :
    evalNfa4Bool opFn w = true ↔ nfaAccepts (nfa4OfOp opFn) w := by
  unfold evalNfa4Bool nfaAccepts
  rw [Mask4.acc11_iff]
  constructor
  · rintro ⟨qf, hget, hacc⟩
    rcases (evalNfa4Aux_get opFn w m4_1 qf).mp hget with ⟨q0, h0, hrun⟩
    exact ⟨q0, qf, (m4_1_get_iff q0).mp h0, hrun, hacc⟩
  · rintro ⟨q0, qf, hi, hrun, hacc⟩
    exact ⟨qf, (evalNfa4Aux_get opFn w m4_1 qf).mpr ⟨q0, (m4_1_get_iff q0).mpr hi, hrun⟩, hacc⟩

def evalNfa4AuxNat (f : Nat → Nfa4Op) : Mask4 → List Nat → Mask4
  | s, [] => s
  | s, k :: rest =>
    match f k with
    | .id => evalNfa4AuxNat f s rest
    | .zero => m4_0
    | op => evalNfa4AuxNat f (stepMask4 op s) rest

def evalNfa4Nat (f : Nat → Nfa4Op) (ns : List Nat) : Bool :=
  (evalNfa4AuxNat f m4_1 ns).acc11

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

theorem evalNfa4Nat_iff (f : Nat → Nfa4Op) (ns : List Nat)
    (h : ns.all (fun k => Nat.ble 1 k) = true) :
    evalNfa4Nat f ns = true ↔ nfaAccepts (nfa4OfOp (fun l => f (encLetter l))) (decWord ns) := by
  rw [← evalNfa4Bool_iff]
  unfold evalNfa4Bool evalNfa4Nat
  rw [evalNfa4Aux_decWord f ns h m4_1]

-- ============================================================================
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

def H7Edge (i j : Fin 7) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 5) ∨ (i = 0 ∧ j = 6) ∨
  (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 4) ∨ (i = 3 ∧ j = 5) ∨
  (i = 4 ∧ j = 1) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 2)

def H7EdgeBool (i j : Fin 7) : Bool :=
  (i == 0 && j == 1) || (i == 0 && j == 2) || (i == 0 && j == 5) || (i == 0 && j == 6) ||
  (i == 1 && j == 2) || (i == 3 && j == 1) || (i == 3 && j == 4) || (i == 3 && j == 5) ||
  (i == 4 && j == 1) || (i == 4 && j == 5) || (i == 5 && j == 6) || (i == 6 && j == 2)

theorem h7_not_3_colorable (c : Fin 7 → Fin 3) (hc : ∀ i j, H7Edge i j → c i ≠ c j) : False := by
  have n01 : (c 0).val ≠ (c 1).val := fun h => hc 0 1 (Or.inl ⟨rfl,rfl⟩) (Fin.ext h)
  have n02 : (c 0).val ≠ (c 2).val := fun h => hc 0 2 (Or.inr (Or.inl ⟨rfl,rfl⟩)) (Fin.ext h)
  have n05 : (c 0).val ≠ (c 5).val := fun h => hc 0 5 (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))) (Fin.ext h)
  have n06 : (c 0).val ≠ (c 6).val := fun h => hc 0 6 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))) (Fin.ext h)
  have n12 : (c 1).val ≠ (c 2).val := fun h => hc 1 2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))) (Fin.ext h)
  have n31 : (c 3).val ≠ (c 1).val := fun h => hc 3 1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))) (Fin.ext h)
  have n34 : (c 3).val ≠ (c 4).val := fun h => hc 3 4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))))) (Fin.ext h)
  have n35 : (c 3).val ≠ (c 5).val := fun h => hc 3 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))))) (Fin.ext h)
  have n41 : (c 4).val ≠ (c 1).val := fun h => hc 4 1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))))))) (Fin.ext h)
  have n45 : (c 4).val ≠ (c 5).val := fun h => hc 4 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))))))) (Fin.ext h)
  have n56 : (c 5).val ≠ (c 6).val := fun h => hc 5 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))))))))) (Fin.ext h)
  have n62 : (c 6).val ≠ (c 2).val := fun h => hc 6 2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))))))))) (Fin.ext h)
  have b0 := (c 0).isLt; have b1 := (c 1).isLt; have b2 := (c 2).isLt; have b3 := (c 3).isLt
  have b4 := (c 4).isLt; have b5 := (c 5).isLt; have b6 := (c 6).isLt
  omega

/-- `[机证]` UNIVERSAL `H_7` LOWER BOUNDS (`r_K >= 3`, `r_+ >= 4`, `r_NFA >= 4`):
    ANY promise `(W, B)` containing an embedding of `H_7` satisfies:
      1. `3 <= r_K(W; B)` over EVERY field `[FieldK K]` (via triangular `K_3` on vertices 0, 1, 2!),
      2. `4 <= r_+(W; B)` over EVERY `[OrderedFieldK K]`,
      3. `4 <= r_NFA(W; B)`. -/
theorem theorem_H7_universal_lower_bounds (K : Type) [OrderedFieldK K]
    (W B : Word → Prop) (u v : Fin 7 → Word)
    (hdiag : ∀ i : Fin 7, W (u i ++ v i))
    (hedge : ∀ i j : Fin 7, H7Edge i j → B (u i ++ v j)) :
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B) := by
  have hrk : ∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B := by
    let u3 : Fin 3 → Word := fun i => u ⟨i.val, by omega⟩
    let v3 : Fin 3 → Word := fun i => v ⟨i.val, by omega⟩
    exact (theorem_triangular_Km_rank_ge_m K 3 W B u3 v3
      (fun i => hdiag ⟨i.val, by omega⟩)
      (fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
        dsimp only at hij
        have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hedge 0 1 (Or.inl ⟨rfl, rfl⟩)
        · exact hedge 0 2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact hedge 1 2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) )).1
  have hnn : ∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B := by
    intro r hr nn hcert
    rcases theorem_nonneg_promise_ge_chromatic K nn W B u v H7Edge hcert hdiag hedge with ⟨c, hc⟩
    exact h7_not_3_colorable (fun i => ⟨(c i).val, by have := (c i).isLt; omega⟩)
      (fun i j hij heq => hc i j hij (Fin.ext (by simpa using congrArg Fin.val heq)))
  exact ⟨hrk, hnn, fun r hr A hA => hnn r hr (nfaToNonNeg K A) (theorem_nfa_compiles_to_nonneg K A W B hA)⟩

def h7U : Fin 7 → Word
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 27, .neg 21, .neg 25, .pos 1, .pos 21, .neg 24, .neg 29, .pos 1, .pos 24, .neg 21, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 28, .pos 25, .pos 21, .neg 39, .neg 45, .pos 1, .pos 39, .neg 21, .neg 25, .neg 28, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 21, .neg 24, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 21, .neg 24, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨3, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 24, .neg 21, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨4, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 33, .neg 21, .neg 25, .neg 28, .pos 1, .pos 25, .pos 21, .neg 27, .neg 37, .pos 1, .pos 27, .neg 21, .neg 25, .pos 1, .pos 21, .neg 24, .neg 29, .neg 49, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 24, .neg 21, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨5, _⟩ => [.pos 117, .pos 110, .neg 111, .neg 124, .neg 1]
  | ⟨6, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 27, .neg 21, .neg 25, .pos 1, .pos 21, .neg 24, .neg 29, .pos 1, .pos 24, .neg 21, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 8, .pos 1, .pos 31, .pos 28, .pos 25, .pos 21, .neg 41, .neg 48, .neg 64, .neg 68, .pos 1, .pos 64, .pos 48, .pos 41, .neg 21, .neg 25, .neg 28, .neg 31, .neg 1, .pos 8, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 21, .neg 24, .neg 1, .neg 1, .neg 1, .neg 1]

def h7V : Fin 7 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4]
  | ⟨1, _⟩ => [.pos 4, .neg 2]
  | ⟨2, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 49, .pos 29, .pos 24, .neg 21, .neg 1, .pos 25, .pos 21, .neg 27, .neg 1, .pos 37, .pos 27, .neg 21, .neg 25, .neg 1, .pos 28, .pos 25, .pos 21, .neg 33, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨3, _⟩ => [.pos 7, .neg 8, .pos 1, .pos 31, .pos 28, .pos 25, .pos 21, .neg 41, .neg 48, .neg 64]
  | ⟨4, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 28, .pos 25, .pos 21, .neg 39, .neg 1, .pos 45, .pos 39, .neg 21, .neg 25, .neg 28, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 21, .neg 24, .neg 1, .pos 29, .pos 24, .neg 21, .neg 1, .pos 25, .pos 21, .neg 27, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨5, _⟩ => [.pos 4, .neg 2]
  | ⟨6, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 111, .pos 29, .pos 24, .neg 21, .neg 1, .pos 25, .pos 21, .neg 27, .neg 1, .pos 37, .pos 27, .neg 21, .neg 25, .neg 1, .pos 28, .pos 25, .pos 21, .neg 33, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 59, .pos 47, .pos 33, .neg 21, .neg 25, .neg 28, .neg 1, .pos 31, .pos 28, .pos 25, .pos 21, .neg 41, .neg 1, .pos 48, .pos 41, .neg 42, .neg 53, .pos 1, .pos 42, .neg 21, .neg 25, .neg 28, .neg 31, .neg 1, .pos 7, .neg 8, .pos 1, .pos 31, .pos 28, .pos 25, .pos 21, .neg 41, .neg 48, .neg 65, .neg 87, .neg 1, .pos 4, .neg 2]

def W_H7_Alone (w : Word) : Prop := ∃ i : Fin 7, w = h7U i ++ h7V i
def B_H7_Alone (w : Word) : Prop := ∃ i j : Fin 7, H7Edge i j ∧ w = h7U i ++ h7V j

-- ============================================================================
-- SECTION 6: PURE-KERNEL CERTIFIED 3D CHEN-2 HIERARCHY (`H7_alone`, `H7_sym`, `H7_cone`)
-- ============================================================================

def c2AloneXNat (k : Nat) : Int :=
  if Nat.ble k 77 then
    if Nat.ble k 13 then
      if Nat.ble k 7 then
        if Nat.beq k 7 then (Int.negSucc 3) else (Int.ofNat 0)
      else
        if Nat.beq k 13 then (Int.ofNat 2) else (Int.ofNat 0)
    else
      if Nat.ble k 73 then
        if Nat.beq k 73 then (Int.ofNat 1) else (Int.ofNat 0)
      else
        if Nat.beq k 77 then (Int.ofNat 2) else (Int.ofNat 0)
  else
    if Nat.ble k 135 then
      if Nat.ble k 97 then
        if Nat.beq k 97 then (Int.ofNat 3) else (Int.ofNat 0)
      else
        if Nat.beq k 135 then (Int.ofNat 4) else (Int.ofNat 0)
    else
      if Nat.beq k 247 then (Int.negSucc 0) else (Int.ofNat 0)

def c2AloneX (l : SignedLetter) : Int := c2AloneXNat (encLetter l)

def c2AloneYNat (k : Nat) : Int :=
  if Nat.ble k 41 then
    if Nat.ble k 15 then
      if Nat.beq k 15 then (Int.ofNat 1) else (Int.ofNat 0)
    else
      if Nat.beq k 41 then (Int.ofNat 1) else (Int.ofNat 0)
  else
    if Nat.beq k 57 then (Int.ofNat 1) else (Int.ofNat 0)

def c2AloneY (l : SignedLetter) : Int := c2AloneYNat (encLetter l)

def c2AloneZNat (k : Nat) : Int :=
  if Nat.ble k 89 then
    if Nat.ble k 47 then
      if Nat.ble k 7 then
        if Nat.beq k 7 then (Int.ofNat 4) else (Int.ofNat 0)
      else
        if Nat.beq k 47 then (Int.ofNat 6) else (Int.ofNat 0)
    else
      if Nat.beq k 89 then (Int.ofNat 4) else (Int.ofNat 0)
  else
    if Nat.ble k 127 then
      if Nat.beq k 127 then (Int.negSucc 3) else (Int.ofNat 0)
    else
      if Nat.beq k 247 then (Int.ofNat 5) else (Int.ofNat 0)

def c2AloneZ (l : SignedLetter) : Int := c2AloneZNat (encLetter l)

def c2SymXNat (k : Nat) : Int :=
  if Nat.ble k 89 then
    if Nat.ble k 61 then
      if Nat.ble k 47 then
        if Nat.ble k 41 then
          if Nat.beq k 41 then (Int.negSucc 0) else (Int.ofNat 0)
        else
          if Nat.beq k 47 then (Int.ofNat 2) else (Int.ofNat 0)
      else
        if Nat.beq k 61 then (Int.ofNat 1) else (Int.ofNat 0)
    else
      if Nat.ble k 65 then
        if Nat.beq k 65 then (Int.ofNat 1) else (Int.ofNat 0)
      else
        if Nat.beq k 89 then (Int.negSucc 3) else (Int.ofNat 0)
  else
    if Nat.ble k 135 then
      if Nat.ble k 97 then
        if Nat.beq k 97 then (Int.ofNat 1) else (Int.ofNat 0)
      else
        if Nat.beq k 135 then (Int.negSucc 2) else (Int.ofNat 0)
    else
      if Nat.ble k 221 then
        if Nat.beq k 221 then (Int.negSucc 4) else (Int.ofNat 0)
      else
        if Nat.beq k 247 then (Int.ofNat 4) else (Int.ofNat 0)

def c2SymX (l : SignedLetter) : Int := c2SymXNat (encLetter l)

def c2SymYNat (k : Nat) : Int :=
  if Nat.ble k 16 then
    if Nat.beq k 16 then (Int.ofNat 1) else (Int.ofNat 0)
  else
    if Nat.beq k 221 then (Int.ofNat 1) else (Int.ofNat 0)

def c2SymY (l : SignedLetter) : Int := c2SymYNat (encLetter l)

def c2SymZNat (k : Nat) : Int :=
  if Nat.ble k 89 then
    if Nat.ble k 47 then
      if Nat.ble k 41 then
        if Nat.ble k 4 then
          if Nat.beq k 4 then (Int.ofNat 1) else (Int.ofNat 0)
        else
          if Nat.beq k 41 then (Int.negSucc 0) else (Int.ofNat 0)
      else
        if Nat.beq k 47 then (Int.ofNat 1) else (Int.ofNat 0)
    else
      if Nat.ble k 65 then
        if Nat.beq k 65 then (Int.ofNat 1) else (Int.ofNat 0)
      else
        if Nat.beq k 89 then (Int.ofNat 1) else (Int.ofNat 0)
  else
    if Nat.ble k 135 then
      if Nat.ble k 117 then
        if Nat.ble k 95 then
          if Nat.beq k 95 then (Int.ofNat 2) else (Int.ofNat 0)
        else
          if Nat.beq k 117 then (Int.ofNat 1) else (Int.ofNat 0)
      else
        if Nat.beq k 135 then (Int.ofNat 2) else (Int.ofNat 0)
    else
      if Nat.ble k 233 then
        if Nat.beq k 233 then (Int.negSucc 0) else (Int.ofNat 0)
      else
        if Nat.beq k 247 then (Int.ofNat 2) else (Int.ofNat 0)

def c2SymZ (l : SignedLetter) : Int := c2SymZNat (encLetter l)

def c2ConeXNat (k : Nat) : Int :=
  if Nat.ble k 70 then
    if Nat.ble k 41 then
      if Nat.ble k 15 then
        if Nat.ble k 6 then
          if Nat.ble k 3 then
            if Nat.ble k 2 then
              if Nat.beq k 2 then (Int.negSucc 6929) else (Int.ofNat 0)
            else
              if Nat.beq k 3 then (Int.ofNat 6930) else (Int.ofNat 0)
          else
            if Nat.beq k 6 then (Int.ofNat 1) else (Int.ofNat 0)
        else
          if Nat.ble k 7 then
            if Nat.beq k 7 then (Int.ofNat 6930) else (Int.ofNat 0)
          else
            if Nat.beq k 15 then (Int.ofNat 6930) else (Int.ofNat 0)
      else
        if Nat.ble k 29 then
          if Nat.ble k 21 then
            if Nat.beq k 21 then (Int.ofNat 1) else (Int.ofNat 0)
          else
            if Nat.beq k 29 then (Int.ofNat 1) else (Int.ofNat 0)
        else
          if Nat.ble k 37 then
            if Nat.beq k 37 then (Int.ofNat 1) else (Int.ofNat 0)
          else
            if Nat.beq k 41 then (Int.negSucc 34649) else (Int.ofNat 0)
    else
      if Nat.ble k 57 then
        if Nat.ble k 53 then
          if Nat.ble k 47 then
            if Nat.ble k 45 then
              if Nat.beq k 45 then (Int.ofNat 1) else (Int.ofNat 0)
            else
              if Nat.beq k 47 then (Int.ofNat 10755) else (Int.ofNat 0)
          else
            if Nat.beq k 53 then (Int.ofNat 55230) else (Int.ofNat 0)
        else
          if Nat.ble k 55 then
            if Nat.beq k 55 then (Int.ofNat 27720) else (Int.ofNat 0)
          else
            if Nat.beq k 57 then (Int.ofNat 91935) else (Int.ofNat 0)
      else
        if Nat.ble k 64 then
          if Nat.ble k 61 then
            if Nat.beq k 61 then (Int.ofNat 23835) else (Int.ofNat 0)
          else
            if Nat.beq k 64 then (Int.negSucc 20789) else (Int.ofNat 0)
        else
          if Nat.ble k 65 then
            if Nat.beq k 65 then (Int.ofNat 14070) else (Int.ofNat 0)
          else
            if Nat.beq k 70 then (Int.negSucc 6929) else (Int.ofNat 0)
  else
    if Nat.ble k 127 then
      if Nat.ble k 95 then
        if Nat.ble k 81 then
          if Nat.ble k 77 then
            if Nat.ble k 71 then
              if Nat.beq k 71 then (Int.ofNat 1) else (Int.ofNat 0)
            else
              if Nat.beq k 77 then (Int.ofNat 73675) else (Int.ofNat 0)
          else
            if Nat.beq k 81 then (Int.negSucc 59849) else (Int.ofNat 0)
        else
          if Nat.ble k 89 then
            if Nat.beq k 89 then (Int.negSucc 55555) else (Int.ofNat 0)
          else
            if Nat.beq k 95 then (Int.ofNat 54472) else (Int.ofNat 0)
      else
        if Nat.ble k 105 then
          if Nat.ble k 97 then
            if Nat.beq k 97 then (Int.negSucc 76314) else (Int.ofNat 0)
          else
            if Nat.beq k 105 then (Int.ofNat 93660) else (Int.ofNat 0)
        else
          if Nat.ble k 117 then
            if Nat.beq k 117 then (Int.negSucc 7852) else (Int.ofNat 0)
          else
            if Nat.beq k 127 then (Int.ofNat 87178) else (Int.ofNat 0)
    else
      if Nat.ble k 161 then
        if Nat.ble k 135 then
          if Nat.ble k 130 then
            if Nat.ble k 128 then
              if Nat.beq k 128 then (Int.ofNat 60) else (Int.ofNat 0)
            else
              if Nat.beq k 130 then (Int.ofNat 1) else (Int.ofNat 0)
          else
            if Nat.beq k 135 then (Int.negSucc 68766) else (Int.ofNat 0)
        else
          if Nat.ble k 136 then
            if Nat.beq k 136 then (Int.negSucc 3989) else (Int.ofNat 0)
          else
            if Nat.beq k 161 then (Int.ofNat 1) else (Int.ofNat 0)
      else
        if Nat.ble k 202 then
          if Nat.ble k 201 then
            if Nat.beq k 201 then (Int.negSucc 100065) else (Int.ofNat 0)
          else
            if Nat.beq k 202 then (Int.negSucc 1259) else (Int.ofNat 0)
        else
          if Nat.ble k 221 then
            if Nat.beq k 221 then (Int.negSucc 100070) else (Int.ofNat 0)
          else
            if Nat.beq k 247 then (Int.ofNat 101218) else (Int.ofNat 0)

def c2ConeX (l : SignedLetter) : Int := c2ConeXNat (encLetter l)

def c2ConeYNat (k : Nat) : Int :=
  if Nat.ble k 61 then
    if Nat.ble k 19 then
      if Nat.ble k 2 then
        if Nat.beq k 2 then (Int.ofNat 1) else (Int.ofNat 0)
      else
        if Nat.beq k 19 then (Int.ofNat 1) else (Int.ofNat 0)
    else
      if Nat.ble k 49 then
        if Nat.beq k 49 then (Int.ofNat 1) else (Int.ofNat 0)
      else
        if Nat.beq k 61 then (Int.ofNat 1) else (Int.ofNat 0)
  else
    if Nat.ble k 82 then
      if Nat.ble k 66 then
        if Nat.beq k 66 then (Int.ofNat 1) else (Int.ofNat 0)
      else
        if Nat.beq k 82 then (Int.ofNat 1) else (Int.ofNat 0)
    else
      if Nat.ble k 94 then
        if Nat.beq k 94 then (Int.ofNat 1) else (Int.ofNat 0)
      else
        if Nat.beq k 95 then (Int.ofNat 1) else (Int.ofNat 0)

def c2ConeY (l : SignedLetter) : Int := c2ConeYNat (encLetter l)

def c2ConeZNat (k : Nat) : Int :=
  if Nat.ble k 89 then
    if Nat.ble k 37 then
      if Nat.ble k 15 then
        if Nat.ble k 7 then
          if Nat.ble k 2 then
            if Nat.ble k 1 then
              if Nat.beq k 1 then (Int.negSucc 13859) else (Int.ofNat 0)
            else
              if Nat.beq k 2 then (Int.ofNat 6930) else (Int.ofNat 0)
          else
            if Nat.beq k 7 then (Int.negSucc 13859) else (Int.ofNat 0)
        else
          if Nat.ble k 11 then
            if Nat.beq k 11 then (Int.ofNat 1) else (Int.ofNat 0)
          else
            if Nat.beq k 15 then (Int.negSucc 13859) else (Int.ofNat 0)
      else
        if Nat.ble k 27 then
          if Nat.ble k 25 then
            if Nat.ble k 21 then
              if Nat.beq k 21 then (Int.ofNat 1) else (Int.ofNat 0)
            else
              if Nat.beq k 25 then (Int.ofNat 1) else (Int.ofNat 0)
          else
            if Nat.beq k 27 then (Int.ofNat 1) else (Int.ofNat 0)
        else
          if Nat.ble k 33 then
            if Nat.beq k 33 then (Int.ofNat 1) else (Int.ofNat 0)
          else
            if Nat.beq k 37 then (Int.ofNat 1) else (Int.ofNat 0)
    else
      if Nat.ble k 51 then
        if Nat.ble k 45 then
          if Nat.ble k 43 then
            if Nat.ble k 41 then
              if Nat.beq k 41 then (Int.ofNat 55440) else (Int.ofNat 0)
            else
              if Nat.beq k 43 then (Int.ofNat 1) else (Int.ofNat 0)
          else
            if Nat.beq k 45 then (Int.ofNat 1) else (Int.ofNat 0)
        else
          if Nat.ble k 47 then
            if Nat.beq k 47 then (Int.ofNat 1260) else (Int.ofNat 0)
          else
            if Nat.beq k 51 then (Int.ofNat 1) else (Int.ofNat 0)
      else
        if Nat.ble k 59 then
          if Nat.ble k 53 then
            if Nat.beq k 53 then (Int.ofNat 210) else (Int.ofNat 0)
          else
            if Nat.beq k 59 then (Int.ofNat 1) else (Int.ofNat 0)
        else
          if Nat.ble k 71 then
            if Nat.beq k 71 then (Int.ofNat 1) else (Int.ofNat 0)
          else
            if Nat.beq k 89 then (Int.ofNat 9) else (Int.ofNat 0)
  else
    if Nat.ble k 127 then
      if Nat.ble k 111 then
        if Nat.ble k 103 then
          if Nat.ble k 97 then
            if Nat.ble k 91 then
              if Nat.beq k 91 then (Int.ofNat 1) else (Int.ofNat 0)
            else
              if Nat.beq k 97 then (Int.ofNat 5) else (Int.ofNat 0)
          else
            if Nat.beq k 103 then (Int.ofNat 1) else (Int.ofNat 0)
        else
          if Nat.ble k 107 then
            if Nat.beq k 107 then (Int.ofNat 1) else (Int.ofNat 0)
          else
            if Nat.beq k 111 then (Int.ofNat 1) else (Int.ofNat 0)
      else
        if Nat.ble k 121 then
          if Nat.ble k 119 then
            if Nat.beq k 119 then (Int.ofNat 1) else (Int.ofNat 0)
          else
            if Nat.beq k 121 then (Int.ofNat 1) else (Int.ofNat 0)
        else
          if Nat.ble k 125 then
            if Nat.beq k 125 then (Int.ofNat 1) else (Int.ofNat 0)
          else
            if Nat.beq k 127 then (Int.ofNat 70) else (Int.ofNat 0)
    else
      if Nat.ble k 181 then
        if Nat.ble k 153 then
          if Nat.ble k 137 then
            if Nat.ble k 135 then
              if Nat.beq k 135 then (Int.ofNat 10) else (Int.ofNat 0)
            else
              if Nat.beq k 137 then (Int.ofNat 1) else (Int.ofNat 0)
          else
            if Nat.beq k 153 then (Int.ofNat 1) else (Int.ofNat 0)
        else
          if Nat.ble k 161 then
            if Nat.beq k 161 then (Int.ofNat 1) else (Int.ofNat 0)
          else
            if Nat.beq k 181 then (Int.ofNat 1) else (Int.ofNat 0)
      else
        if Nat.ble k 217 then
          if Nat.ble k 201 then
            if Nat.beq k 201 then (Int.ofNat 14) else (Int.ofNat 0)
          else
            if Nat.beq k 217 then (Int.ofNat 1) else (Int.ofNat 0)
        else
          if Nat.ble k 221 then
            if Nat.beq k 221 then (Int.ofNat 84) else (Int.ofNat 0)
          else
            if Nat.beq k 247 then (Int.ofNat 12) else (Int.ofNat 0)

def c2ConeZ (l : SignedLetter) : Int := c2ConeZNat (encLetter l)

-- ============================================================================
-- SECTION 6 (PILLAR 1): EXACT `r_K = 3 < 4 = r_+ = r_NFA` ON ALL 4 TIERS OF `utNestLK4D5E1(1464)`
-- ============================================================================

-- 6A. `H7_alone` (`7` pos / `12` conflict edges): 3D Chen-2 + 8-custom-letter 4-state NFA!
def h7AloneNfa4OpNat (k : Nat) : Nfa4Op :=
  if Nat.ble k 90 then
    if Nat.ble k 47 then
      if Nat.ble k 8 then
        if Nat.beq k 8 then (.mat m4_0 m4_2 m4_4 m4_8) else .id
      else
        if Nat.beq k 47 then (.mat m4_5 m4_2 m4_4 m4_8) else .id
    else
      if Nat.ble k 89 then
        if Nat.beq k 89 then (.mat m4_2 m4_2 m4_0 m4_8) else .id
      else
        if Nat.beq k 90 then (.mat m4_1 m4_2 m4_12 m4_8) else .id
  else
    if Nat.ble k 128 then
      if Nat.ble k 98 then
        if Nat.beq k 98 then (.mat m4_1 m4_0 m4_6 m4_0) else .id
      else
        if Nat.beq k 128 then (.mat m4_8 m4_2 m4_0 m4_8) else .id
    else
      if Nat.ble k 173 then
        if Nat.beq k 173 then (.mat m4_1 m4_0 m4_4 m4_8) else .id
      else
        if Nat.beq k 234 then (.mat m4_3 m4_2 m4_4 m4_8) else .id

def h7AloneNFA4 : PromiseSafeNFA 4 := nfa4OfOp (fun l => h7AloneNfa4OpNat (encLetter l))

private def checkH7Alone53 : Bool :=
  checkAllFin 7 (fun i =>
    validWordBool (h7U i ++ h7V i) && isInPdBool (h7U i ++ h7V i) &&
    intNeZero (chen2EvalInt c2AloneX c2AloneY c2AloneZ (h7U i ++ h7V i)) &&
    evalNfa4Bool (fun l => h7AloneNfa4OpNat (encLetter l)) (h7U i ++ h7V i) &&
    checkAllFin 7 (fun j =>
      if H7EdgeBool i j then
        validWordBool (h7U i ++ h7V j) && isNotInPdBool (h7U i ++ h7V j) &&
        intEqZero (chen2EvalInt c2AloneX c2AloneY c2AloneZ (h7U i ++ h7V j)) &&
        !(evalNfa4Bool (fun l => h7AloneNfa4OpNat (encLetter l)) (h7U i ++ h7V j))
      else true))

section
set_option maxRecDepth 8192
private theorem checkH7Alone53_ok : checkH7Alone53 = true := by rfl
end

/-- `[机证]` EXACT `r_K = 3 < 4 = r_+ = r_NFA` ON `H7_alone` (3D Chen-2 `supp=15` + 8-custom-letter 4-state NFA). -/
theorem theorem_H7_alone_exact_3_vs_4 (K : Type) [OrderedFieldK K] :
    utNestLK4D5E1.isClosed 0 = true ∧
    (∀ w, W_H7_Alone w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_H7_Alone w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_H7_Alone B_H7_Alone) ∧
    SignedPromiseCertifies (chen2Rep3Gen K c2AloneX c2AloneY c2AloneZ) W_H7_Alone B_H7_Alone ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_H7_Alone B_H7_Alone) ∧
    NonNegPromiseCertifies (nfaToNonNeg K h7AloneNFA4) W_H7_Alone B_H7_Alone ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_H7_Alone B_H7_Alone) ∧
    NFAPromiseCertifies h7AloneNFA4 W_H7_Alone B_H7_Alone := by
  have hrow := checkAllFin_true checkH7Alone53_ok
  have hEb : ∀ i j : Fin 7, H7Edge i j → H7EdgeBool i j = true := by
    intro i j h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  have hlb := theorem_H7_universal_lower_bounds K W_H7_Alone B_H7_Alone h7U h7V
    (fun i => ⟨i, rfl⟩) (fun i j he => ⟨i, j, he, rfl⟩)
  have hnfa : NFAPromiseCertifies h7AloneNFA4 W_H7_Alone B_H7_Alone := by
    constructor
    · rintro w ⟨i, rfl⟩
      have hi := hrow i; simp only [Bool.and_eq_true] at hi
      exact (evalNfa4Bool_iff _ _).mp hi.1.2
    · rintro w ⟨i, j, he, rfl⟩
      have hi := hrow i; simp only [Bool.and_eq_true] at hi
      have hj := checkAllFin_true hi.2 j
      rw [hEb i j he] at hj; simp only [ite_true, Bool.and_eq_true, Bool.not_eq_true'] at hj
      intro hacc
      have ht := (evalNfa4Bool_iff _ _).mpr hacc
      rw [hj.2] at ht; cases ht
  refine ⟨utNestLK4D5E1_isClosed, ?_, ?_, hlb.1, ?_, hlb.2.1,
    theorem_nfa_compiles_to_nonneg K h7AloneNFA4 W_H7_Alone B_H7_Alone hnfa, hlb.2.2, hnfa⟩
  · rintro w ⟨i, rfl⟩
    have hi := hrow i; simp only [Bool.and_eq_true] at hi
    exact ⟨validWord_of_bool hi.1.1.1.1, inPd_of_isInPdBool hi.1.1.1.2⟩
  · rintro w ⟨i, j, he, rfl⟩
    have hi := hrow i; simp only [Bool.and_eq_true] at hi
    have hj := checkAllFin_true hi.2 j
    rw [hEb i j he] at hj; simp only [ite_true, Bool.and_eq_true] at hj
    exact ⟨validWord_of_bool hj.1.1.1, not_inPd_of_isNotInPdBool hj.1.1.2⟩
  · constructor
    · rintro w ⟨i, rfl⟩
      rw [chen2Rep3Gen_eval]
      have hi := hrow i; simp only [Bool.and_eq_true] at hi
      exact OrderedFieldK.intCast_ne_zero_of_ne_zero (intNeZero_true hi.1.1.2)
    · rintro w ⟨i, j, he, rfl⟩
      rw [chen2Rep3Gen_eval]
      have hi := hrow i; simp only [Bool.and_eq_true] at hi
      have hj := checkAllFin_true hi.2 j
      rw [hEb i j he] at hj; simp only [ite_true, Bool.and_eq_true] at hj
      rw [intEqZero_true hj.1.2]; rfl

-- 6B. `H7_sym` (`12` pos / `12` neg = `24` words): 3D Chen-2 + 15-custom-letter 4-state NFA!
def h7SymNfa4OpNat (k : Nat) : Nfa4Op :=
  if Nat.ble k 77 then
    if Nat.ble k 47 then
      if Nat.ble k 3 then
        if Nat.beq k 3 then (.mat m4_1 m4_2 m4_14 m4_8) else .id
      else
        if Nat.ble k 8 then
          if Nat.beq k 8 then (.mat m4_0 m4_0 m4_4 m4_8) else .id
        else
          if Nat.beq k 47 then (.mat m4_5 m4_2 m4_4 m4_8) else .id
    else
      if Nat.ble k 58 then
        if Nat.ble k 57 then
          if Nat.beq k 57 then (.mat m4_9 m4_12 m4_6 m4_8) else .id
        else
          if Nat.beq k 58 then (.mat m4_1 m4_4 m4_10 m4_8) else .id
      else
        if Nat.ble k 66 then
          if Nat.beq k 66 then (.mat m4_8 m4_5 m4_3 m4_8) else .id
        else
          if Nat.beq k 77 then (.mat m4_0 m4_11 m4_0 m4_5) else .id
  else
    if Nat.ble k 98 then
      if Nat.ble k 89 then
        if Nat.ble k 82 then
          if Nat.beq k 82 then (.mat m4_1 m4_2 m4_4 m4_0) else .id
        else
          if Nat.beq k 89 then (.mat m4_2 m4_2 m4_0 m4_8) else .id
      else
        if Nat.ble k 97 then
          if Nat.beq k 97 then (.mat m4_4 m4_12 m4_8 m4_3) else .id
        else
          if Nat.beq k 98 then (.mat m4_1 m4_0 m4_6 m4_0) else .id
    else
      if Nat.ble k 234 then
        if Nat.ble k 128 then
          if Nat.beq k 128 then (.mat m4_8 m4_2 m4_0 m4_8) else .id
        else
          if Nat.beq k 234 then (.mat m4_3 m4_2 m4_4 m4_8) else .id
      else
        if Nat.ble k 247 then
          if Nat.beq k 247 then (.mat m4_1 m4_9 m4_4 m4_8) else .id
        else
          if Nat.beq k 248 then (.mat m4_0 m4_2 m4_4 m4_8) else .id

def h7SymNFA4 : PromiseSafeNFA 4 := nfa4OfOp (fun l => h7SymNfa4OpNat (encLetter l))

def h7SymWordsNat : List (List Nat) := [
  [4, 7],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 89, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 1, 90, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
  [234, 220, 221, 247, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 135, 2, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 222, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 173, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 221, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 221, 1, 3, 9, 2, 4, 15, 2, 248, 222, 219, 233],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 136, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
]

def W_H7_Sym (w : Word) : Prop := ∃ ns ∈ h7SymWordsNat, w = decWord ns
def B_H7_Sym (w : Word) : Prop := ∃ ns ∈ h7SymWordsNat, w = invWord (decWord ns)

theorem H7_Sym_inv_iff (w : Word) : B_H7_Sym w ↔ W_H7_Sym (invWord w) := by
  constructor
  · rintro ⟨ns, hmem, rfl⟩; exact ⟨ns, hmem, invWord_invWord _⟩
  · rintro ⟨ns, hmem, h⟩; exact ⟨ns, hmem, by rw [← invWord_invWord w, h]⟩

section
set_option maxRecDepth 8192
private theorem h7_W_in_H7_Sym : ∀ i : Fin 7, W_H7_Sym (h7U i ++ h7V i)
  | ⟨0, _⟩ => ⟨h7SymWordsNat[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨h7SymWordsNat[1]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨h7SymWordsNat[2]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨3, _⟩ => ⟨h7SymWordsNat[3]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨4, _⟩ => ⟨h7SymWordsNat[4]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨5, _⟩ => ⟨h7SymWordsNat[5]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨6, _⟩ => ⟨h7SymWordsNat[6]'(by decide), List.getElem_mem (by decide), by rfl⟩

private theorem h7_B_in_H7_Sym : ∀ i j : Fin 7, H7Edge i j → B_H7_Sym (h7U i ++ h7V j) := by
  intro i j h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨h7SymWordsNat[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨h7SymWordsNat[7]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨h7SymWordsNat[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨h7SymWordsNat[8]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨h7SymWordsNat[4]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨h7SymWordsNat[9]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨h7SymWordsNat[1]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨h7SymWordsNat[9]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨h7SymWordsNat[2]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨h7SymWordsNat[2]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨h7SymWordsNat[10]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨h7SymWordsNat[11]'(by decide), List.getElem_mem (by decide), by rfl⟩
end

private def checkH7SymWordNat53 (ns : List Nat) : Bool :=
  checkPdNatWord ns &&
  intNeZero (chen2EvalNat c2SymXNat c2SymYNat c2SymZNat ns) &&
  intEqZero (chen2EvalNat c2SymXNat c2SymYNat c2SymZNat (invWordNat ns)) &&
  evalNfa4Nat h7SymNfa4OpNat ns &&
  !(evalNfa4Nat h7SymNfa4OpNat (invWordNat ns))

section
set_option maxRecDepth 8192
private theorem checkH7Sym53_ok : h7SymWordsNat.all checkH7SymWordNat53 = true := by rfl
end

/-- `[机证]` EXACT `r_K = 3 < 4 = r_+ = r_NFA` ON `H7_sym` (`24` words, involution-symmetric, Chen-2 + 15-custom-letter 4-state NFA). -/
theorem theorem_H7_sym_exact_3_vs_4 (K : Type) [OrderedFieldK K] :
    (∀ w, B_H7_Sym w ↔ W_H7_Sym (invWord w)) ∧
    (∀ w, W_H7_Sym w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_H7_Sym w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_H7_Sym B_H7_Sym) ∧
    SignedPromiseCertifies (chen2Rep3Gen K c2SymX c2SymY c2SymZ) W_H7_Sym B_H7_Sym ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_H7_Sym B_H7_Sym) ∧
    NonNegPromiseCertifies (nfaToNonNeg K h7SymNFA4) W_H7_Sym B_H7_Sym ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_H7_Sym B_H7_Sym) ∧
    NFAPromiseCertifies h7SymNFA4 W_H7_Sym B_H7_Sym := by
  have hlb := theorem_H7_universal_lower_bounds K W_H7_Sym B_H7_Sym h7U h7V h7_W_in_H7_Sym h7_B_in_H7_Sym
  have hnfa : NFAPromiseCertifies h7SymNFA4 W_H7_Sym B_H7_Sym := by
    constructor
    · rintro w ⟨ns, hmem, rfl⟩
      have hc := List.all_eq_true.mp checkH7Sym53_ok ns hmem
      simp only [checkH7SymWordNat53, Bool.and_eq_true] at hc
      have hpd := pd_of_checkPdNatWord hc.1.1.1.1
      exact (evalNfa4Nat_iff h7SymNfa4OpNat ns hpd.1).mp hc.1.2
    · rintro w ⟨ns, hmem, rfl⟩
      have hc := List.all_eq_true.mp checkH7Sym53_ok ns hmem
      simp only [checkH7SymWordNat53, Bool.and_eq_true, Bool.not_eq_true'] at hc
      have hpd := pd_of_checkPdNatWord hc.1.1.1.1
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff h7SymNfa4OpNat (invWordNat ns) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2] at ht; cases ht
  refine ⟨H7_Sym_inv_iff, ?_, ?_, hlb.1, ?_, hlb.2.1,
    theorem_nfa_compiles_to_nonneg K h7SymNFA4 W_H7_Sym B_H7_Sym hnfa, hlb.2.2, hnfa⟩
  · rintro w ⟨ns, hmem, rfl⟩
    have hc := List.all_eq_true.mp checkH7Sym53_ok ns hmem
    simp only [checkH7SymWordNat53, Bool.and_eq_true] at hc
    have hpd := pd_of_checkPdNatWord hc.1.1.1.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨ns, hmem, rfl⟩
    have hc := List.all_eq_true.mp checkH7Sym53_ok ns hmem
    simp only [checkH7SymWordNat53, Bool.and_eq_true] at hc
    have hpd := pd_of_checkPdNatWord hc.1.1.1.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩
  · constructor
    · rintro w ⟨ns, hmem, rfl⟩
      have hc := List.all_eq_true.mp checkH7Sym53_ok ns hmem
      simp only [checkH7SymWordNat53, Bool.and_eq_true] at hc
      have hpd := pd_of_checkPdNatWord hc.1.1.1.1
      unfold c2SymX c2SymY c2SymZ
      rw [chen2Rep3Gen_eval_decWord K c2SymXNat c2SymYNat c2SymZNat ns hpd.1]
      exact OrderedFieldK.intCast_ne_zero_of_ne_zero (intNeZero_true hc.1.1.1.2)
    · rintro w ⟨ns, hmem, rfl⟩
      have hc := List.all_eq_true.mp checkH7Sym53_ok ns hmem
      simp only [checkH7SymWordNat53, Bool.and_eq_true] at hc
      have hpd := pd_of_checkPdNatWord hc.1.1.1.1
      unfold c2SymX c2SymY c2SymZ
      rw [← decWord_invWordNat hpd.1,
          chen2Rep3Gen_eval_decWord K c2SymXNat c2SymYNat c2SymZNat (invWordNat ns) (invWordNat_ge_one hpd.1),
          intEqZero_true hc.1.1.2]
      rfl

-- 6C. `H7_cone` (`173` causal steps, `74` pos / `74` neg = `148` words): Chen-2 + 4-state NFA!
def h7ConeNfa4OpNat (k : Nat) : Nfa4Op :=
  if Nat.ble k 70 then
    if Nat.ble k 36 then
      if Nat.ble k 22 then
        if Nat.ble k 8 then
          if Nat.ble k 5 then
            if Nat.beq k 5 then .zero else .id
          else
            if Nat.ble k 6 then
              if Nat.beq k 6 then .full else .id
            else
              if Nat.beq k 8 then (.mat m4_0 m4_0 m4_12 m4_14) else .id
        else
          if Nat.ble k 18 then
            if Nat.ble k 12 then
              if Nat.beq k 12 then .zero else .id
            else
              if Nat.beq k 18 then .zero else .id
          else
            if Nat.ble k 20 then
              if Nat.beq k 20 then .zero else .id
            else
              if Nat.beq k 22 then .zero else .id
      else
        if Nat.ble k 28 then
          if Nat.ble k 24 then
            if Nat.beq k 24 then .zero else .id
          else
            if Nat.ble k 26 then
              if Nat.beq k 26 then .zero else .id
            else
              if Nat.beq k 28 then .zero else .id
        else
          if Nat.ble k 32 then
            if Nat.ble k 30 then
              if Nat.beq k 30 then .zero else .id
            else
              if Nat.beq k 32 then .zero else .id
          else
            if Nat.ble k 34 then
              if Nat.beq k 34 then .zero else .id
            else
              if Nat.beq k 36 then .zero else .id
    else
      if Nat.ble k 52 then
        if Nat.ble k 44 then
          if Nat.ble k 38 then
            if Nat.beq k 38 then .zero else .id
          else
            if Nat.ble k 40 then
              if Nat.beq k 40 then .zero else .id
            else
              if Nat.beq k 44 then .zero else .id
        else
          if Nat.ble k 47 then
            if Nat.ble k 46 then
              if Nat.beq k 46 then .zero else .id
            else
              if Nat.beq k 47 then (.mat m4_4 m4_10 m4_8 m4_8) else .id
          else
            if Nat.ble k 48 then
              if Nat.beq k 48 then (.mat m4_1 m4_2 m4_2 m4_8) else .id
            else
              if Nat.beq k 52 then .zero else .id
      else
        if Nat.ble k 60 then
          if Nat.ble k 58 then
            if Nat.ble k 57 then
              if Nat.beq k 57 then (.mat m4_9 m4_1 m4_3 m4_8) else .id
            else
              if Nat.beq k 58 then (.mat m4_1 m4_4 m4_10 m4_8) else .id
          else
            if Nat.ble k 59 then
              if Nat.beq k 59 then .full else .id
            else
              if Nat.beq k 60 then .zero else .id
        else
          if Nat.ble k 66 then
            if Nat.ble k 64 then
              if Nat.beq k 64 then .zero else .id
            else
              if Nat.beq k 66 then (.mat m4_10 m4_5 m4_3 m4_8) else .id
          else
            if Nat.ble k 69 then
              if Nat.beq k 69 then .full else .id
            else
              if Nat.beq k 70 then .zero else .id
  else
    if Nat.ble k 120 then
      if Nat.ble k 92 then
        if Nat.ble k 77 then
          if Nat.ble k 72 then
            if Nat.beq k 72 then .zero else .id
          else
            if Nat.ble k 73 then
              if Nat.beq k 73 then (.mat m4_10 m4_4 m4_9 m4_8) else .id
            else
              if Nat.beq k 77 then (.mat m4_0 m4_11 m4_0 m4_5) else .id
        else
          if Nat.ble k 80 then
            if Nat.ble k 78 then
              if Nat.beq k 78 then (.mat m4_6 m4_2 m4_9 m4_10) else .id
            else
              if Nat.beq k 80 then .zero else .id
          else
            if Nat.ble k 82 then
              if Nat.beq k 82 then (.mat m4_1 m4_2 m4_4 m4_0) else .id
            else
              if Nat.beq k 92 then .zero else .id
      else
        if Nat.ble k 107 then
          if Nat.ble k 98 then
            if Nat.ble k 97 then
              if Nat.beq k 97 then (.mat m4_4 m4_12 m4_8 m4_3) else .id
            else
              if Nat.beq k 98 then (.mat m4_1 m4_0 m4_6 m4_0) else .id
          else
            if Nat.ble k 104 then
              if Nat.beq k 104 then .zero else .id
            else
              if Nat.beq k 107 then .full else .id
        else
          if Nat.ble k 111 then
            if Nat.ble k 108 then
              if Nat.beq k 108 then .zero else .id
            else
              if Nat.beq k 111 then .full else .id
          else
            if Nat.ble k 112 then
              if Nat.beq k 112 then .zero else .id
            else
              if Nat.beq k 120 then .zero else .id
    else
      if Nat.ble k 153 then
        if Nat.ble k 126 then
          if Nat.ble k 121 then
            if Nat.beq k 121 then .full else .id
          else
            if Nat.ble k 122 then
              if Nat.beq k 122 then .zero else .id
            else
              if Nat.beq k 126 then .zero else .id
        else
          if Nat.ble k 137 then
            if Nat.ble k 128 then
              if Nat.beq k 128 then (.mat m4_8 m4_2 m4_0 m4_8) else .id
            else
              if Nat.beq k 137 then .full else .id
          else
            if Nat.ble k 138 then
              if Nat.beq k 138 then .zero else .id
            else
              if Nat.beq k 153 then .full else .id
      else
        if Nat.ble k 182 then
          if Nat.ble k 162 then
            if Nat.ble k 154 then
              if Nat.beq k 154 then .zero else .id
            else
              if Nat.beq k 162 then .zero else .id
          else
            if Nat.ble k 173 then
              if Nat.beq k 173 then (.mat m4_1 m4_0 m4_4 m4_8) else .id
            else
              if Nat.beq k 182 then .zero else .id
        else
          if Nat.ble k 234 then
            if Nat.ble k 218 then
              if Nat.beq k 218 then .zero else .id
            else
              if Nat.beq k 234 then (.mat m4_3 m4_2 m4_4 m4_8) else .id
          else
            if Nat.ble k 247 then
              if Nat.beq k 247 then (.mat m4_1 m4_9 m4_4 m4_8) else .id
            else
              if Nat.beq k 248 then (.mat m4_0 m4_2 m4_4 m4_8) else .id

def h7ConeNFA4 : PromiseSafeNFA 4 := nfa4OfOp (fun l => h7ConeNfa4OpNat (encLetter l))

def h7ConeChunk_0 : List (List Nat) := [
  [4, 7],
  [6, 11, 1, 1, 1, 1, 8, 3],
  [6, 11, 17, 21],
  [6, 19, 1, 1, 1, 1, 8, 3],
  [6, 11, 17, 21, 1, 3, 9, 2, 4, 15],
  [6, 11, 17, 21, 27],
  [6, 19, 23, 29],
  [6, 25, 1, 1, 1, 1, 8, 3],
  [6, 19, 23, 29, 1, 3, 9, 2, 4, 15],
  [6, 19, 23, 29, 35],
  [6, 25, 31, 37],
  [6, 33, 1, 1, 1, 1, 8, 3],
  [6, 11, 17, 21, 27, 1, 8, 3],
  [6, 25, 31, 37, 1, 3, 9, 2, 4, 15],
  [6, 25, 31, 37, 43],
  [6, 33, 39, 45],
  [6, 19, 23, 29, 35, 1, 8, 3],
  [6, 33, 39, 45, 1, 3, 9, 2, 4, 15],
  [6, 33, 39, 45, 51],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [6, 11, 17, 21, 27, 1, 16, 13],
  [6, 25, 31, 37, 43, 1, 8, 3],
  [6, 19, 23, 29, 35, 1, 16, 13],
  [6, 33, 39, 45, 51, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
]

def h7ConeChunk_1 : List (List Nat) := [
  [56, 50, 42, 59, 1, 1, 1, 1, 8, 3],
  [6, 25, 31, 37, 43, 1, 16, 13],
  [56, 50, 42, 59, 63, 71],
  [6, 33, 39, 45, 51, 1, 16, 13],
  [56, 50, 42, 59, 63, 71, 1, 3, 9, 2, 4, 15],
  [62, 56, 50, 42, 69, 79, 91],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 89, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [62, 56, 50, 42, 69, 79, 91, 103],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 111],
  [4, 7, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 119],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [62, 56, 50, 42, 69, 79, 91, 103, 1, 8, 3],
  [4, 7, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 125],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 111, 1, 8, 3],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 119, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 135],
  [118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 137],
]

def h7ConeChunk_2 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 1, 90, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 125, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 153],
  [4, 7, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 161],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 135, 2, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 137, 1, 8, 3],
  [4, 7, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 161, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 161, 181],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 136, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 153, 1, 8, 3],
  [174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 201],
  [174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 201, 1, 3, 9, 2, 4, 15],
  [174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 201, 217],
  [4, 7, 2, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 221],
  [4, 7, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 161, 181, 1, 8, 3],
  [174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 201, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127],
  [4, 7, 2, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 221, 1, 3, 9, 2, 4, 15],
  [174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 201, 217, 1, 8, 3],
  [234, 220, 221, 247],
  [4, 7, 2, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 221, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 135, 2, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 202, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 173],
  [234, 220, 221, 247, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 135, 2, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 222, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 173, 1, 8, 3],
  [4, 7, 2, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 221, 1, 3, 9, 2, 4, 15, 2, 248, 222, 219, 233],
]

def h7ConeChunk : Fin 3 → List (List Nat)
  | ⟨0, _⟩ => h7ConeChunk_0
  | ⟨1, _⟩ => h7ConeChunk_1
  | ⟨2, _⟩ => h7ConeChunk_2

def W_H7_Cone (w : Word) : Prop := ∃ c : Fin 3, ∃ ns ∈ h7ConeChunk c, w = decWord ns
def B_H7_Cone (w : Word) : Prop := ∃ c : Fin 3, ∃ ns ∈ h7ConeChunk c, w = invWord (decWord ns)

theorem H7_Cone_inv_iff (w : Word) : B_H7_Cone w ↔ W_H7_Cone (invWord w) := by
  constructor
  · rintro ⟨c, ns, hmem, rfl⟩; exact ⟨c, ns, hmem, invWord_invWord _⟩
  · rintro ⟨c, ns, hmem, h⟩; exact ⟨c, ns, hmem, by rw [← invWord_invWord w, h]⟩

section
set_option maxRecDepth 8192
private theorem h7_W_in_H7_Cone : ∀ i : Fin 7, W_H7_Cone (h7U i ++ h7V i)
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, h7ConeChunk_0[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨1, by decide⟩, h7ConeChunk_1[7]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨1, by decide⟩, h7ConeChunk_1[15]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨3, _⟩ => ⟨⟨1, by decide⟩, h7ConeChunk_1[19]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨4, _⟩ => ⟨⟨2, by decide⟩, h7ConeChunk_2[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨5, _⟩ => ⟨⟨2, by decide⟩, h7ConeChunk_2[21]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨6, _⟩ => ⟨⟨2, by decide⟩, h7ConeChunk_2[22]'(by decide), List.getElem_mem (by decide), by rfl⟩

private theorem h7_B_in_H7_Cone : ∀ i j : Fin 7, H7Edge i j → B_H7_Cone (h7U i ++ h7V j) := by
  intro i j h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨0, by decide⟩, h7ConeChunk_0[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨1, by decide⟩, h7ConeChunk_1[10]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨0, by decide⟩, h7ConeChunk_0[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨2, by decide⟩, h7ConeChunk_2[16]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨2, by decide⟩, h7ConeChunk_2[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨0, by decide⟩, h7ConeChunk_0[19]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨1, by decide⟩, h7ConeChunk_1[7]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨0, by decide⟩, h7ConeChunk_0[19]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨1, by decide⟩, h7ConeChunk_1[15]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨1, by decide⟩, h7ConeChunk_1[15]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨2, by decide⟩, h7ConeChunk_2[23]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨2, by decide⟩, h7ConeChunk_2[8]'(by decide), List.getElem_mem (by decide), by rfl⟩
end

private def checkH7ConeWordNat53 (ns : List Nat) : Bool :=
  checkPdNatWord ns &&
  intNeZero (chen2EvalNat c2ConeXNat c2ConeYNat c2ConeZNat ns) &&
  intEqZero (chen2EvalNat c2ConeXNat c2ConeYNat c2ConeZNat (invWordNat ns)) &&
  evalNfa4Nat h7ConeNfa4OpNat ns &&
  !(evalNfa4Nat h7ConeNfa4OpNat (invWordNat ns))

section
set_option maxRecDepth 8192
private theorem h7ConeChunk53_0_ok : h7ConeChunk_0.all checkH7ConeWordNat53 = true := by rfl
private theorem h7ConeChunk53_1_ok : h7ConeChunk_1.all checkH7ConeWordNat53 = true := by rfl
private theorem h7ConeChunk53_2_ok : h7ConeChunk_2.all checkH7ConeWordNat53 = true := by rfl

private theorem h7ConeChunk53_all_ok : ∀ c : Fin 3, (h7ConeChunk c).all checkH7ConeWordNat53 = true
  | ⟨0, _⟩ => h7ConeChunk53_0_ok
  | ⟨1, _⟩ => h7ConeChunk53_1_ok
  | ⟨2, _⟩ => h7ConeChunk53_2_ok
end

/-- `[机证]` EXACT `r_K = 3 < 4 = r_+ = r_NFA` ON `H7_cone` (`173` causal steps, `74` pos / `74` neg = `148` words). -/
theorem theorem_H7_cone_exact_3_vs_4 (K : Type) [OrderedFieldK K] :
    (∀ w, B_H7_Cone w ↔ W_H7_Cone (invWord w)) ∧
    (∀ w, W_H7_Cone w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_H7_Cone w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_H7_Cone B_H7_Cone) ∧
    SignedPromiseCertifies (chen2Rep3Gen K c2ConeX c2ConeY c2ConeZ) W_H7_Cone B_H7_Cone ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_H7_Cone B_H7_Cone) ∧
    NonNegPromiseCertifies (nfaToNonNeg K h7ConeNFA4) W_H7_Cone B_H7_Cone ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_H7_Cone B_H7_Cone) ∧
    NFAPromiseCertifies h7ConeNFA4 W_H7_Cone B_H7_Cone := by
  have hlb := theorem_H7_universal_lower_bounds K W_H7_Cone B_H7_Cone h7U h7V h7_W_in_H7_Cone h7_B_in_H7_Cone
  have hnfa : NFAPromiseCertifies h7ConeNFA4 W_H7_Cone B_H7_Cone := by
    constructor
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := List.all_eq_true.mp (h7ConeChunk53_all_ok c) ns hmem
      simp only [checkH7ConeWordNat53, Bool.and_eq_true] at hc
      have hpd := pd_of_checkPdNatWord hc.1.1.1.1
      exact (evalNfa4Nat_iff h7ConeNfa4OpNat ns hpd.1).mp hc.1.2
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := List.all_eq_true.mp (h7ConeChunk53_all_ok c) ns hmem
      simp only [checkH7ConeWordNat53, Bool.and_eq_true, Bool.not_eq_true'] at hc
      have hpd := pd_of_checkPdNatWord hc.1.1.1.1
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff h7ConeNfa4OpNat (invWordNat ns) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2] at ht; cases ht
  refine ⟨H7_Cone_inv_iff, ?_, ?_, hlb.1, ?_, hlb.2.1,
    theorem_nfa_compiles_to_nonneg K h7ConeNFA4 W_H7_Cone B_H7_Cone hnfa, hlb.2.2, hnfa⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := List.all_eq_true.mp (h7ConeChunk53_all_ok c) ns hmem
    simp only [checkH7ConeWordNat53, Bool.and_eq_true] at hc
    have hpd := pd_of_checkPdNatWord hc.1.1.1.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := List.all_eq_true.mp (h7ConeChunk53_all_ok c) ns hmem
    simp only [checkH7ConeWordNat53, Bool.and_eq_true] at hc
    have hpd := pd_of_checkPdNatWord hc.1.1.1.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩
  · constructor
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := List.all_eq_true.mp (h7ConeChunk53_all_ok c) ns hmem
      simp only [checkH7ConeWordNat53, Bool.and_eq_true] at hc
      have hpd := pd_of_checkPdNatWord hc.1.1.1.1
      unfold c2ConeX c2ConeY c2ConeZ
      rw [chen2Rep3Gen_eval_decWord K c2ConeXNat c2ConeYNat c2ConeZNat ns hpd.1]
      exact OrderedFieldK.intCast_ne_zero_of_ne_zero (intNeZero_true hc.1.1.1.2)
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := List.all_eq_true.mp (h7ConeChunk53_all_ok c) ns hmem
      simp only [checkH7ConeWordNat53, Bool.and_eq_true] at hc
      have hpd := pd_of_checkPdNatWord hc.1.1.1.1
      unfold c2ConeX c2ConeY c2ConeZ
      rw [← decWord_invWordNat hpd.1,
          chen2Rep3Gen_eval_decWord K c2ConeXNat c2ConeYNat c2ConeZNat (invWordNat ns) (invWordNat_ge_one hpd.1),
          intEqZero_true hc.1.1.2]
      rfl

-- 6D. HISTORIC CROWN JEWEL: ENTIRE UNFILTERED `Full_1464` (`499 + 499 = 998` WORDS!)
--     EXACT `r_K = 3 < 4 = r_+ = r_NFA` OVER EVERY `[OrderedFieldK K]`!
def full1464MatOpNat (k : Nat) : Mat3Op :=
  if Nat.ble k 162 then
    if Nat.ble k 97 then
      if Nat.ble k 37 then
        if Nat.ble k 20 then
          if Nat.ble k 8 then
            if Nat.ble k 4 then
              if Nat.ble k 2 then
                if Nat.ble k 1 then
                  if Nat.beq k 1 then .mat (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) else .id
                else
                  if Nat.beq k 2 then .mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) else .id
              else
                if Nat.ble k 3 then
                  if Nat.beq k 3 then .mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) else .id
                else
                  if Nat.beq k 4 then .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 1) else .id
            else
              if Nat.ble k 7 then
                if Nat.ble k 5 then
                  if Nat.beq k 5 then .zero else .id
                else
                  if Nat.beq k 7 then .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 0) else .id
              else
                if Nat.beq k 8 then .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) else .id
          else
            if Nat.ble k 15 then
              if Nat.ble k 10 then
                if Nat.ble k 9 then
                  if Nat.beq k 9 then .mat (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) else .id
                else
                  if Nat.beq k 10 then .mat (Int.ofNat 3) (Int.ofNat 4) (Int.ofNat 3) (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 4) (Int.ofNat 5) (Int.ofNat 4) else .id
              else
                if Nat.ble k 12 then
                  if Nat.beq k 12 then .zero else .id
                else
                  if Nat.beq k 15 then .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) else .id
            else
              if Nat.ble k 18 then
                if Nat.ble k 16 then
                  if Nat.beq k 16 then .mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) else .id
                else
                  if Nat.beq k 18 then .zero else .id
              else
                if Nat.beq k 20 then .zero else .id
        else
          if Nat.ble k 29 then
            if Nat.ble k 26 then
              if Nat.ble k 22 then
                if Nat.ble k 21 then
                  if Nat.beq k 21 then .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) else .id
                else
                  if Nat.beq k 22 then .zero else .id
              else
                if Nat.ble k 24 then
                  if Nat.beq k 24 then .zero else .id
                else
                  if Nat.beq k 26 then .zero else .id
            else
              if Nat.ble k 28 then
                if Nat.ble k 27 then
                  if Nat.beq k 27 then .mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) else .id
                else
                  if Nat.beq k 28 then .zero else .id
              else
                if Nat.beq k 29 then .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) else .id
          else
            if Nat.ble k 34 then
              if Nat.ble k 32 then
                if Nat.ble k 30 then
                  if Nat.beq k 30 then .zero else .id
                else
                  if Nat.beq k 32 then .zero else .id
              else
                if Nat.beq k 34 then .zero else .id
            else
              if Nat.ble k 36 then
                if Nat.ble k 35 then
                  if Nat.beq k 35 then .mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) else .id
                else
                  if Nat.beq k 36 then .zero else .id
              else
                if Nat.beq k 37 then .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) else .id
      else
        if Nat.ble k 64 then
          if Nat.ble k 46 then
            if Nat.ble k 43 then
              if Nat.ble k 40 then
                if Nat.ble k 38 then
                  if Nat.beq k 38 then .zero else .id
                else
                  if Nat.beq k 40 then .zero else .id
              else
                if Nat.ble k 42 then
                  if Nat.beq k 42 then .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) else .id
                else
                  if Nat.beq k 43 then .mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) else .id
            else
              if Nat.ble k 45 then
                if Nat.ble k 44 then
                  if Nat.beq k 44 then .zero else .id
                else
                  if Nat.beq k 45 then .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) else .id
              else
                if Nat.beq k 46 then .zero else .id
          else
            if Nat.ble k 52 then
              if Nat.ble k 51 then
                if Nat.ble k 48 then
                  if Nat.beq k 48 then .mat (Int.negSucc 2) (Int.negSucc 6) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) else .id
                else
                  if Nat.beq k 51 then .mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) else .id
              else
                if Nat.beq k 52 then .zero else .id
            else
              if Nat.ble k 60 then
                if Nat.ble k 57 then
                  if Nat.beq k 57 then .mat (Int.ofNat 4) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) else .id
                else
                  if Nat.beq k 60 then .zero else .id
              else
                if Nat.beq k 64 then .zero else .id
        else
          if Nat.ble k 84 then
            if Nat.ble k 76 then
              if Nat.ble k 70 then
                if Nat.ble k 68 then
                  if Nat.beq k 68 then .zero else .id
                else
                  if Nat.beq k 70 then .zero else .id
              else
                if Nat.ble k 72 then
                  if Nat.beq k 72 then .zero else .id
                else
                  if Nat.beq k 76 then .zero else .id
            else
              if Nat.ble k 80 then
                if Nat.ble k 78 then
                  if Nat.beq k 78 then .mat (Int.negSucc 403) (Int.ofNat 400) (Int.negSucc 1473) (Int.negSucc 441) (Int.negSucc 91) (Int.ofNat 46) (Int.ofNat 49) (Int.ofNat 0) (Int.ofNat 0) else .id
                else
                  if Nat.beq k 80 then .zero else .id
              else
                if Nat.beq k 84 then .mat (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) else .id
          else
            if Nat.ble k 88 then
              if Nat.ble k 86 then
                if Nat.ble k 85 then
                  if Nat.beq k 85 then .mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) else .id
                else
                  if Nat.beq k 86 then .zero else .id
              else
                if Nat.beq k 88 then .zero else .id
            else
              if Nat.ble k 92 then
                if Nat.ble k 90 then
                  if Nat.beq k 90 then .mat (Int.negSucc 3088243) (Int.ofNat 149242) (Int.ofNat 447726) (Int.ofNat 531) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 177) (Int.ofNat 4402639) (Int.ofNat 0) else .id
                else
                  if Nat.beq k 92 then .zero else .id
              else
                if Nat.beq k 97 then .mat (Int.ofNat 9081) (Int.negSucc 12940) (Int.ofNat 28842) (Int.negSucc 2) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 3) (Int.ofNat 6) (Int.ofNat 0) else .id
    else
      if Nat.ble k 130 then
        if Nat.ble k 114 then
          if Nat.ble k 104 then
            if Nat.ble k 101 then
              if Nat.ble k 99 then
                if Nat.ble k 98 then
                  if Nat.beq k 98 then .mat (Int.ofNat 17) (Int.ofNat 0) (Int.negSucc 277) (Int.negSucc 0) (Int.negSucc 277) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) else .id
                else
                  if Nat.beq k 99 then .mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) else .id
              else
                if Nat.ble k 100 then
                  if Nat.beq k 100 then .zero else .id
                else
                  if Nat.beq k 101 then .mat (Int.negSucc 632) (Int.ofNat 45) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 63) (Int.ofNat 0) (Int.ofNat 5760) (Int.negSucc 63) else .id
            else
              if Nat.ble k 103 then
                if Nat.ble k 102 then
                  if Nat.beq k 102 then .mat (Int.negSucc 530) (Int.negSucc 3350578) (Int.ofNat 0) (Int.negSucc 11894222) (Int.ofNat 3350579) (Int.ofNat 3350579) (Int.ofNat 0) (Int.negSucc 204385318) (Int.ofNat 0) else .id
                else
                  if Nat.beq k 103 then .mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) else .id
              else
                if Nat.beq k 104 then .zero else .id
          else
            if Nat.ble k 111 then
              if Nat.ble k 110 then
                if Nat.ble k 108 then
                  if Nat.beq k 108 then .zero else .id
                else
                  if Nat.beq k 110 then .mat (Int.ofNat 98) (Int.negSucc 27) (Int.ofNat 199) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) else .id
              else
                if Nat.beq k 111 then .mat (Int.ofNat 213340) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 9090) (Int.ofNat 0) (Int.ofNat 845463) (Int.ofNat 0) (Int.ofNat 281821) (Int.negSucc 281820) else .id
            else
              if Nat.ble k 113 then
                if Nat.ble k 112 then
                  if Nat.beq k 112 then .mat (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) else .id
                else
                  if Nat.beq k 113 then .mat (Int.negSucc 2302) (Int.negSucc 40) (Int.ofNat 41) (Int.negSucc 210) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 211) (Int.negSucc 8650) (Int.negSucc 8650) else .id
              else
                if Nat.beq k 114 then .mat (Int.ofNat 1) (Int.ofNat 61) (Int.negSucc 396) (Int.ofNat 0) (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 336) (Int.ofNat 0) else .id
        else
          if Nat.ble k 123 then
            if Nat.ble k 119 then
              if Nat.ble k 116 then
                if Nat.ble k 115 then
                  if Nat.beq k 115 then .mat (Int.ofNat 3539) (Int.negSucc 3096) (Int.ofNat 9983) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) else .id
                else
                  if Nat.beq k 116 then .mat (Int.ofNat 31) (Int.ofNat 17) (Int.negSucc 16) (Int.ofNat 32) (Int.ofNat 0) (Int.ofNat 34) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 1) else .id
              else
                if Nat.ble k 118 then
                  if Nat.beq k 118 then .mat (Int.negSucc 3) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) else .id
                else
                  if Nat.beq k 119 then .mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) else .id
            else
              if Nat.ble k 122 then
                if Nat.ble k 120 then
                  if Nat.beq k 120 then .zero else .id
                else
                  if Nat.beq k 122 then .zero else .id
              else
                if Nat.beq k 123 then .mat (Int.negSucc 487979) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 3538) (Int.negSucc 1666868) (Int.ofNat 0) (Int.ofNat 3539) (Int.ofNat 0) (Int.negSucc 1666868) else .id
          else
            if Nat.ble k 126 then
              if Nat.ble k 125 then
                if Nat.ble k 124 then
                  if Nat.beq k 124 then .mat (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) else .id
                else
                  if Nat.beq k 125 then .mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) else .id
              else
                if Nat.beq k 126 then .zero else .id
            else
              if Nat.ble k 128 then
                if Nat.ble k 127 then
                  if Nat.beq k 127 then .mat (Int.ofNat 0) (Int.negSucc 444435) (Int.negSucc 222217) (Int.ofNat 222218) (Int.negSucc 222217) (Int.ofNat 0) (Int.ofNat 258201) (Int.ofNat 689328) (Int.ofNat 473763) else .id
                else
                  if Nat.beq k 128 then .mat (Int.negSucc 757) (Int.ofNat 579) (Int.negSucc 2466) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) else .id
              else
                if Nat.beq k 130 then .mat (Int.negSucc 42) (Int.ofNat 7) (Int.negSucc 0) (Int.negSucc 15961) (Int.negSucc 6) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 13250) else .id
      else
        if Nat.ble k 145 then
          if Nat.ble k 138 then
            if Nat.ble k 135 then
              if Nat.ble k 133 then
                if Nat.ble k 131 then
                  if Nat.beq k 131 then .mat (Int.ofNat 1) (Int.negSucc 8) (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (Int.negSucc 4) else .id
                else
                  if Nat.beq k 133 then .mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) else .id
              else
                if Nat.ble k 134 then
                  if Nat.beq k 134 then .zero else .id
                else
                  if Nat.beq k 135 then .mat (Int.ofNat 5344546) (Int.negSucc 4697674) (Int.ofNat 140) (Int.ofNat 1571326) (Int.negSucc 1571325) (Int.ofNat 0) (Int.negSucc 1571325) (Int.ofNat 0) (Int.negSucc 6285303) else .id
            else
              if Nat.ble k 137 then
                if Nat.ble k 136 then
                  if Nat.beq k 136 then .mat (Int.ofNat 2071) (Int.negSucc 1212) (Int.ofNat 0) (Int.negSucc 9114991) (Int.negSucc 1212) (Int.ofNat 1213) (Int.negSucc 16033547) (Int.ofNat 0) (Int.ofNat 0) else .id
                else
                  if Nat.beq k 137 then .mat (Int.ofNat 6) (Int.ofNat 13252) (Int.ofNat 0) (Int.negSucc 8) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 16006) else .id
              else
                if Nat.beq k 138 then .mat (Int.ofNat 22085) (Int.ofNat 0) (Int.ofNat 81) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) else .id
          else
            if Nat.ble k 141 then
              if Nat.ble k 140 then
                if Nat.ble k 139 then
                  if Nat.beq k 139 then .mat (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) else .id
                else
                  if Nat.beq k 140 then .mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 12) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) else .id
              else
                if Nat.beq k 141 then .mat (Int.ofNat 163169) (Int.negSucc 30150) (Int.ofNat 0) (Int.negSucc 427724) (Int.negSucc 30150) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 319192) else .id
            else
              if Nat.ble k 143 then
                if Nat.ble k 142 then
                  if Nat.beq k 142 then .mat (Int.ofNat 20) (Int.ofNat 254) (Int.negSucc 308) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) else .id
                else
                  if Nat.beq k 143 then .mat (Int.ofNat 2) (Int.negSucc 8) (Int.negSucc 1) (Int.ofNat 5) (Int.negSucc 4) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 4) (Int.ofNat 5) else .id
              else
                if Nat.beq k 145 then .mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) else .id
        else
          if Nat.ble k 153 then
            if Nat.ble k 150 then
              if Nat.ble k 148 then
                if Nat.ble k 146 then
                  if Nat.beq k 146 then .zero else .id
                else
                  if Nat.beq k 148 then .zero else .id
              else
                if Nat.ble k 149 then
                  if Nat.beq k 149 then .mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) else .id
                else
                  if Nat.beq k 150 then .zero else .id
            else
              if Nat.ble k 152 then
                if Nat.ble k 151 then
                  if Nat.beq k 151 then .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) else .id
                else
                  if Nat.beq k 152 then .zero else .id
              else
                if Nat.beq k 153 then .mat (Int.negSucc 5) (Int.negSucc 13249) (Int.ofNat 16007) (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) else .id
          else
            if Nat.ble k 156 then
              if Nat.ble k 155 then
                if Nat.ble k 154 then
                  if Nat.beq k 154 then .mat (Int.ofNat 79506) (Int.ofNat 0) (Int.ofNat 733) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) else .id
                else
                  if Nat.beq k 155 then .mat (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 5) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) else .id
              else
                if Nat.beq k 156 then .mat (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) else .id
            else
              if Nat.ble k 158 then
                if Nat.ble k 157 then
                  if Nat.beq k 157 then .mat (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) else .id
                else
                  if Nat.beq k 158 then .mat (Int.ofNat 4) (Int.ofNat 21) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) else .id
              else
                if Nat.beq k 162 then .zero else .id
  else
    if Nat.ble k 246 then
      if Nat.ble k 201 then
        if Nat.ble k 183 then
          if Nat.ble k 171 then
            if Nat.ble k 168 then
              if Nat.ble k 165 then
                if Nat.ble k 164 then
                  if Nat.beq k 164 then .zero else .id
                else
                  if Nat.beq k 165 then .mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) else .id
              else
                if Nat.ble k 166 then
                  if Nat.beq k 166 then .zero else .id
                else
                  if Nat.beq k 168 then .zero else .id
            else
              if Nat.ble k 170 then
                if Nat.ble k 169 then
                  if Nat.beq k 169 then .mat (Int.ofNat 29489381230417011) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 5030929) (Int.ofNat 2515465) (Int.ofNat 98520849940867705) (Int.ofNat 5030930) else .id
                else
                  if Nat.beq k 170 then .mat (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) else .id
              else
                if Nat.beq k 171 then .mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) else .id
          else
            if Nat.ble k 179 then
              if Nat.ble k 176 then
                if Nat.ble k 172 then
                  if Nat.beq k 172 then .mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 2) (Int.negSucc 13896) (Int.ofNat 48021) (Int.ofNat 3) (Int.negSucc 833) (Int.ofNat 0) (Int.ofNat 0) else .id
                else
                  if Nat.beq k 176 then .zero else .id
              else
                if Nat.ble k 178 then
                  if Nat.beq k 178 then .zero else .id
                else
                  if Nat.beq k 179 then .mat (Int.negSucc 36) (Int.negSucc 62) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 63) else .id
            else
              if Nat.ble k 182 then
                if Nat.ble k 180 then
                  if Nat.beq k 180 then .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) else .id
                else
                  if Nat.beq k 182 then .zero else .id
              else
                if Nat.beq k 183 then .mat (Int.negSucc 208958) (Int.ofNat 59) (Int.ofNat 118) (Int.ofNat 3349) (Int.ofNat 197591) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 197590) (Int.ofNat 0) else .id
        else
          if Nat.ble k 192 then
            if Nat.ble k 187 then
              if Nat.ble k 185 then
                if Nat.ble k 184 then
                  if Nat.beq k 184 then .mat (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) else .id
                else
                  if Nat.beq k 185 then .mat (Int.ofNat 19068) (Int.negSucc 385163) (Int.ofNat 0) (Int.negSucc 49794) (Int.ofNat 0) (Int.negSucc 49794) (Int.ofNat 49795) (Int.ofNat 0) (Int.ofNat 0) else .id
              else
                if Nat.ble k 186 then
                  if Nat.beq k 186 then .mat (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 91) (Int.ofNat 21) (Int.negSucc 90) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 90) (Int.ofNat 0) else .id
                else
                  if Nat.beq k 187 then .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) else .id
            else
              if Nat.ble k 190 then
                if Nat.ble k 188 then
                  if Nat.beq k 188 then .zero else .id
                else
                  if Nat.beq k 190 then .zero else .id
              else
                if Nat.beq k 192 then .zero else .id
          else
            if Nat.ble k 197 then
              if Nat.ble k 196 then
                if Nat.ble k 194 then
                  if Nat.beq k 194 then .zero else .id
                else
                  if Nat.beq k 196 then .zero else .id
              else
                if Nat.beq k 197 then .mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) else .id
            else
              if Nat.ble k 200 then
                if Nat.ble k 198 then
                  if Nat.beq k 198 then .zero else .id
                else
                  if Nat.beq k 200 then .zero else .id
              else
                if Nat.beq k 201 then .mat (Int.ofNat 8971200) (Int.negSucc 8776570) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 22139) (Int.ofNat 5977530) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 5977529) else .id
      else
        if Nat.ble k 221 then
          if Nat.ble k 212 then
            if Nat.ble k 207 then
              if Nat.ble k 204 then
                if Nat.ble k 202 then
                  if Nat.beq k 202 then .mat (Int.ofNat 78) (Int.ofNat 0) (Int.negSucc 384) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) else .id
                else
                  if Nat.beq k 204 then .zero else .id
              else
                if Nat.ble k 206 then
                  if Nat.beq k 206 then .zero else .id
                else
                  if Nat.beq k 207 then .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) else .id
            else
              if Nat.ble k 210 then
                if Nat.ble k 208 then
                  if Nat.beq k 208 then .zero else .id
                else
                  if Nat.beq k 210 then .zero else .id
              else
                if Nat.beq k 212 then .zero else .id
          else
            if Nat.ble k 218 then
              if Nat.ble k 216 then
                if Nat.ble k 214 then
                  if Nat.beq k 214 then .zero else .id
                else
                  if Nat.beq k 216 then .zero else .id
              else
                if Nat.beq k 218 then .zero else .id
            else
              if Nat.ble k 220 then
                if Nat.ble k 219 then
                  if Nat.beq k 219 then .mat (Int.negSucc 8543936) (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 0) (Int.ofNat 26156883) (Int.ofNat 0) (Int.negSucc 147778) (Int.negSucc 8718960) (Int.ofNat 0) else .id
                else
                  if Nat.beq k 220 then .mat (Int.negSucc 334479) (Int.ofNat 0) (Int.ofNat 1966827) (Int.negSucc 930048) (Int.negSucc 17701442) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) else .id
              else
                if Nat.beq k 221 then .mat (Int.ofNat 119509546) (Int.negSucc 55185672) (Int.negSucc 809) (Int.negSucc 1502579572) (Int.ofNat 1306201) (Int.ofNat 1058022810) (Int.ofNat 21369367) (Int.ofNat 0) (Int.ofNat 0) else .id
        else
          if Nat.ble k 232 then
            if Nat.ble k 228 then
              if Nat.ble k 224 then
                if Nat.ble k 222 then
                  if Nat.beq k 222 then .mat (Int.ofNat 85) (Int.negSucc 3560) (Int.negSucc 1599) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 104) (Int.negSucc 2098) (Int.ofNat 0) else .id
                else
                  if Nat.beq k 224 then .zero else .id
              else
                if Nat.ble k 226 then
                  if Nat.beq k 226 then .zero else .id
                else
                  if Nat.beq k 228 then .zero else .id
            else
              if Nat.ble k 231 then
                if Nat.ble k 230 then
                  if Nat.beq k 230 then .zero else .id
                else
                  if Nat.beq k 231 then .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) else .id
              else
                if Nat.beq k 232 then .zero else .id
          else
            if Nat.ble k 240 then
              if Nat.ble k 238 then
                if Nat.ble k 236 then
                  if Nat.beq k 236 then .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 183902) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 601744) else .id
                else
                  if Nat.beq k 238 then .zero else .id
              else
                if Nat.beq k 240 then .zero else .id
            else
              if Nat.ble k 244 then
                if Nat.ble k 242 then
                  if Nat.beq k 242 then .zero else .id
                else
                  if Nat.beq k 244 then .zero else .id
              else
                if Nat.beq k 246 then .zero else .id
    else
      if Nat.ble k 296 then
        if Nat.ble k 270 then
          if Nat.ble k 258 then
            if Nat.ble k 252 then
              if Nat.ble k 248 then
                if Nat.ble k 247 then
                  if Nat.beq k 247 then .mat (Int.ofNat 541857601) (Int.negSucc 18458232976239) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 2056295042429) (Int.ofNat 0) (Int.negSucc 2056295042428) (Int.negSucc 2056295042428) (Int.ofNat 2056295042429) else .id
                else
                  if Nat.beq k 248 then .mat (Int.negSucc 20) (Int.ofNat 0) (Int.negSucc 16) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) else .id
              else
                if Nat.ble k 250 then
                  if Nat.beq k 250 then .zero else .id
                else
                  if Nat.beq k 252 then .zero else .id
            else
              if Nat.ble k 256 then
                if Nat.ble k 254 then
                  if Nat.beq k 254 then .zero else .id
                else
                  if Nat.beq k 256 then .zero else .id
              else
                if Nat.beq k 258 then .zero else .id
          else
            if Nat.ble k 264 then
              if Nat.ble k 262 then
                if Nat.ble k 260 then
                  if Nat.beq k 260 then .zero else .id
                else
                  if Nat.beq k 262 then .zero else .id
              else
                if Nat.beq k 264 then .zero else .id
            else
              if Nat.ble k 268 then
                if Nat.ble k 266 then
                  if Nat.beq k 266 then .zero else .id
                else
                  if Nat.beq k 268 then .zero else .id
              else
                if Nat.beq k 270 then .zero else .id
        else
          if Nat.ble k 284 then
            if Nat.ble k 278 then
              if Nat.ble k 274 then
                if Nat.ble k 272 then
                  if Nat.beq k 272 then .zero else .id
                else
                  if Nat.beq k 274 then .zero else .id
              else
                if Nat.ble k 276 then
                  if Nat.beq k 276 then .zero else .id
                else
                  if Nat.beq k 278 then .zero else .id
            else
              if Nat.ble k 282 then
                if Nat.ble k 280 then
                  if Nat.beq k 280 then .zero else .id
                else
                  if Nat.beq k 282 then .zero else .id
              else
                if Nat.beq k 284 then .zero else .id
          else
            if Nat.ble k 290 then
              if Nat.ble k 288 then
                if Nat.ble k 286 then
                  if Nat.beq k 286 then .zero else .id
                else
                  if Nat.beq k 288 then .zero else .id
              else
                if Nat.beq k 290 then .zero else .id
            else
              if Nat.ble k 294 then
                if Nat.ble k 292 then
                  if Nat.beq k 292 then .zero else .id
                else
                  if Nat.beq k 294 then .zero else .id
              else
                if Nat.beq k 296 then .zero else .id
      else
        if Nat.ble k 322 then
          if Nat.ble k 310 then
            if Nat.ble k 304 then
              if Nat.ble k 300 then
                if Nat.ble k 298 then
                  if Nat.beq k 298 then .zero else .id
                else
                  if Nat.beq k 300 then .zero else .id
              else
                if Nat.ble k 302 then
                  if Nat.beq k 302 then .zero else .id
                else
                  if Nat.beq k 304 then .zero else .id
            else
              if Nat.ble k 308 then
                if Nat.ble k 306 then
                  if Nat.beq k 306 then .zero else .id
                else
                  if Nat.beq k 308 then .zero else .id
              else
                if Nat.beq k 310 then .zero else .id
          else
            if Nat.ble k 316 then
              if Nat.ble k 314 then
                if Nat.ble k 312 then
                  if Nat.beq k 312 then .zero else .id
                else
                  if Nat.beq k 314 then .zero else .id
              else
                if Nat.beq k 316 then .zero else .id
            else
              if Nat.ble k 320 then
                if Nat.ble k 318 then
                  if Nat.beq k 318 then .zero else .id
                else
                  if Nat.beq k 320 then .zero else .id
              else
                if Nat.beq k 322 then .zero else .id
        else
          if Nat.ble k 338 then
            if Nat.ble k 332 then
              if Nat.ble k 326 then
                if Nat.ble k 324 then
                  if Nat.beq k 324 then .zero else .id
                else
                  if Nat.beq k 326 then .zero else .id
              else
                if Nat.ble k 330 then
                  if Nat.beq k 330 then .zero else .id
                else
                  if Nat.beq k 332 then .zero else .id
            else
              if Nat.ble k 336 then
                if Nat.ble k 334 then
                  if Nat.beq k 334 then .zero else .id
                else
                  if Nat.beq k 336 then .zero else .id
              else
                if Nat.beq k 338 then .zero else .id
          else
            if Nat.ble k 346 then
              if Nat.ble k 344 then
                if Nat.ble k 342 then
                  if Nat.beq k 342 then .zero else .id
                else
                  if Nat.beq k 344 then .zero else .id
              else
                if Nat.beq k 346 then .zero else .id
            else
              if Nat.ble k 350 then
                if Nat.ble k 348 then
                  if Nat.beq k 348 then .zero else .id
                else
                  if Nat.beq k 350 then .zero else .id
              else
                if Nat.beq k 352 then .zero else .id

def full1464MatOp (l : SignedLetter) : Mat3Op := full1464MatOpNat (encLetter l)

def full1464Rep3 (K : Type) [OrderedFieldK K] : LinearRep K 3 :=
  intMat3Rep K full1464MatOp

def full1464Chunk_0 : List (List Nat) := [
  [4, 7],
  [6, 11, 1, 1, 1, 1, 8, 3],
  [6, 11, 17, 21],
  [6, 19, 1, 1, 1, 1, 8, 3],
  [6, 11, 17, 21, 1, 3, 9, 2, 4, 15],
  [6, 11, 17, 21, 27],
  [6, 19, 23, 29],
  [6, 25, 1, 1, 1, 1, 8, 3],
  [6, 19, 23, 29, 1, 3, 9, 2, 4, 15],
  [6, 19, 23, 29, 35],
  [6, 25, 31, 37],
  [6, 33, 1, 1, 1, 1, 8, 3],
  [6, 11, 17, 21, 27, 1, 8, 3],
  [6, 25, 31, 37, 1, 3, 9, 2, 4, 15],
  [6, 25, 31, 37, 43],
  [6, 33, 39, 45],
  [6, 19, 23, 29, 35, 1, 8, 3],
  [6, 33, 39, 45, 1, 3, 9, 2, 4, 15],
  [6, 33, 39, 45, 51],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [6, 11, 17, 21, 27, 1, 16, 13],
  [6, 25, 31, 37, 43, 1, 8, 3],
  [6, 19, 23, 29, 35, 1, 16, 13],
  [6, 33, 39, 45, 51, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
]

def full1464Chunk_1 : List (List Nat) := [
  [56, 50, 42, 59, 1, 1, 1, 1, 8, 3],
  [6, 25, 31, 37, 43, 1, 16, 13],
  [56, 50, 42, 59, 63, 71],
  [16, 3, 1, 10, 4, 2, 56, 50, 42, 67, 1, 1, 1, 1, 8, 3],
  [62, 56, 50, 42, 69, 1, 1, 1, 1, 8, 3],
  [6, 33, 39, 45, 51, 1, 16, 13],
  [56, 50, 42, 59, 63, 71, 1, 3, 9, 2, 4, 15],
  [56, 50, 42, 59, 63, 71, 85],
  [16, 3, 1, 10, 4, 2, 56, 50, 42, 67, 75, 87],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 1, 1, 1, 1, 8, 3],
  [62, 56, 50, 42, 69, 79, 91],
  [4, 7, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97],
  [16, 3, 1, 10, 4, 2, 56, 50, 42, 67, 75, 87, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 56, 50, 42, 67, 75, 87, 99],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 89, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 89, 101],
  [62, 56, 50, 42, 69, 79, 91, 1, 3, 9, 2, 4, 15],
  [62, 56, 50, 42, 69, 79, 91, 103],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107],
  [56, 50, 42, 59, 63, 71, 85, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 111],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 89, 101, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 89, 101, 113],
]

def full1464Chunk_2 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115],
  [4, 7, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 119],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 2, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 56, 50, 42, 67, 75, 87, 99, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 89, 101, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [62, 56, 50, 42, 69, 79, 91, 103, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 123],
  [4, 7, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 1, 3, 9, 2, 4, 15],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 125],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129],
  [56, 50, 42, 59, 63, 71, 85, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 111, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 89, 101, 113, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 2, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 2, 96, 82, 83, 105, 133],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 119, 1, 8, 3],
]

def full1464Chunk_3 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 135],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15],
  [118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 137],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 1, 90, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 56, 50, 42, 67, 75, 87, 99, 1, 16, 13],
  [62, 56, 50, 42, 69, 79, 91, 103, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 116, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 1, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 123, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 132, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117],
  [118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 131, 139],
  [4, 7, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 1, 116, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 2, 96, 82, 83, 105, 133, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 2, 96, 82, 83, 105, 133, 145],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 147],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 125, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 1, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 151],
  [16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 153],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 102, 90, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 111, 1, 16, 13],
]

def full1464Chunk_4 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 89, 101, 113, 1, 16, 13],
  [118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 131, 139, 1, 3, 9, 2, 4, 15],
  [118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 131, 139, 155],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 1, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 141, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 144, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 143, 157],
  [4, 7, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 161],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 147, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 147, 163],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 119, 1, 16, 13],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 1, 3, 9, 2, 4, 15],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 165],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 167],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 169],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 135, 2, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 135, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 2, 96, 82, 83, 105, 171],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 138, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117],
  [118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 137, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 14, 15, 2, 112, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 89, 101, 113, 1, 16, 13, 2, 2, 2, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 175],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 123, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 140, 132, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 1, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 141, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
]

def full1464Chunk_5 : List (List Nat) := [
  [16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 143, 157, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 143, 157, 179],
  [4, 7, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 161, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 161, 181],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 185],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 2, 96, 82, 83, 105, 133, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 187],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 2, 96, 82, 83, 105, 133, 145, 1, 8, 3],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 147, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 167, 1, 3, 9, 2, 4, 15],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 167, 189],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 125, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 169, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 169, 191],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 193],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 195],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 136, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 135, 1, 16, 3, 1, 10, 4, 2, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 2, 96, 82, 83, 105, 171, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 2, 96, 82, 83, 105, 171, 197],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 199],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15, 2, 138, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 1, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 151, 2, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 1, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 151, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 154, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15],
]

def full1464Chunk_6 : List (List Nat) := [
  [16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 153, 1, 8, 3],
  [174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 201],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 111, 1, 16, 13, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 1, 1, 1, 1, 14, 15, 2, 114, 102, 90, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 177, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 177, 203],
  [118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 131, 139, 155, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 1, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 141, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 1, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 141, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 158, 144, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 161, 2, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 185, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 185, 205],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 147, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 1, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 147, 163, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 207],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 132, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 165, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 167, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 193, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 193, 209],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 195, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 195, 211],
]

def full1464Chunk_7 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 213],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 135, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 136, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 199, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 199, 215],
  [118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 137, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 1, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 151, 1, 16, 3, 1, 10, 4, 2, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15, 2, 154, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15],
  [174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 201, 1, 3, 9, 2, 4, 15],
  [174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 201, 217],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 219],
  [4, 7, 2, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 221],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 111, 1, 16, 13, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 111, 1, 16, 13, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 111, 1, 16, 13, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 1, 90, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 175, 2, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 175, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 177, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 177, 203, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 177, 203, 223],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 14, 15, 2, 124, 116, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 123, 1, 16, 13, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 1, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 1, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 141, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 143, 157, 179, 1, 8, 3],
  [4, 7, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 161, 2, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 116, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 1, 1, 1, 8, 3],
]

def full1464Chunk_8 : List (List Nat) := [
  [4, 7, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 161, 181, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183, 2, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 185, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 2, 96, 82, 83, 105, 133, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 187, 1, 8, 3],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 2, 96, 82, 83, 105, 133, 145, 1, 16, 13],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 119, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 225],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 140, 132, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 142, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 2, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 144, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 167, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 1, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 167, 189, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 169, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 227],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 169, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 169, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 132, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 169, 191, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 195, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 213, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 213, 229],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 2, 96, 82, 83, 105, 171, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 231],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 2, 96, 82, 83, 105, 171, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 2, 96, 82, 83, 105, 171, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 132, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 2, 96, 82, 83, 105, 171, 197, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 199, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 1, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 151, 1, 16, 13],
  [16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 153, 1, 16, 13],
]

def full1464Chunk_9 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 1, 202, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 173],
  [174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 201, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 219, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15, 2, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 221],
  [4, 7, 2, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 221, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 111, 1, 16, 13, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 136, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 111, 1, 16, 13, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 136, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 111, 1, 16, 13, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 1, 1, 1, 1, 14, 15, 2, 114, 102, 90, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 111, 1, 16, 13, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 102, 90, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 177, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 14, 15, 2, 112, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 175, 2, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 175, 1, 16, 3, 1, 10, 4, 2, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 177, 203, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 161, 2, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 14, 15, 2, 124, 116, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 1, 1, 1, 8, 3],
  [118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 131, 139, 155, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 1, 184, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 1, 90, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 185, 2, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183, 235],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 185, 205, 1, 8, 3],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 147, 163, 1, 16, 13],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 119, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 225, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 119, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 225, 237],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 207, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 158, 144, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15],
]

def full1464Chunk_10 : List (List Nat) := [
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 165, 1, 16, 13],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 167, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 239],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 125, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 243],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 125, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 1, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 141, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 169, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 140, 132, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 169, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 142, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 2, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 169, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 144, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 193, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 245],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 193, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 193, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 132, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 193, 209, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 195, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 1, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 195, 211, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 213, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 2, 96, 82, 83, 105, 171, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 140, 132, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 2, 96, 82, 83, 105, 171, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 142, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 2, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 2, 96, 82, 83, 105, 171, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 144, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 199, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 1, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 199, 215, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 1, 202, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 173],
  [174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 201, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15],
  [174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 201, 217, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 219, 2, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 219, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127],
]

def full1464Chunk_11 : List (List Nat) := [
  [234, 220, 221, 247],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 1, 222, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 173, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15, 2, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 221, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 221, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 111, 1, 16, 13, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 249],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 175, 2, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 14, 15, 2, 112, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 175, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 175, 1, 16, 3, 1, 10, 4, 2, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 14, 15, 2, 112, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 175, 1, 16, 3, 1, 10, 4, 2, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 177, 203, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 14, 15, 2, 112, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 177, 203, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 177, 203, 223, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 123, 1, 16, 13, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 251],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 123, 1, 16, 13, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 1, 202, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 173],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 123, 1, 16, 13, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 1, 184, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 14, 15, 2, 156, 140, 132, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117],
  [16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 143, 157, 179, 1, 16, 13],
  [4, 7, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 161, 181, 1, 16, 13],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 167, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 1, 184, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 1, 1, 1, 1, 14, 15, 2, 114, 102, 90, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 102, 90, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 177, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 184, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 2, 96, 82, 83, 105, 133, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 187, 1, 16, 13],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 119, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 225, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 207, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 141, 255],
]

def full1464Chunk_12 : List (List Nat) := [
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 186, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 1, 116, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183, 1, 3, 9, 2, 4, 15],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 167, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 239, 1, 3, 9, 2, 4, 15],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 167, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 239, 257],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 167, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 241, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 167, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 241, 259],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 167, 189, 1, 16, 13],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 125, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 243, 1, 3, 9, 2, 4, 15],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 125, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 243, 261],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 169, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 227, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 169, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 158, 144, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 169, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 169, 191, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 193, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 140, 132, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 193, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 142, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 2, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 193, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 144, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 195, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 263],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 213, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 1, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 213, 229, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 135, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 267],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 135, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 1, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 141, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 2, 96, 82, 83, 105, 171, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 231, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 2, 96, 82, 83, 105, 171, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 158, 144, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 2, 96, 82, 83, 105, 171, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 2, 96, 82, 83, 105, 171, 197, 1, 16, 13],
]

def full1464Chunk_13 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 199, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 269],
  [118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 137, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 273],
  [118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 137, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 1, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 141, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 135, 2, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 202, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 173],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 135, 1, 16, 3, 1, 10, 4, 2, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 202, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 173],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 1, 220, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 173, 2, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 219, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 219, 1, 234, 220, 221, 275],
  [4, 7, 2, 234, 220, 221, 277],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 1, 222, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 173, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15, 2, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 221, 2, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15, 2, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 221, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127],
  [4, 7, 2, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 221, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 111, 1, 16, 13, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 249, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 111, 1, 16, 13, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 249, 279],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 111, 1, 16, 13, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 281],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 111, 1, 16, 13, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 1, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 141, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 123, 1, 16, 13, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 253, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 123, 1, 16, 13, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 253, 283],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 123, 1, 16, 13, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 1, 220, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 173, 2, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 123, 1, 16, 13, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 1, 222, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 173, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 14, 15, 2, 156, 140, 132, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 14, 15, 2, 180, 158, 144, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 195, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 1, 184, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 199, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 1, 184, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
]

def full1464Chunk_14 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 177, 203, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 184, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 185, 2, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183, 235, 2, 184, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 185, 2, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183, 235, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 185, 205, 1, 16, 13],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 147, 163, 1, 16, 13, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 1, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 119, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 225, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 1, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 119, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 225, 237, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 207, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 141, 255, 1, 3, 9, 2, 4, 15],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 207, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 141, 255, 285],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 207, 1, 16, 13],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183, 2, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 165, 1, 16, 13, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 165, 1, 16, 13, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 132, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 167, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 239, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 167, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 241, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 14, 15, 2, 112, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 167, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 241, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 167, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 241, 259, 1, 3, 9, 2, 4, 15],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 167, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 241, 259, 289],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 125, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 243, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 169, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 227, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 141, 291],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 169, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 186, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 1, 116, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 169, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 193, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 245, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 193, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 158, 144, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 193, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183],
]

def full1464Chunk_15 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 193, 209, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 195, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 263, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 195, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 263, 293],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 195, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 265, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 195, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 265, 295],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 195, 211, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 213, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 297],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 135, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 267, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 135, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 267, 301],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 135, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 1, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 141, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 170, 106, 84, 81, 95, 1, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 2, 96, 82, 83, 105, 171, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 231, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 141, 303],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 2, 96, 82, 83, 105, 171, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 186, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 1, 116, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 2, 96, 82, 83, 105, 171, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 199, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 269, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 199, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 269, 305],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 199, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 271, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 199, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 271, 307],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 199, 215, 1, 16, 13],
  [118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 137, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 273, 1, 3, 9, 2, 4, 15],
  [118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 137, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 273, 309],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 2, 96, 82, 83, 105, 171, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 142, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 2, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 1, 1, 1, 14, 15, 2, 138, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 1, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 151, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 311],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 1, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 151, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 1, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 141, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 153, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 313],
  [16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 153, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 1, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 141, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
]

def full1464Chunk_16 : List (List Nat) := [
  [174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 201, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 315],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 175, 2, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 202, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 173],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 175, 1, 16, 3, 1, 10, 4, 2, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 202, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 173],
  [174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 201, 217, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 219, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 136, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 219, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 136, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 221, 1, 248, 222, 219, 233],
  [234, 220, 221, 247, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 219, 1, 3, 9, 2, 4, 15, 2, 234, 220, 221, 277],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 1, 222, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 173, 1, 16, 3, 1, 10, 4, 2, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 135, 2, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 222, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 173, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15, 2, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 221, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 135, 1, 16, 3, 1, 10, 4, 2, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 222, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 173, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 111, 1, 16, 13, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 281, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 111, 1, 16, 13, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 281, 317],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 177, 203, 223, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 123, 1, 16, 13, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 251, 2, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 123, 1, 16, 13, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 251, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 123, 1, 16, 13, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 253, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 14, 15, 2, 112, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 123, 1, 16, 13, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 253, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 123, 1, 16, 13, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 253, 283, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 123, 1, 16, 13, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 253, 283, 319],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 123, 1, 16, 13, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 1, 222, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 173, 1, 16, 3, 1, 10, 4, 2, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 169, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 14, 15, 2, 156, 140, 132, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 2, 96, 82, 83, 105, 171, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 14, 15, 2, 156, 140, 132, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117],
]

def full1464Chunk_17 : List (List Nat) := [
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 14, 15, 2, 180, 158, 144, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 213, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 1, 184, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183, 1, 236, 184, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 1, 186, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 1, 116, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 185, 2, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183, 235, 1, 16, 3, 1, 10, 4, 2, 184, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 185, 205, 1, 16, 13, 2, 2, 2, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 62, 56, 50, 42, 81, 95, 107, 2, 96, 82, 83, 105, 133, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 187, 1, 16, 13, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 1, 116, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 207, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 141, 255, 2, 142, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 2, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 207, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 141, 255, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 207, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 287, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 207, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 287, 321],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183, 2, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 14, 15, 2, 124, 116, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183, 2, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 116, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 1, 90, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 165, 1, 16, 13, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 14, 15, 2, 156, 140, 132, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 165, 1, 16, 13, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 140, 132, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 165, 1, 16, 13, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 142, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 2, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 2, 96, 82, 83, 105, 149, 165, 1, 16, 13, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 144, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 167, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 239, 2, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183, 323],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 167, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 239, 257, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 167, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 241, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 184, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 167, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 241, 259, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 167, 189, 1, 16, 13, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 1, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 125, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 243, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 1, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 62, 56, 50, 42, 81, 95, 121, 125, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 243, 261, 1, 8, 3],
]

def full1464Chunk_18 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 169, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 227, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 141, 291, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 169, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 227, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 141, 291, 325],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 169, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 227, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 169, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183, 2, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 169, 191, 1, 16, 13, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 169, 191, 1, 16, 13, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 132, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 193, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 245, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 141, 329],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 193, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 186, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 1, 116, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 193, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 195, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 263, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 195, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 265, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 14, 15, 2, 112, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 195, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 265, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 195, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 265, 295, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 195, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 265, 295, 331],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 213, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 297, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 213, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 297, 333],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 213, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 299, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 213, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 299, 335],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 213, 229, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 135, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 267, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 97, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 193, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 142, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 2, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 1, 1, 1, 14, 15, 2, 136, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 2, 96, 82, 83, 105, 171, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 231, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 141, 303, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 2, 96, 82, 83, 105, 171, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 231, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 141, 303, 337],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 2, 96, 82, 83, 105, 171, 2, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 231, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 2, 96, 82, 83, 105, 171, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 160, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 183, 2, 58, 48, 41, 1, 50, 42, 53, 1, 1, 1, 1, 8, 3],
]

def full1464Chunk_19 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 2, 96, 82, 83, 105, 171, 197, 1, 16, 13, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 2, 96, 82, 83, 105, 171, 197, 1, 16, 13, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 132, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 199, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 159, 269, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 199, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 271, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 14, 15, 2, 112, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 199, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 271, 2, 78, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 98, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 199, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 271, 307, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 199, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 77, 271, 307, 341],
  [118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 137, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 273, 2, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 1, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 151, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 311, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 1, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 151, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 311, 343],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 1, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 151, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 1, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 141, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 172, 106, 84, 81, 95, 1, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 153, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 313, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 153, 1, 16, 13, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 313, 345],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 2, 96, 82, 83, 105, 171, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 1, 142, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 2, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 1, 1, 1, 14, 15, 2, 154, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15],
  [174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 201, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 315, 1, 3, 9, 2, 4, 15],
  [174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 201, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 315, 347],
  [174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 201, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 349],
  [174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 201, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 1, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 16, 3, 1, 10, 4, 2, 56, 50, 42, 109, 141, 2, 110, 41, 49, 55, 1, 3, 9, 2, 4, 15, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 201, 217, 1, 16, 13, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 219, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 2, 96, 82, 83, 105, 351],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 175, 2, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 220, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 173, 2, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 115, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 54, 41, 49, 2, 42, 47, 57, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 127, 175, 1, 16, 3, 1, 10, 4, 2, 128, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 220, 58, 48, 41, 1, 50, 42, 53, 1, 74, 54, 41, 49, 1, 56, 50, 42, 65, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 118, 94, 66, 41, 49, 55, 1, 62, 56, 50, 42, 81, 1, 96, 82, 83, 105, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 173, 2, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 41, 49, 55, 61, 1, 14, 15, 2, 62, 56, 50, 42, 81, 95, 129, 1, 3, 9, 2, 4, 15, 2, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 221, 1, 248, 222, 219, 233],
  [4, 7, 2, 174, 130, 96, 82, 41, 49, 55, 61, 1, 16, 13, 2, 62, 56, 50, 42, 83, 1, 106, 84, 81, 95, 2, 82, 41, 49, 55, 61, 2, 56, 50, 42, 65, 93, 117, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 66, 41, 49, 55, 2, 50, 42, 53, 73, 2, 54, 41, 49, 2, 42, 47, 57, 221, 1, 3, 9, 2, 4, 15, 2, 248, 222, 219, 233],
]

def full1464Chunk : Fin 20 → List (List Nat)
  | ⟨0, _⟩ => full1464Chunk_0
  | ⟨1, _⟩ => full1464Chunk_1
  | ⟨2, _⟩ => full1464Chunk_2
  | ⟨3, _⟩ => full1464Chunk_3
  | ⟨4, _⟩ => full1464Chunk_4
  | ⟨5, _⟩ => full1464Chunk_5
  | ⟨6, _⟩ => full1464Chunk_6
  | ⟨7, _⟩ => full1464Chunk_7
  | ⟨8, _⟩ => full1464Chunk_8
  | ⟨9, _⟩ => full1464Chunk_9
  | ⟨10, _⟩ => full1464Chunk_10
  | ⟨11, _⟩ => full1464Chunk_11
  | ⟨12, _⟩ => full1464Chunk_12
  | ⟨13, _⟩ => full1464Chunk_13
  | ⟨14, _⟩ => full1464Chunk_14
  | ⟨15, _⟩ => full1464Chunk_15
  | ⟨16, _⟩ => full1464Chunk_16
  | ⟨17, _⟩ => full1464Chunk_17
  | ⟨18, _⟩ => full1464Chunk_18
  | ⟨19, _⟩ => full1464Chunk_19
  | ⟨_ + 20, h⟩ => False.elim (by omega)

def W_Full1464 (w : Word) : Prop := ∃ c : Fin 20, ∃ ns ∈ full1464Chunk c, w = decWord ns
def B_Full1464 (w : Word) : Prop := ∃ c : Fin 20, ∃ ns ∈ full1464Chunk c, w = invWord (decWord ns)

theorem Full1464_inv_iff (w : Word) : B_Full1464 w ↔ W_Full1464 (invWord w) := by
  constructor
  · rintro ⟨c, ns, hmem, rfl⟩; exact ⟨c, ns, hmem, invWord_invWord _⟩
  · rintro ⟨c, ns, hmem, h⟩; exact ⟨c, ns, hmem, by rw [← invWord_invWord w, h]⟩


def full1464Nfa4OpNat (k : Nat) : Nfa4Op :=
  if Nat.ble k 173 then
    if Nat.ble k 90 then
      if Nat.ble k 48 then
        if Nat.ble k 24 then
          if Nat.ble k 12 then
            if Nat.ble k 5 then
              if Nat.ble k 3 then
                if Nat.beq k 3 then (.mat m4_1 m4_2 m4_6 m4_8) else .id
              else
                if Nat.beq k 5 then .zero else .id
            else
              if Nat.ble k 6 then
                if Nat.beq k 6 then .full else .id
              else
                if Nat.ble k 8 then
                  if Nat.beq k 8 then (.mat m4_0 m4_0 m4_9 m4_14) else .id
                else
                  if Nat.beq k 12 then .zero else .id
          else
            if Nat.ble k 18 then
              if Nat.ble k 13 then
                if Nat.beq k 13 then (.mat m4_1 m4_2 m4_12 m4_0) else .id
              else
                if Nat.ble k 14 then
                  if Nat.beq k 14 then (.mat m4_8 m4_2 m4_4 m4_9) else .id
                else
                  if Nat.beq k 18 then .zero else .id
            else
              if Nat.ble k 20 then
                if Nat.beq k 20 then .zero else .id
              else
                if Nat.ble k 22 then
                  if Nat.beq k 22 then .zero else .id
                else
                  if Nat.beq k 24 then .zero else .id
        else
          if Nat.ble k 36 then
            if Nat.ble k 30 then
              if Nat.ble k 26 then
                if Nat.beq k 26 then .zero else .id
              else
                if Nat.ble k 28 then
                  if Nat.beq k 28 then .zero else .id
                else
                  if Nat.beq k 30 then .zero else .id
            else
              if Nat.ble k 32 then
                if Nat.beq k 32 then .zero else .id
              else
                if Nat.ble k 34 then
                  if Nat.beq k 34 then .zero else .id
                else
                  if Nat.beq k 36 then .zero else .id
          else
            if Nat.ble k 44 then
              if Nat.ble k 38 then
                if Nat.beq k 38 then .zero else .id
              else
                if Nat.ble k 40 then
                  if Nat.beq k 40 then .zero else .id
                else
                  if Nat.beq k 44 then .zero else .id
            else
              if Nat.ble k 46 then
                if Nat.beq k 46 then .zero else .id
              else
                if Nat.ble k 47 then
                  if Nat.beq k 47 then (.mat m4_4 m4_10 m4_8 m4_8) else .id
                else
                  if Nat.beq k 48 then (.mat m4_1 m4_2 m4_2 m4_8) else .id
      else
        if Nat.ble k 70 then
          if Nat.ble k 60 then
            if Nat.ble k 57 then
              if Nat.ble k 52 then
                if Nat.beq k 52 then .zero else .id
              else
                if Nat.ble k 55 then
                  if Nat.beq k 55 then (.mat m4_1 m4_2 m4_6 m4_8) else .id
                else
                  if Nat.beq k 57 then (.mat m4_14 m4_4 m4_2 m4_2) else .id
            else
              if Nat.ble k 58 then
                if Nat.beq k 58 then (.mat m4_0 m4_8 m4_12 m4_0) else .id
              else
                if Nat.ble k 59 then
                  if Nat.beq k 59 then .full else .id
                else
                  if Nat.beq k 60 then .zero else .id
          else
            if Nat.ble k 67 then
              if Nat.ble k 64 then
                if Nat.beq k 64 then .zero else .id
              else
                if Nat.ble k 66 then
                  if Nat.beq k 66 then (.mat m4_10 m4_5 m4_3 m4_8) else .id
                else
                  if Nat.beq k 67 then .full else .id
            else
              if Nat.ble k 68 then
                if Nat.beq k 68 then .zero else .id
              else
                if Nat.ble k 69 then
                  if Nat.beq k 69 then .full else .id
                else
                  if Nat.beq k 70 then .zero else .id
        else
          if Nat.ble k 78 then
            if Nat.ble k 74 then
              if Nat.ble k 72 then
                if Nat.beq k 72 then .zero else .id
              else
                if Nat.ble k 73 then
                  if Nat.beq k 73 then (.mat m4_11 m4_8 m4_2 m4_8) else .id
                else
                  if Nat.beq k 74 then (.mat m4_8 m4_14 m4_0 m4_1) else .id
            else
              if Nat.ble k 76 then
                if Nat.beq k 76 then .zero else .id
              else
                if Nat.ble k 77 then
                  if Nat.beq k 77 then (.mat m4_9 m4_11 m4_0 m4_5) else .id
                else
                  if Nat.beq k 78 then (.mat m4_0 m4_8 m4_9 m4_10) else .id
          else
            if Nat.ble k 83 then
              if Nat.ble k 80 then
                if Nat.beq k 80 then .zero else .id
              else
                if Nat.ble k 82 then
                  if Nat.beq k 82 then (.mat m4_1 m4_2 m4_4 m4_0) else .id
                else
                  if Nat.beq k 83 then (.mat m4_9 m4_2 m4_15 m4_4) else .id
            else
              if Nat.ble k 86 then
                if Nat.beq k 86 then .zero else .id
              else
                if Nat.ble k 88 then
                  if Nat.beq k 88 then .zero else .id
                else
                  if Nat.beq k 90 then (.mat m4_1 m4_15 m4_1 m4_1) else .id
    else
      if Nat.ble k 130 then
        if Nat.ble k 111 then
          if Nat.ble k 104 then
            if Nat.ble k 93 then
              if Nat.ble k 92 then
                if Nat.beq k 92 then .zero else .id
              else
                if Nat.beq k 93 then (.mat m4_1 m4_4 m4_0 m4_15) else .id
            else
              if Nat.ble k 97 then
                if Nat.beq k 97 then (.mat m4_9 m4_3 m4_13 m4_6) else .id
              else
                if Nat.ble k 100 then
                  if Nat.beq k 100 then .zero else .id
                else
                  if Nat.beq k 104 then .zero else .id
          else
            if Nat.ble k 108 then
              if Nat.ble k 106 then
                if Nat.beq k 106 then (.mat m4_11 m4_6 m4_4 m4_2) else .id
              else
                if Nat.ble k 107 then
                  if Nat.beq k 107 then .full else .id
                else
                  if Nat.beq k 108 then .zero else .id
            else
              if Nat.ble k 109 then
                if Nat.beq k 109 then (.mat m4_4 m4_1 m4_11 m4_9) else .id
              else
                if Nat.ble k 110 then
                  if Nat.beq k 110 then (.mat m4_0 m4_0 m4_8 m4_1) else .id
                else
                  if Nat.beq k 111 then (.mat m4_11 m4_2 m4_4 m4_8) else .id
        else
          if Nat.ble k 122 then
            if Nat.ble k 117 then
              if Nat.ble k 115 then
                if Nat.beq k 115 then (.mat m4_13 m4_10 m4_7 m4_13) else .id
              else
                if Nat.ble k 116 then
                  if Nat.beq k 116 then (.mat m4_0 m4_9 m4_12 m4_4) else .id
                else
                  if Nat.beq k 117 then (.mat m4_7 m4_8 m4_1 m4_7) else .id
            else
              if Nat.ble k 120 then
                if Nat.beq k 120 then .zero else .id
              else
                if Nat.ble k 121 then
                  if Nat.beq k 121 then .full else .id
                else
                  if Nat.beq k 122 then .zero else .id
          else
            if Nat.ble k 127 then
              if Nat.ble k 123 then
                if Nat.beq k 123 then (.mat m4_12 m4_2 m4_4 m4_2) else .id
              else
                if Nat.ble k 126 then
                  if Nat.beq k 126 then .zero else .id
                else
                  if Nat.beq k 127 then (.mat m4_10 m4_6 m4_15 m4_1) else .id
            else
              if Nat.ble k 128 then
                if Nat.beq k 128 then (.mat m4_8 m4_0 m4_11 m4_10) else .id
              else
                if Nat.ble k 129 then
                  if Nat.beq k 129 then (.mat m4_0 m4_2 m4_12 m4_6) else .id
                else
                  if Nat.beq k 130 then (.mat m4_10 m4_4 m4_2 m4_8) else .id
      else
        if Nat.ble k 152 then
          if Nat.ble k 141 then
            if Nat.ble k 136 then
              if Nat.ble k 134 then
                if Nat.beq k 134 then .zero else .id
              else
                if Nat.ble k 135 then
                  if Nat.beq k 135 then (.mat m4_0 m4_10 m4_9 m4_9) else .id
                else
                  if Nat.beq k 136 then (.mat m4_0 m4_3 m4_9 m4_1) else .id
            else
              if Nat.ble k 137 then
                if Nat.beq k 137 then (.mat m4_4 m4_9 m4_4 m4_15) else .id
              else
                if Nat.ble k 138 then
                  if Nat.beq k 138 then (.mat m4_8 m4_2 m4_4 m4_8) else .id
                else
                  if Nat.beq k 141 then (.mat m4_8 m4_4 m4_0 m4_6) else .id
          else
            if Nat.ble k 148 then
              if Nat.ble k 142 then
                if Nat.beq k 142 then (.mat m4_6 m4_15 m4_2 m4_4) else .id
              else
                if Nat.ble k 146 then
                  if Nat.beq k 146 then .zero else .id
                else
                  if Nat.beq k 148 then .zero else .id
            else
              if Nat.ble k 150 then
                if Nat.beq k 150 then .zero else .id
              else
                if Nat.ble k 151 then
                  if Nat.beq k 151 then .full else .id
                else
                  if Nat.beq k 152 then .zero else .id
        else
          if Nat.ble k 162 then
            if Nat.ble k 155 then
              if Nat.ble k 153 then
                if Nat.beq k 153 then (.mat m4_1 m4_9 m4_10 m4_8) else .id
              else
                if Nat.ble k 154 then
                  if Nat.beq k 154 then (.mat m4_8 m4_2 m4_4 m4_8) else .id
                else
                  if Nat.beq k 155 then (.mat m4_11 m4_15 m4_15 m4_15) else .id
            else
              if Nat.ble k 156 then
                if Nat.beq k 156 then (.mat m4_1 m4_8 m4_4 m4_1) else .id
              else
                if Nat.ble k 157 then
                  if Nat.beq k 157 then (.mat m4_3 m4_15 m4_15 m4_15) else .id
                else
                  if Nat.beq k 162 then .zero else .id
          else
            if Nat.ble k 168 then
              if Nat.ble k 164 then
                if Nat.beq k 164 then .zero else .id
              else
                if Nat.ble k 166 then
                  if Nat.beq k 166 then .zero else .id
                else
                  if Nat.beq k 168 then .zero else .id
            else
              if Nat.ble k 170 then
                if Nat.beq k 170 then (.mat m4_0 m4_12 m4_9 m4_8) else .id
              else
                if Nat.ble k 172 then
                  if Nat.beq k 172 then (.mat m4_4 m4_4 m4_6 m4_4) else .id
                else
                  if Nat.beq k 173 then (.mat m4_2 m4_8 m4_9 m4_11) else .id
  else
    if Nat.ble k 260 then
      if Nat.ble k 214 then
        if Nat.ble k 194 then
          if Nat.ble k 180 then
            if Nat.ble k 177 then
              if Nat.ble k 176 then
                if Nat.beq k 176 then .zero else .id
              else
                if Nat.beq k 177 then .full else .id
            else
              if Nat.ble k 178 then
                if Nat.beq k 178 then .zero else .id
              else
                if Nat.ble k 179 then
                  if Nat.beq k 179 then (.mat m4_8 m4_2 m4_4 m4_8) else .id
                else
                  if Nat.beq k 180 then (.mat m4_1 m4_15 m4_15 m4_1) else .id
          else
            if Nat.ble k 188 then
              if Nat.ble k 182 then
                if Nat.beq k 182 then .zero else .id
              else
                if Nat.ble k 185 then
                  if Nat.beq k 185 then (.mat m4_9 m4_2 m4_4 m4_0) else .id
                else
                  if Nat.beq k 188 then .zero else .id
            else
              if Nat.ble k 190 then
                if Nat.beq k 190 then .zero else .id
              else
                if Nat.ble k 192 then
                  if Nat.beq k 192 then .zero else .id
                else
                  if Nat.beq k 194 then .zero else .id
        else
          if Nat.ble k 204 then
            if Nat.ble k 198 then
              if Nat.ble k 195 then
                if Nat.beq k 195 then .full else .id
              else
                if Nat.ble k 196 then
                  if Nat.beq k 196 then .zero else .id
                else
                  if Nat.beq k 198 then .zero else .id
            else
              if Nat.ble k 200 then
                if Nat.beq k 200 then .zero else .id
              else
                if Nat.ble k 201 then
                  if Nat.beq k 201 then (.mat m4_15 m4_8 m4_8 m4_15) else .id
                else
                  if Nat.beq k 204 then .zero else .id
          else
            if Nat.ble k 208 then
              if Nat.ble k 205 then
                if Nat.beq k 205 then .full else .id
              else
                if Nat.ble k 206 then
                  if Nat.beq k 206 then .zero else .id
                else
                  if Nat.beq k 208 then .zero else .id
            else
              if Nat.ble k 210 then
                if Nat.beq k 210 then .zero else .id
              else
                if Nat.ble k 212 then
                  if Nat.beq k 212 then .zero else .id
                else
                  if Nat.beq k 214 then .zero else .id
      else
        if Nat.ble k 240 then
          if Nat.ble k 224 then
            if Nat.ble k 218 then
              if Nat.ble k 216 then
                if Nat.beq k 216 then .zero else .id
              else
                if Nat.ble k 217 then
                  if Nat.beq k 217 then .full else .id
                else
                  if Nat.beq k 218 then .zero else .id
            else
              if Nat.ble k 219 then
                if Nat.beq k 219 then (.mat m4_4 m4_11 m4_11 m4_15) else .id
              else
                if Nat.ble k 221 then
                  if Nat.beq k 221 then (.mat m4_2 m4_9 m4_11 m4_2) else .id
                else
                  if Nat.beq k 224 then .zero else .id
          else
            if Nat.ble k 230 then
              if Nat.ble k 226 then
                if Nat.beq k 226 then .zero else .id
              else
                if Nat.ble k 228 then
                  if Nat.beq k 228 then .zero else .id
                else
                  if Nat.beq k 230 then .zero else .id
            else
              if Nat.ble k 232 then
                if Nat.beq k 232 then .zero else .id
              else
                if Nat.ble k 238 then
                  if Nat.beq k 238 then .zero else .id
                else
                  if Nat.beq k 240 then .zero else .id
        else
          if Nat.ble k 250 then
            if Nat.ble k 244 then
              if Nat.ble k 241 then
                if Nat.beq k 241 then .full else .id
              else
                if Nat.ble k 242 then
                  if Nat.beq k 242 then .zero else .id
                else
                  if Nat.beq k 244 then .zero else .id
            else
              if Nat.ble k 246 then
                if Nat.beq k 246 then .zero else .id
              else
                if Nat.ble k 247 then
                  if Nat.beq k 247 then (.mat m4_9 m4_9 m4_15 m4_9) else .id
                else
                  if Nat.beq k 250 then .zero else .id
          else
            if Nat.ble k 254 then
              if Nat.ble k 252 then
                if Nat.beq k 252 then .zero else .id
              else
                if Nat.ble k 253 then
                  if Nat.beq k 253 then .full else .id
                else
                  if Nat.beq k 254 then .zero else .id
            else
              if Nat.ble k 256 then
                if Nat.beq k 256 then .zero else .id
              else
                if Nat.ble k 258 then
                  if Nat.beq k 258 then .zero else .id
                else
                  if Nat.beq k 260 then .zero else .id
    else
      if Nat.ble k 300 then
        if Nat.ble k 276 then
          if Nat.ble k 268 then
            if Nat.ble k 264 then
              if Nat.ble k 262 then
                if Nat.beq k 262 then .zero else .id
              else
                if Nat.beq k 264 then .zero else .id
            else
              if Nat.ble k 265 then
                if Nat.beq k 265 then .full else .id
              else
                if Nat.ble k 266 then
                  if Nat.beq k 266 then .zero else .id
                else
                  if Nat.beq k 268 then .zero else .id
          else
            if Nat.ble k 272 then
              if Nat.ble k 270 then
                if Nat.beq k 270 then .zero else .id
              else
                if Nat.ble k 271 then
                  if Nat.beq k 271 then .full else .id
                else
                  if Nat.beq k 272 then .zero else .id
            else
              if Nat.ble k 273 then
                if Nat.beq k 273 then .full else .id
              else
                if Nat.ble k 274 then
                  if Nat.beq k 274 then .zero else .id
                else
                  if Nat.beq k 276 then .zero else .id
        else
          if Nat.ble k 288 then
            if Nat.ble k 282 then
              if Nat.ble k 278 then
                if Nat.beq k 278 then .zero else .id
              else
                if Nat.ble k 280 then
                  if Nat.beq k 280 then .zero else .id
                else
                  if Nat.beq k 282 then .zero else .id
            else
              if Nat.ble k 284 then
                if Nat.beq k 284 then .zero else .id
              else
                if Nat.ble k 286 then
                  if Nat.beq k 286 then .zero else .id
                else
                  if Nat.beq k 288 then .zero else .id
          else
            if Nat.ble k 294 then
              if Nat.ble k 290 then
                if Nat.beq k 290 then .zero else .id
              else
                if Nat.ble k 292 then
                  if Nat.beq k 292 then .zero else .id
                else
                  if Nat.beq k 294 then .zero else .id
            else
              if Nat.ble k 296 then
                if Nat.beq k 296 then .zero else .id
              else
                if Nat.ble k 298 then
                  if Nat.beq k 298 then .zero else .id
                else
                  if Nat.beq k 300 then .zero else .id
      else
        if Nat.ble k 324 then
          if Nat.ble k 312 then
            if Nat.ble k 306 then
              if Nat.ble k 302 then
                if Nat.beq k 302 then .zero else .id
              else
                if Nat.ble k 304 then
                  if Nat.beq k 304 then .zero else .id
                else
                  if Nat.beq k 306 then .zero else .id
            else
              if Nat.ble k 308 then
                if Nat.beq k 308 then .zero else .id
              else
                if Nat.ble k 310 then
                  if Nat.beq k 310 then .zero else .id
                else
                  if Nat.beq k 312 then .zero else .id
          else
            if Nat.ble k 318 then
              if Nat.ble k 314 then
                if Nat.beq k 314 then .zero else .id
              else
                if Nat.ble k 316 then
                  if Nat.beq k 316 then .zero else .id
                else
                  if Nat.beq k 318 then .zero else .id
            else
              if Nat.ble k 320 then
                if Nat.beq k 320 then .zero else .id
              else
                if Nat.ble k 322 then
                  if Nat.beq k 322 then .zero else .id
                else
                  if Nat.beq k 324 then .zero else .id
        else
          if Nat.ble k 338 then
            if Nat.ble k 332 then
              if Nat.ble k 326 then
                if Nat.beq k 326 then .zero else .id
              else
                if Nat.ble k 330 then
                  if Nat.beq k 330 then .zero else .id
                else
                  if Nat.beq k 332 then .zero else .id
            else
              if Nat.ble k 334 then
                if Nat.beq k 334 then .zero else .id
              else
                if Nat.ble k 336 then
                  if Nat.beq k 336 then .zero else .id
                else
                  if Nat.beq k 338 then .zero else .id
          else
            if Nat.ble k 346 then
              if Nat.ble k 342 then
                if Nat.beq k 342 then .zero else .id
              else
                if Nat.ble k 344 then
                  if Nat.beq k 344 then .zero else .id
                else
                  if Nat.beq k 346 then .zero else .id
            else
              if Nat.ble k 348 then
                if Nat.beq k 348 then .zero else .id
              else
                if Nat.ble k 350 then
                  if Nat.beq k 350 then .zero else .id
                else
                  if Nat.beq k 352 then .zero else .id

def full1464NFA4 : PromiseSafeNFA 4 := nfa4OfOp (fun l => full1464Nfa4OpNat (encLetter l))

def checkFull1464WordNat53 (ns : List Nat) : Bool :=
  checkPdNatWord ns &&
  intNeZero (evalMat3Nat full1464MatOpNat ns) &&
  intEqZero (evalMat3Nat full1464MatOpNat (invWordNat ns)) &&
  evalNfa4Nat full1464Nfa4OpNat ns &&
  !(evalNfa4Nat full1464Nfa4OpNat (invWordNat ns))

section
set_option maxRecDepth 8192
private theorem full1464Chunk53_0_ok : full1464Chunk_0.all checkFull1464WordNat53 = true := by rfl
private theorem full1464Chunk53_1_ok : full1464Chunk_1.all checkFull1464WordNat53 = true := by rfl
private theorem full1464Chunk53_2_ok : full1464Chunk_2.all checkFull1464WordNat53 = true := by rfl
private theorem full1464Chunk53_3_ok : full1464Chunk_3.all checkFull1464WordNat53 = true := by rfl
private theorem full1464Chunk53_4_ok : full1464Chunk_4.all checkFull1464WordNat53 = true := by rfl
private theorem full1464Chunk53_5_ok : full1464Chunk_5.all checkFull1464WordNat53 = true := by rfl
private theorem full1464Chunk53_6_ok : full1464Chunk_6.all checkFull1464WordNat53 = true := by rfl
private theorem full1464Chunk53_7_ok : full1464Chunk_7.all checkFull1464WordNat53 = true := by rfl
private theorem full1464Chunk53_8_ok : full1464Chunk_8.all checkFull1464WordNat53 = true := by rfl
private theorem full1464Chunk53_9_ok : full1464Chunk_9.all checkFull1464WordNat53 = true := by rfl
private theorem full1464Chunk53_10_ok : full1464Chunk_10.all checkFull1464WordNat53 = true := by rfl
private theorem full1464Chunk53_11_ok : full1464Chunk_11.all checkFull1464WordNat53 = true := by rfl
private theorem full1464Chunk53_12_ok : full1464Chunk_12.all checkFull1464WordNat53 = true := by rfl
private theorem full1464Chunk53_13_ok : full1464Chunk_13.all checkFull1464WordNat53 = true := by rfl
private theorem full1464Chunk53_14_ok : full1464Chunk_14.all checkFull1464WordNat53 = true := by rfl
private theorem full1464Chunk53_15_ok : full1464Chunk_15.all checkFull1464WordNat53 = true := by rfl
private theorem full1464Chunk53_16_ok : full1464Chunk_16.all checkFull1464WordNat53 = true := by rfl
private theorem full1464Chunk53_17_ok : full1464Chunk_17.all checkFull1464WordNat53 = true := by rfl
private theorem full1464Chunk53_18_ok : full1464Chunk_18.all checkFull1464WordNat53 = true := by rfl
private theorem full1464Chunk53_19_ok : full1464Chunk_19.all checkFull1464WordNat53 = true := by rfl

private theorem full1464Chunk53_all_ok : ∀ c : Fin 20, (full1464Chunk c).all checkFull1464WordNat53 = true
  | ⟨0, _⟩ => full1464Chunk53_0_ok
  | ⟨1, _⟩ => full1464Chunk53_1_ok
  | ⟨2, _⟩ => full1464Chunk53_2_ok
  | ⟨3, _⟩ => full1464Chunk53_3_ok
  | ⟨4, _⟩ => full1464Chunk53_4_ok
  | ⟨5, _⟩ => full1464Chunk53_5_ok
  | ⟨6, _⟩ => full1464Chunk53_6_ok
  | ⟨7, _⟩ => full1464Chunk53_7_ok
  | ⟨8, _⟩ => full1464Chunk53_8_ok
  | ⟨9, _⟩ => full1464Chunk53_9_ok
  | ⟨10, _⟩ => full1464Chunk53_10_ok
  | ⟨11, _⟩ => full1464Chunk53_11_ok
  | ⟨12, _⟩ => full1464Chunk53_12_ok
  | ⟨13, _⟩ => full1464Chunk53_13_ok
  | ⟨14, _⟩ => full1464Chunk53_14_ok
  | ⟨15, _⟩ => full1464Chunk53_15_ok
  | ⟨16, _⟩ => full1464Chunk53_16_ok
  | ⟨17, _⟩ => full1464Chunk53_17_ok
  | ⟨18, _⟩ => full1464Chunk53_18_ok
  | ⟨19, _⟩ => full1464Chunk53_19_ok
  | ⟨_ + 20, h⟩ => False.elim (by omega)

private theorem h7_W_in_Full1464 : ∀ i : Fin 7, W_Full1464 (h7U i ++ h7V i)
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, full1464Chunk_0[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨1, by decide⟩, full1464Chunk_1[15]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨2, by decide⟩, full1464Chunk_2[7]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨3, _⟩ => ⟨⟨2, by decide⟩, full1464Chunk_2[16]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨4, _⟩ => ⟨⟨3, by decide⟩, full1464Chunk_3[6]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨5, _⟩ => ⟨⟨16, by decide⟩, full1464Chunk_16[7]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨6, _⟩ => ⟨⟨16, by decide⟩, full1464Chunk_16[10]'(by decide), List.getElem_mem (by decide), by rfl⟩

private theorem h7_B_in_Full1464 : ∀ i j : Fin 7, H7Edge i j → B_Full1464 (h7U i ++ h7V j) := by
  intro i j h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨0, by decide⟩, full1464Chunk_0[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨1, by decide⟩, full1464Chunk_1[21]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨0, by decide⟩, full1464Chunk_0[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨9, by decide⟩, full1464Chunk_9[4]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨3, by decide⟩, full1464Chunk_3[6]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨0, by decide⟩, full1464Chunk_0[19]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨1, by decide⟩, full1464Chunk_1[15]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨0, by decide⟩, full1464Chunk_0[19]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨2, by decide⟩, full1464Chunk_2[7]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨2, by decide⟩, full1464Chunk_2[7]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨19, by decide⟩, full1464Chunk_19[23]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨5, by decide⟩, full1464Chunk_5[16]'(by decide), List.getElem_mem (by decide), by rfl⟩
end

/-- `[机证]` HISTORIC CROWN JEWEL — EXACT TIGHT `r_K(Full_1464) = 3 < 4 = r_+(Full_1464) = r_NFA(Full_1464)`
    ON THE ENTIRE UNFILTERED 1,464-STEP FIFO TRACE OF 32-CELL CLOSED UTLC `utNestLK4D5E1` (`499` pos + `499` neg = `998` words)!
    Simultaneously proves BOTH exact lower AND exact upper bounds over EVERY `[OrderedFieldK K]`:
      * `r_K = 3` (`3 <= r_K` via `K_3`, `r_K <= 3` via 90-matrix `Z^(3x3)` WFA `full1464Rep3 K`),
      * `r_+ = 4` (`4 <= r_+` via 4-critical `H_7`, `r_+ <= 4` via compiled `nfaToNonNeg K full1464NFA4`),
      * `r_NFA = 4` (`4 <= r_NFA` via 4-critical `H_7`, `r_NFA <= 4` via explicit 4-state `full1464NFA4`
        with `52` custom + `16` full + `120` zero + `160` identity letters)! -/
theorem theorem_Full1464_exact_rK_3_vs_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utNestLK4D5E1.isClosed 0 = true ∧
    (∀ w, B_Full1464 w ↔ W_Full1464 (invWord w)) ∧
    (∀ w, W_Full1464 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Full1464 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Full1464 B_Full1464) ∧
    SignedPromiseCertifies (full1464Rep3 K) W_Full1464 B_Full1464 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_Full1464 B_Full1464) ∧
    NonNegPromiseCertifies (nfaToNonNeg K full1464NFA4) W_Full1464 B_Full1464 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_Full1464 B_Full1464) ∧
    NFAPromiseCertifies full1464NFA4 W_Full1464 B_Full1464 := by
  have hlb := theorem_H7_universal_lower_bounds K W_Full1464 B_Full1464 h7U h7V h7_W_in_Full1464 h7_B_in_Full1464
  have hnfa : NFAPromiseCertifies full1464NFA4 W_Full1464 B_Full1464 := by
    constructor
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := List.all_eq_true.mp (full1464Chunk53_all_ok c) ns hmem
      simp only [checkFull1464WordNat53, Bool.and_eq_true] at hc
      have hpd := pd_of_checkPdNatWord hc.1.1.1.1
      exact (evalNfa4Nat_iff full1464Nfa4OpNat ns hpd.1).mp hc.1.2
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := List.all_eq_true.mp (full1464Chunk53_all_ok c) ns hmem
      simp only [checkFull1464WordNat53, Bool.and_eq_true, Bool.not_eq_true'] at hc
      have hpd := pd_of_checkPdNatWord hc.1.1.1.1
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff full1464Nfa4OpNat (invWordNat ns) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2] at ht; cases ht
  refine ⟨utNestLK4D5E1_isClosed, Full1464_inv_iff, ?_, ?_, hlb.1, ?_, hlb.2.1,
    theorem_nfa_compiles_to_nonneg K full1464NFA4 W_Full1464 B_Full1464 hnfa, hlb.2.2, hnfa⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := List.all_eq_true.mp (full1464Chunk53_all_ok c) ns hmem
    simp only [checkFull1464WordNat53, Bool.and_eq_true] at hc
    have hpd := pd_of_checkPdNatWord hc.1.1.1.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := List.all_eq_true.mp (full1464Chunk53_all_ok c) ns hmem
    simp only [checkFull1464WordNat53, Bool.and_eq_true] at hc
    have hpd := pd_of_checkPdNatWord hc.1.1.1.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩
  · constructor
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := List.all_eq_true.mp (full1464Chunk53_all_ok c) ns hmem
      simp only [checkFull1464WordNat53, Bool.and_eq_true] at hc
      have hpd := pd_of_checkPdNatWord hc.1.1.1.1
      unfold full1464Rep3 full1464MatOp
      rw [intMat3Rep_eval_decWord K full1464MatOpNat ns hpd.1]
      exact OrderedFieldK.intCast_ne_zero_of_ne_zero (intNeZero_true hc.1.1.1.2)
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := List.all_eq_true.mp (full1464Chunk53_all_ok c) ns hmem
      simp only [checkFull1464WordNat53, Bool.and_eq_true] at hc
      have hpd := pd_of_checkPdNatWord hc.1.1.1.1
      unfold full1464Rep3 full1464MatOp
      rw [← decWord_invWordNat hpd.1,
          intMat3Rep_eval_decWord K full1464MatOpNat (invWordNat ns) (invWordNat_ge_one hpd.1),
          intEqZero_true hc.1.1.2]
      rfl

-- ============================================================================
-- SECTION 7 (PILLAR 2): BRAND-NEW SECOND CLOSED-UTLC FAMILY `utNestLK4D5E2(1681)` (`32` CELLS)
-- ============================================================================

def H7E2Edge (i j : Fin 7) : Prop :=
  (i = 0 ∧ j = 2) ∨
  (i = 0 ∧ j = 3) ∨
  (i = 0 ∧ j = 5) ∨
  (i = 0 ∧ j = 6) ∨
  (i = 1 ∧ j = 2) ∨
  (i = 1 ∧ j = 4) ∨
  (i = 1 ∧ j = 5) ∨
  (i = 2 ∧ j = 6) ∨
  (i = 3 ∧ j = 6) ∨
  (i = 4 ∧ j = 2) ∨
  (i = 4 ∧ j = 5) ∨
  (i = 5 ∧ j = 3)

def H7E2EdgeBool (i j : Fin 7) : Bool :=
  (i == 0 && j == 2) ||
  (i == 0 && j == 3) ||
  (i == 0 && j == 5) ||
  (i == 0 && j == 6) ||
  (i == 1 && j == 2) ||
  (i == 1 && j == 4) ||
  (i == 1 && j == 5) ||
  (i == 2 && j == 6) ||
  (i == 3 && j == 6) ||
  (i == 4 && j == 2) ||
  (i == 4 && j == 5) ||
  (i == 5 && j == 3)

theorem h7e2_not_3_colorable (c : Fin 7 → Fin 3) (hc : ∀ i j, H7E2Edge i j → c i ≠ c j) : False := by
  have n02 : (c 0).val ≠ (c 2).val := fun h => hc 0 2 (Or.inl ⟨rfl, rfl⟩) (Fin.ext h)
  have n03 : (c 0).val ≠ (c 3).val := fun h => hc 0 3 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Fin.ext h)
  have n05 : (c 0).val ≠ (c 5).val := fun h => hc 0 5 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Fin.ext h)
  have n06 : (c 0).val ≠ (c 6).val := fun h => hc 0 6 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (Fin.ext h)
  have n12 : (c 1).val ≠ (c 2).val := fun h => hc 1 2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) (Fin.ext h)
  have n14 : (c 1).val ≠ (c 4).val := fun h => hc 1 4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))) (Fin.ext h)
  have n15 : (c 1).val ≠ (c 5).val := fun h => hc 1 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))) (Fin.ext h)
  have n26 : (c 2).val ≠ (c 6).val := fun h => hc 2 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))) (Fin.ext h)
  have n36 : (c 3).val ≠ (c 6).val := fun h => hc 3 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))) (Fin.ext h)
  have n42 : (c 4).val ≠ (c 2).val := fun h => hc 4 2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))) (Fin.ext h)
  have n45 : (c 4).val ≠ (c 5).val := fun h => hc 4 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))) (Fin.ext h)
  have n53 : (c 5).val ≠ (c 3).val := fun h => hc 5 3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl⟩)))))))))))) (Fin.ext h)
  have b0 := (c 0).isLt; have b1 := (c 1).isLt; have b2 := (c 2).isLt; have b3 := (c 3).isLt
  have b4 := (c 4).isLt; have b5 := (c 5).isLt; have b6 := (c 6).isLt
  omega

/-- `[机证]` UNIVERSAL `H_7^(E2)` LOWER BOUNDS (`r_K >= 3`, `r_+ >= 4`, `r_NFA >= 4`):
    Any promise `(W, B)` embedding the 7-vertex 12-edge 4-critical subgraph `H_7^(E2)` of
    `utNestLK4D5E2(1681)` satisfies `3 <= r_K` (via triangular `K_3` on vertices `0, 2, 6`)
    AND `4 <= r_+ = r_NFA` over EVERY `[OrderedFieldK K]`! -/
theorem theorem_H7E2_universal_lower_bounds (K : Type) [OrderedFieldK K]
    (W B : Word → Prop) (u v : Fin 7 → Word)
    (hdiag : ∀ i : Fin 7, W (u i ++ v i))
    (hedge : ∀ i j : Fin 7, H7E2Edge i j → B (u i ++ v j)) :
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B) := by
  let idx3 : Fin 3 → Fin 7 := fun i =>
    match i.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨6, by decide⟩
  have hrk : ∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B := by
    exact (theorem_triangular_Km_rank_ge_m K 3 W B (fun i => u (idx3 i)) (fun i => v (idx3 i))
      (fun i => hdiag (idx3 i))
      (fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
        dsimp only at hij
        have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hedge 0 2 (Or.inl ⟨rfl, rfl⟩)
        · exact hedge 0 6 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        · exact hedge 2 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))).1
  have hnn : ∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B := by
    intro r hr nn hcert
    rcases theorem_nonneg_promise_ge_chromatic K nn W B u v H7E2Edge hcert hdiag hedge with ⟨c, hc⟩
    exact h7e2_not_3_colorable (fun i => ⟨(c i).val, by have := (c i).isLt; omega⟩)
      (fun i j hij heq => hc i j hij (Fin.ext (by simpa using congrArg Fin.val heq)))
  exact ⟨hrk, hnn, fun r hr A hA => hnn r hr (nfaToNonNeg K A) (theorem_nfa_compiles_to_nonneg K A W B hA)⟩

def e2U : Fin 7 → Word
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 24, .neg 21, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 32, .neg 21, .neg 25, .neg 28, .pos 1, .pos 25, .pos 21, .neg 30, .neg 38, .pos 1, .pos 30, .neg 21, .neg 25, .pos 1, .pos 21, .neg 24, .neg 35, .neg 49, .neg 55, .neg 1]
  | ⟨3, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 32, .neg 21, .neg 25, .neg 28, .pos 1, .pos 25, .pos 21, .neg 30, .neg 38, .pos 1, .pos 30, .neg 21, .neg 25, .pos 1, .pos 21, .neg 24, .neg 35, .neg 49, .neg 55, .neg 1]
  | ⟨4, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 32, .neg 21, .neg 25, .neg 28, .pos 1, .pos 25, .pos 21, .neg 30, .neg 38, .pos 1, .pos 30, .neg 21, .neg 25, .pos 1, .pos 21, .neg 24, .neg 35, .neg 49, .neg 55, .neg 1, .pos 8, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 24, .neg 21, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨5, _⟩ => [.pos 114, .pos 44, .neg 43, .neg 48, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 43, .neg 21, .neg 25, .neg 28, .neg 33, .pos 1, .pos 28, .pos 25, .pos 21, .neg 32, .neg 47, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 32, .neg 21, .neg 25, .neg 28, .pos 1, .pos 25, .pos 21, .neg 30, .neg 38, .pos 1, .pos 30, .neg 21, .neg 25, .pos 1, .pos 21, .neg 24, .neg 35, .neg 133, .neg 162, .neg 1]
  | ⟨6, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 21, .neg 24, .neg 1, .neg 1, .neg 1, .neg 1]

def e2V : Fin 7 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4]
  | ⟨1, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 25, .pos 21, .neg 37, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.pos 4, .neg 2]
  | ⟨3, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 35, .pos 24, .neg 21, .neg 1, .pos 25, .pos 21, .neg 30, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨4, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 25, .pos 21, .neg 37, .neg 1, .pos 54, .pos 37, .neg 21, .neg 25, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 21, .neg 24, .neg 1, .pos 35, .pos 24, .neg 21, .neg 1, .pos 25, .pos 21, .neg 30, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨5, _⟩ => [.pos 4, .neg 2]
  | ⟨6, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 35, .pos 24, .neg 21, .neg 1, .pos 25, .pos 21, .neg 30, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 8, .pos 1, .pos 73, .pos 62, .pos 38, .pos 30, .neg 21, .neg 25, .neg 1, .pos 28, .pos 25, .pos 21, .neg 32, .neg 1, .pos 47, .pos 32, .neg 21, .neg 25, .neg 28, .neg 1, .pos 33, .pos 28, .pos 25, .pos 21, .neg 43, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]

def W_E2_Alone (w : Word) : Prop := ∃ i : Fin 7, w = e2U i ++ e2V i
def B_E2_Alone (w : Word) : Prop := ∃ i j : Fin 7, H7E2Edge i j ∧ w = e2U i ++ e2V j

-- 7A. `E2_alone`: 3D Chen-2 (`supp = 21`) + 9-custom-letter 4-state NFA!
def c2E2AloneXNat (k : Nat) : Int :=
  if Nat.ble k 73 then
    if Nat.ble k 41 then
      if Nat.ble k 13 then
        if Nat.beq k 13 then (Int.ofNat 24) else (Int.ofNat 0)
      else
        if Nat.beq k 41 then (Int.negSucc 467) else (Int.ofNat 0)
    else
      if Nat.ble k 47 then
        if Nat.beq k 47 then (Int.ofNat 13) else (Int.ofNat 0)
      else
        if Nat.ble k 59 then
          if Nat.beq k 59 then (Int.ofNat 585) else (Int.ofNat 0)
        else
          if Nat.beq k 73 then (Int.ofNat 953) else (Int.ofNat 0)
  else
    if Nat.ble k 85 then
      if Nat.ble k 74 then
        if Nat.beq k 74 then (Int.ofNat 13) else (Int.ofNat 0)
      else
        if Nat.ble k 75 then
          if Nat.beq k 75 then (Int.ofNat 756) else (Int.ofNat 0)
        else
          if Nat.beq k 85 then (Int.ofNat 1638) else (Int.ofNat 0)
    else
      if Nat.ble k 86 then
        if Nat.beq k 86 then (Int.ofNat 1) else (Int.ofNat 0)
      else
        if Nat.ble k 109 then
          if Nat.beq k 109 then (Int.negSucc 528) else (Int.ofNat 0)
        else
          if Nat.beq k 323 then (Int.negSucc 3356) else (Int.ofNat 0)
def c2E2AloneX (l : SignedLetter) : Int := c2E2AloneXNat (encLetter l)

def c2E2AloneYNat (k : Nat) : Int :=
  if Nat.ble k 49 then
    if Nat.ble k 4 then
      if Nat.ble k 1 then
        if Nat.beq k 1 then (Int.ofNat 1) else (Int.ofNat 0)
      else
        if Nat.beq k 4 then (Int.ofNat 1) else (Int.ofNat 0)
    else
      if Nat.ble k 47 then
        if Nat.beq k 47 then (Int.ofNat 1) else (Int.ofNat 0)
      else
        if Nat.beq k 49 then (Int.ofNat 1) else (Int.ofNat 0)
  else
    if Nat.ble k 70 then
      if Nat.ble k 63 then
        if Nat.beq k 63 then (Int.ofNat 1) else (Int.ofNat 0)
      else
        if Nat.beq k 70 then (Int.ofNat 1) else (Int.ofNat 0)
    else
      if Nat.ble k 75 then
        if Nat.beq k 75 then (Int.ofNat 1) else (Int.ofNat 0)
      else
        if Nat.ble k 94 then
          if Nat.beq k 94 then (Int.ofNat 1) else (Int.ofNat 0)
        else
          if Nat.beq k 146 then (Int.ofNat 1) else (Int.ofNat 0)
def c2E2AloneY (l : SignedLetter) : Int := c2E2AloneYNat (encLetter l)

def c2E2AloneZNat (k : Nat) : Int :=
  if Nat.beq k 7 then (Int.ofNat 1872) else (Int.ofNat 0)
def c2E2AloneZ (l : SignedLetter) : Int := c2E2AloneZNat (encLetter l)

def e2AloneNfa4OpNat (k : Nat) : Nfa4Op :=
  if Nat.ble k 47 then
    if Nat.ble k 13 then
      if Nat.ble k 8 then
        if Nat.beq k 8 then (.mat m4_0 m4_2 m4_4 m4_8) else .id
      else
        if Nat.beq k 13 then (.mat m4_5 m4_2 m4_4 m4_0) else .id
    else
      if Nat.ble k 14 then
        if Nat.beq k 14 then (.mat m4_1 m4_2 m4_12 m4_0) else .id
      else
        if Nat.beq k 47 then (.mat m4_5 m4_2 m4_4 m4_8) else .id
  else
    if Nat.ble k 73 then
      if Nat.ble k 70 then
        if Nat.beq k 70 then (.mat m4_1 m4_0 m4_4 m4_8) else .id
      else
        if Nat.beq k 73 then (.mat m4_3 m4_2 m4_4 m4_8) else .id
    else
      if Nat.ble k 108 then
        if Nat.beq k 108 then (.mat m4_1 m4_0 m4_8 m4_8) else .id
      else
        if Nat.ble k 109 then
          if Nat.beq k 109 then (.mat m4_9 m4_2 m4_0 m4_8) else .id
        else
          if Nat.beq k 323 then (.mat m4_3 m4_2 m4_4 m4_8) else .id
def e2AloneNFA4 : PromiseSafeNFA 4 := nfa4OfOp (fun l => e2AloneNfa4OpNat (encLetter l))

private def checkE2Alone : Bool :=
  checkAllFin 7 (fun i =>
    validWordBool (e2U i ++ e2V i) && isInPdBool (e2U i ++ e2V i) &&
    intNeZero (chen2EvalInt c2E2AloneX c2E2AloneY c2E2AloneZ (e2U i ++ e2V i)) &&
    evalNfa4Bool (fun l => e2AloneNfa4OpNat (encLetter l)) (e2U i ++ e2V i) &&
    checkAllFin 7 (fun j =>
      if H7E2EdgeBool i j then
        validWordBool (e2U i ++ e2V j) && isNotInPdBool (e2U i ++ e2V j) &&
        intEqZero (chen2EvalInt c2E2AloneX c2E2AloneY c2E2AloneZ (e2U i ++ e2V j)) &&
        !(evalNfa4Bool (fun l => e2AloneNfa4OpNat (encLetter l)) (e2U i ++ e2V j))
      else true))

section
set_option maxRecDepth 8192
private theorem checkE2Alone_ok : checkE2Alone = true := by rfl
end

/-- `[机证]` EXACT `r_K = 3 < 4 = r_+ = r_NFA` ON `E2_alone` (32-cell closed UTLC `utNestLK4D5E2(1681)`). -/
theorem theorem_E2_alone_exact_3_vs_4 (K : Type) [OrderedFieldK K] :
    utNestLK4D5E2.isClosed 0 = true ∧
    (∀ w, W_E2_Alone w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_E2_Alone w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_E2_Alone B_E2_Alone) ∧
    SignedPromiseCertifies (chen2Rep3Gen K c2E2AloneX c2E2AloneY c2E2AloneZ) W_E2_Alone B_E2_Alone ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_E2_Alone B_E2_Alone) ∧
    NonNegPromiseCertifies (nfaToNonNeg K e2AloneNFA4) W_E2_Alone B_E2_Alone ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_E2_Alone B_E2_Alone) ∧
    NFAPromiseCertifies e2AloneNFA4 W_E2_Alone B_E2_Alone := by
  have hrow := checkAllFin_true checkE2Alone_ok
  have hEb : ∀ i j : Fin 7, H7E2Edge i j → H7E2EdgeBool i j = true := by
    intro i j h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hlb := theorem_H7E2_universal_lower_bounds K W_E2_Alone B_E2_Alone e2U e2V
    (fun i => ⟨i, rfl⟩) (fun i j he => ⟨i, j, he, rfl⟩)
  have hnfa : NFAPromiseCertifies e2AloneNFA4 W_E2_Alone B_E2_Alone := by
    constructor
    · rintro w ⟨i, rfl⟩
      have hi := hrow i; simp only [Bool.and_eq_true] at hi
      exact (evalNfa4Bool_iff _ _).mp hi.1.2
    · rintro w ⟨i, j, he, rfl⟩
      have hi := hrow i; simp only [Bool.and_eq_true] at hi
      have hj := checkAllFin_true hi.2 j
      rw [hEb i j he] at hj; simp only [ite_true, Bool.and_eq_true, Bool.not_eq_true'] at hj
      intro hacc
      have ht := (evalNfa4Bool_iff _ _).mpr hacc
      rw [hj.2] at ht; cases ht
  refine ⟨utNestLK4D5E2_isClosed, ?_, ?_, hlb.1, ?_, hlb.2.1,
    theorem_nfa_compiles_to_nonneg K e2AloneNFA4 W_E2_Alone B_E2_Alone hnfa, hlb.2.2, hnfa⟩
  · rintro w ⟨i, rfl⟩
    have hi := hrow i; simp only [Bool.and_eq_true] at hi
    exact ⟨validWord_of_bool hi.1.1.1.1, inPd_of_isInPdBool hi.1.1.1.2⟩
  · rintro w ⟨i, j, he, rfl⟩
    have hi := hrow i; simp only [Bool.and_eq_true] at hi
    have hj := checkAllFin_true hi.2 j
    rw [hEb i j he] at hj; simp only [ite_true, Bool.and_eq_true] at hj
    exact ⟨validWord_of_bool hj.1.1.1, not_inPd_of_isNotInPdBool hj.1.1.2⟩
  · constructor
    · rintro w ⟨i, rfl⟩
      rw [chen2Rep3Gen_eval]
      have hi := hrow i; simp only [Bool.and_eq_true] at hi
      exact OrderedFieldK.intCast_ne_zero_of_ne_zero (intNeZero_true hi.1.1.2)
    · rintro w ⟨i, j, he, rfl⟩
      rw [chen2Rep3Gen_eval]
      have hi := hrow i; simp only [Bool.and_eq_true] at hi
      have hj := checkAllFin_true hi.2 j
      rw [hEb i j he] at hj; simp only [ite_true, Bool.and_eq_true] at hj
      rw [intEqZero_true hj.1.2]; rfl

-- 7B. `E2_sym` (`14` pos / `14` neg = `28` words, FULL involution closure): Chen-2 + 4-state NFA!
def c2E2SymXNat (k : Nat) : Int :=
  if Nat.ble k 69 then
    if Nat.ble k 47 then
      if Nat.ble k 13 then
        if Nat.beq k 13 then (Int.ofNat 1) else (Int.ofNat 0)
      else
        if Nat.ble k 14 then
          if Nat.beq k 14 then (Int.ofNat 3) else (Int.ofNat 0)
        else
          if Nat.beq k 47 then (Int.ofNat 10) else (Int.ofNat 0)
    else
      if Nat.ble k 59 then
        if Nat.ble k 49 then
          if Nat.beq k 49 then (Int.negSucc 59) else (Int.ofNat 0)
        else
          if Nat.beq k 59 then (Int.ofNat 120) else (Int.ofNat 0)
      else
        if Nat.ble k 63 then
          if Nat.beq k 63 then (Int.negSucc 35) else (Int.ofNat 0)
        else
          if Nat.beq k 69 then (Int.ofNat 42) else (Int.ofNat 0)
  else
    if Nat.ble k 85 then
      if Nat.ble k 73 then
        if Nat.beq k 73 then (Int.ofNat 37) else (Int.ofNat 0)
      else
        if Nat.ble k 75 then
          if Nat.beq k 75 then (Int.ofNat 8) else (Int.ofNat 0)
        else
          if Nat.beq k 85 then (Int.ofNat 48) else (Int.ofNat 0)
    else
      if Nat.ble k 109 then
        if Nat.ble k 107 then
          if Nat.beq k 107 then (Int.ofNat 14) else (Int.ofNat 0)
        else
          if Nat.beq k 109 then (Int.negSucc 67) else (Int.ofNat 0)
      else
        if Nat.ble k 145 then
          if Nat.beq k 145 then (Int.ofNat 146) else (Int.ofNat 0)
        else
          if Nat.beq k 323 then (Int.ofNat 29) else (Int.ofNat 0)
def c2E2SymX (l : SignedLetter) : Int := c2E2SymXNat (encLetter l)

def c2E2SymYNat (k : Nat) : Int :=
  if Nat.ble k 65 then
    if Nat.ble k 15 then
      if Nat.ble k 9 then
        if Nat.beq k 9 then (Int.ofNat 1) else (Int.ofNat 0)
      else
        if Nat.beq k 15 then (Int.ofNat 1) else (Int.ofNat 0)
    else
      if Nat.ble k 50 then
        if Nat.beq k 50 then (Int.ofNat 1) else (Int.ofNat 0)
      else
        if Nat.beq k 65 then (Int.ofNat 1) else (Int.ofNat 0)
  else
    if Nat.ble k 70 then
      if Nat.ble k 69 then
        if Nat.beq k 69 then (Int.ofNat 1) else (Int.ofNat 0)
      else
        if Nat.beq k 70 then (Int.ofNat 1) else (Int.ofNat 0)
    else
      if Nat.ble k 85 then
        if Nat.beq k 85 then (Int.ofNat 1) else (Int.ofNat 0)
      else
        if Nat.ble k 86 then
          if Nat.beq k 86 then (Int.ofNat 1) else (Int.ofNat 0)
        else
          if Nat.beq k 97 then (Int.ofNat 1) else (Int.ofNat 0)
def c2E2SymY (l : SignedLetter) : Int := c2E2SymYNat (encLetter l)

def c2E2SymZNat (k : Nat) : Int :=
  if Nat.ble k 47 then
    if Nat.ble k 13 then
      if Nat.ble k 4 then
        if Nat.beq k 4 then (Int.ofNat 60) else (Int.ofNat 0)
      else
        if Nat.beq k 13 then (Int.ofNat 12) else (Int.ofNat 0)
    else
      if Nat.ble k 41 then
        if Nat.beq k 41 then (Int.negSucc 59) else (Int.ofNat 0)
      else
        if Nat.beq k 47 then (Int.ofNat 60) else (Int.ofNat 0)
  else
    if Nat.ble k 73 then
      if Nat.ble k 69 then
        if Nat.beq k 69 then (Int.ofNat 30) else (Int.ofNat 0)
      else
        if Nat.beq k 73 then (Int.ofNat 12) else (Int.ofNat 0)
    else
      if Nat.ble k 107 then
        if Nat.beq k 107 then (Int.ofNat 6) else (Int.ofNat 0)
      else
        if Nat.ble k 145 then
          if Nat.beq k 145 then (Int.ofNat 3) else (Int.ofNat 0)
        else
          if Nat.beq k 323 then (Int.ofNat 2) else (Int.ofNat 0)
def c2E2SymZ (l : SignedLetter) : Int := c2E2SymZNat (encLetter l)

def e2SymNfa4OpNat (k : Nat) : Nfa4Op :=
  if Nat.ble k 48 then
    if Nat.ble k 9 then
      if Nat.ble k 7 then
        if Nat.ble k 4 then
          if Nat.beq k 4 then (.mat m4_1 m4_0 m4_4 m4_8) else .id
        else
          if Nat.beq k 7 then (.mat m4_3 m4_2 m4_4 m4_8) else .id
      else
        if Nat.ble k 8 then
          if Nat.beq k 8 then (.mat m4_0 m4_2 m4_4 m4_8) else .id
        else
          if Nat.beq k 9 then (.mat m4_1 m4_2 m4_5 m4_8) else .id
    else
      if Nat.ble k 13 then
        if Nat.ble k 10 then
          if Nat.beq k 10 then (.mat m4_1 m4_4 m4_4 m4_8) else .id
        else
          if Nat.beq k 13 then (.mat m4_4 m4_2 m4_4 m4_0) else .id
      else
        if Nat.ble k 14 then
          if Nat.beq k 14 then (.mat m4_1 m4_4 m4_12 m4_0) else .id
        else
          if Nat.beq k 48 then (.mat m4_1 m4_0 m4_4 m4_8) else .id
  else
    if Nat.ble k 76 then
      if Nat.ble k 69 then
        if Nat.ble k 64 then
          if Nat.beq k 64 then (.mat m4_6 m4_2 m4_4 m4_8) else .id
        else
          if Nat.beq k 69 then (.mat m4_11 m4_2 m4_4 m4_8) else .id
      else
        if Nat.ble k 73 then
          if Nat.beq k 73 then (.mat m4_3 m4_2 m4_4 m4_8) else .id
        else
          if Nat.beq k 76 then (.mat m4_0 m4_2 m4_14 m4_8) else .id
    else
      if Nat.ble k 108 then
        if Nat.ble k 97 then
          if Nat.beq k 97 then .full else .id
        else
          if Nat.beq k 108 then (.mat m4_1 m4_0 m4_8 m4_8) else .id
      else
        if Nat.ble k 109 then
          if Nat.beq k 109 then (.mat m4_9 m4_0 m4_0 m4_8) else .id
        else
          if Nat.beq k 110 then (.mat m4_1 m4_2 m4_4 m4_0) else .id
def e2SymNFA4 : PromiseSafeNFA 4 := nfa4OfOp (fun l => e2SymNfa4OpNat (encLetter l))

def e2SymWordsNat : List (List Nat) := [
  [4, 7],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 97, 109, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 97, 109, 1, 16, 3, 1, 10, 4, 2, 2, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 97, 109, 1, 16, 13, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 1, 108, 74, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 8, 3],
  [228, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 265, 323, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 14, 15, 2, 146, 124, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 123, 145, 1, 16, 13, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 107, 2, 74, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 123, 145, 1, 16, 13, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15, 2, 110, 98, 70, 48, 41, 1, 50, 42, 59, 1, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 14, 15, 2, 110, 98, 70, 48, 41, 1, 50, 42, 59, 1, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15, 2, 324, 266, 70, 48, 41, 1, 50, 42, 59, 1, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 227],
]

def W_E2_Sym (w : Word) : Prop := ∃ ns ∈ e2SymWordsNat, w = decWord ns
def B_E2_Sym (w : Word) : Prop := ∃ ns ∈ e2SymWordsNat, w = invWord (decWord ns)

theorem E2_Sym_inv_iff (w : Word) : B_E2_Sym w ↔ W_E2_Sym (invWord w) := by
  constructor
  · rintro ⟨ns, hmem, rfl⟩; exact ⟨ns, hmem, invWord_invWord _⟩
  · rintro ⟨ns, hmem, h⟩; exact ⟨ns, hmem, by rw [← invWord_invWord w, h]⟩

private def checkE2SymWordNat (ns : List Nat) : Bool :=
  checkPdNatWord ns &&
  intNeZero (chen2EvalNat c2E2SymXNat c2E2SymYNat c2E2SymZNat ns) &&
  intEqZero (chen2EvalNat c2E2SymXNat c2E2SymYNat c2E2SymZNat (invWordNat ns)) &&
  evalNfa4Nat e2SymNfa4OpNat ns &&
  !(evalNfa4Nat e2SymNfa4OpNat (invWordNat ns))

section
set_option maxRecDepth 8192
private theorem checkE2Sym_ok : e2SymWordsNat.all checkE2SymWordNat = true := by rfl

private theorem e2_W_in_E2_Sym : ∀ i : Fin 7, W_E2_Sym (e2U i ++ e2V i)
  | ⟨0, _⟩ => ⟨e2SymWordsNat[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨e2SymWordsNat[1]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨e2SymWordsNat[2]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨3, _⟩ => ⟨e2SymWordsNat[3]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨4, _⟩ => ⟨e2SymWordsNat[4]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨5, _⟩ => ⟨e2SymWordsNat[5]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨6, _⟩ => ⟨e2SymWordsNat[6]'(by decide), List.getElem_mem (by decide), by rfl⟩

private theorem e2_B_in_E2_Sym : ∀ i j : Fin 7, H7E2Edge i j → B_E2_Sym (e2U i ++ e2V j) := by
  intro i j h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨e2SymWordsNat[0]'( by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨e2SymWordsNat[7]'( by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨e2SymWordsNat[0]'( by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨e2SymWordsNat[8]'( by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨e2SymWordsNat[9]'( by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨e2SymWordsNat[10]'( by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨e2SymWordsNat[9]'( by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨e2SymWordsNat[11]'( by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨e2SymWordsNat[11]'( by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨e2SymWordsNat[12]'( by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨e2SymWordsNat[12]'( by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨e2SymWordsNat[13]'( by decide), List.getElem_mem (by decide), by rfl⟩
end

/-- `[机证]` EXACT `r_K = 3 < 4 = r_+ = r_NFA` ON `E2_sym` (`28` words involution-symmetric closure of `H_7^(E2)`). -/
theorem theorem_E2_sym_exact_3_vs_4 (K : Type) [OrderedFieldK K] :
    utNestLK4D5E2.isClosed 0 = true ∧
    (∀ w, B_E2_Sym w ↔ W_E2_Sym (invWord w)) ∧
    (∀ w, W_E2_Sym w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_E2_Sym w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_E2_Sym B_E2_Sym) ∧
    SignedPromiseCertifies (chen2Rep3Gen K c2E2SymX c2E2SymY c2E2SymZ) W_E2_Sym B_E2_Sym ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_E2_Sym B_E2_Sym) ∧
    NonNegPromiseCertifies (nfaToNonNeg K e2SymNFA4) W_E2_Sym B_E2_Sym ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_E2_Sym B_E2_Sym) ∧
    NFAPromiseCertifies e2SymNFA4 W_E2_Sym B_E2_Sym := by
  have hlb := theorem_H7E2_universal_lower_bounds K W_E2_Sym B_E2_Sym e2U e2V e2_W_in_E2_Sym e2_B_in_E2_Sym
  have hnfa : NFAPromiseCertifies e2SymNFA4 W_E2_Sym B_E2_Sym := by
    constructor
    · rintro w ⟨ns, hmem, rfl⟩
      have hc := List.all_eq_true.mp checkE2Sym_ok ns hmem
      simp only [checkE2SymWordNat, Bool.and_eq_true] at hc
      have hpd := pd_of_checkPdNatWord hc.1.1.1.1
      exact (evalNfa4Nat_iff e2SymNfa4OpNat ns hpd.1).mp hc.1.2
    · rintro w ⟨ns, hmem, rfl⟩
      have hc := List.all_eq_true.mp checkE2Sym_ok ns hmem
      simp only [checkE2SymWordNat, Bool.and_eq_true, Bool.not_eq_true'] at hc
      have hpd := pd_of_checkPdNatWord hc.1.1.1.1
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff e2SymNfa4OpNat (invWordNat ns) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2] at ht; cases ht
  refine ⟨utNestLK4D5E2_isClosed, E2_Sym_inv_iff, ?_, ?_, hlb.1, ?_, hlb.2.1,
    theorem_nfa_compiles_to_nonneg K e2SymNFA4 W_E2_Sym B_E2_Sym hnfa, hlb.2.2, hnfa⟩
  · rintro w ⟨ns, hmem, rfl⟩
    have hc := List.all_eq_true.mp checkE2Sym_ok ns hmem
    simp only [checkE2SymWordNat, Bool.and_eq_true] at hc
    have hpd := pd_of_checkPdNatWord hc.1.1.1.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨ns, hmem, rfl⟩
    have hc := List.all_eq_true.mp checkE2Sym_ok ns hmem
    simp only [checkE2SymWordNat, Bool.and_eq_true] at hc
    have hpd := pd_of_checkPdNatWord hc.1.1.1.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩
  · constructor
    · rintro w ⟨ns, hmem, rfl⟩
      have hc := List.all_eq_true.mp checkE2Sym_ok ns hmem
      simp only [checkE2SymWordNat, Bool.and_eq_true] at hc
      have hpd := pd_of_checkPdNatWord hc.1.1.1.1
      unfold c2E2SymX c2E2SymY c2E2SymZ
      rw [chen2Rep3Gen_eval_decWord K c2E2SymXNat c2E2SymYNat c2E2SymZNat ns hpd.1]
      exact OrderedFieldK.intCast_ne_zero_of_ne_zero (intNeZero_true hc.1.1.1.2)
    · rintro w ⟨ns, hmem, rfl⟩
      have hc := List.all_eq_true.mp checkE2Sym_ok ns hmem
      simp only [checkE2SymWordNat, Bool.and_eq_true] at hc
      have hpd := pd_of_checkPdNatWord hc.1.1.1.1
      unfold c2E2SymX c2E2SymY c2E2SymZ
      rw [← decWord_invWordNat hpd.1,
          chen2Rep3Gen_eval_decWord K c2E2SymXNat c2E2SymYNat c2E2SymZNat (invWordNat ns) (invWordNat_ge_one hpd.1),
          intEqZero_true hc.1.1.2]
      rfl

-- 7C. `E2_cone` (`157` causal steps, `71` pos / `71` neg = `142` words): `P_d`-sound + `K_3` + `H_7^(E2)`!
def e2ConeChunk_0 : List (List Nat) := [
  [4, 7],
  [6, 11, 1, 1, 1, 1, 8, 3],
  [6, 11, 17],
  [6, 11, 17, 1, 1, 3, 9, 2, 4, 15],
  [6, 19, 1, 1, 1, 1, 8, 3],
  [6, 19, 23],
  [6, 11, 17, 21, 27],
  [6, 19, 23, 1, 1, 3, 9, 2, 4, 15],
  [6, 25, 1, 1, 1, 1, 8, 3],
  [6, 25, 31],
  [6, 19, 23, 29, 35],
  [6, 25, 31, 1, 1, 3, 9, 2, 4, 15],
  [6, 33, 1, 1, 1, 1, 8, 3],
  [6, 33, 39],
  [6, 11, 17, 21, 27, 1, 8, 3],
  [6, 25, 31, 37, 43],
  [6, 33, 39, 1, 1, 3, 9, 2, 4, 15],
  [6, 19, 23, 29, 35, 1, 8, 3],
  [6, 33, 39, 45, 51],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [6, 11, 17, 21, 27, 1, 16, 13],
  [6, 25, 31, 37, 43, 1, 8, 3],
  [50, 42, 53, 1, 1, 1, 1, 8, 3],
  [50, 42, 53, 57],
]

def e2ConeChunk_1 : List (List Nat) := [
  [6, 19, 23, 29, 35, 1, 16, 13],
  [6, 33, 39, 45, 51, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69],
  [16, 3, 1, 10, 4, 2, 2, 50, 42, 61, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 50, 42, 61, 71],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75],
  [6, 25, 31, 37, 43, 1, 16, 13],
  [50, 42, 53, 57, 67, 79],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 1, 1, 1, 1, 8, 3],
  [66, 56, 50, 42, 77, 1, 1, 1, 1, 8, 3],
  [66, 56, 50, 42, 77, 83],
  [6, 33, 39, 45, 51, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 8, 3],
  [66, 56, 50, 42, 77, 83, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15],
  [96, 86, 87, 101],
  [50, 42, 53, 57, 67, 79, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 107],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 97, 109],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75],
  [16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 115],
]

def e2ConeChunk_2 : List (List Nat) := [
  [50, 42, 53, 57, 67, 79, 1, 16, 13],
  [94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 131],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 107, 2, 74, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 97, 109, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 123, 145],
  [16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 159],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 97, 109, 1, 16, 3, 1, 10, 4, 2, 2, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 8, 3],
  [76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 185],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 97, 109, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 169, 199],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 14, 15, 2, 110, 98, 70, 48, 41, 1, 50, 42, 59, 1, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 123, 145, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 123, 145, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 169, 199, 1, 8, 3],
  [228, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 265, 323],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 97, 109, 1, 16, 13, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 1, 108, 74, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 123, 145, 1, 16, 13, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 169, 199, 1, 16, 3, 1, 10, 4, 2, 2, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 123, 145, 1, 16, 13, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15],
  [228, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 265, 323, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 14, 15, 2, 146, 124, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 123, 145, 1, 16, 13, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15, 2, 110, 98, 70, 48, 41, 1, 50, 42, 59, 1, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15, 2, 324, 266, 70, 48, 41, 1, 50, 42, 59, 1, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 227],
]

def e2ConeChunk : Fin 3 → List (List Nat)
  | ⟨0, _⟩ => e2ConeChunk_0
  | ⟨1, _⟩ => e2ConeChunk_1
  | ⟨2, _⟩ => e2ConeChunk_2

def W_E2_Cone (w : Word) : Prop := ∃ c : Fin 3, ∃ ns ∈ e2ConeChunk c, w = decWord ns
def B_E2_Cone (w : Word) : Prop := ∃ c : Fin 3, ∃ ns ∈ e2ConeChunk c, w = invWord (decWord ns)

theorem E2_Cone_inv_iff (w : Word) : B_E2_Cone w ↔ W_E2_Cone (invWord w) := by
  constructor
  · rintro ⟨c, ns, hmem, rfl⟩; exact ⟨c, ns, hmem, invWord_invWord _⟩
  · rintro ⟨c, ns, hmem, h⟩; exact ⟨c, ns, hmem, by rw [← invWord_invWord w, h]⟩

section
set_option maxRecDepth 8192
private theorem e2ConeChunk_0_ok : e2ConeChunk_0.all checkPdNatWord = true := by rfl
private theorem e2ConeChunk_1_ok : e2ConeChunk_1.all checkPdNatWord = true := by rfl
private theorem e2ConeChunk_2_ok : e2ConeChunk_2.all checkPdNatWord = true := by rfl

private theorem e2ConeChunk_all_ok : ∀ c : Fin 3, (e2ConeChunk c).all checkPdNatWord = true
  | ⟨0, _⟩ => e2ConeChunk_0_ok
  | ⟨1, _⟩ => e2ConeChunk_1_ok
  | ⟨2, _⟩ => e2ConeChunk_2_ok

private theorem e2_W_in_E2_Cone : ∀ i : Fin 7, W_E2_Cone (e2U i ++ e2V i)
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, e2ConeChunk_0[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨1, by decide⟩, e2ConeChunk_1[9]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨2, by decide⟩, e2ConeChunk_2[3]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨3, _⟩ => ⟨⟨2, by decide⟩, e2ConeChunk_2[6]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨4, _⟩ => ⟨⟨2, by decide⟩, e2ConeChunk_2[15]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨5, _⟩ => ⟨⟨2, by decide⟩, e2ConeChunk_2[19]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨6, _⟩ => ⟨⟨2, by decide⟩, e2ConeChunk_2[20]'(by decide), List.getElem_mem (by decide), by rfl⟩

private theorem e2_B_in_E2_Cone : ∀ i j : Fin 7, H7E2Edge i j → B_E2_Cone (e2U i ++ e2V j) := by
  intro i j h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨0, by decide⟩, e2ConeChunk_0[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨1, by decide⟩, e2ConeChunk_1[8]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨0, by decide⟩, e2ConeChunk_0[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨2, by decide⟩, e2ConeChunk_2[18]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨0, by decide⟩, e2ConeChunk_0[19]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨2, by decide⟩, e2ConeChunk_2[2]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨0, by decide⟩, e2ConeChunk_0[19]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨2, by decide⟩, e2ConeChunk_2[21]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨2, by decide⟩, e2ConeChunk_2[21]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨2, by decide⟩, e2ConeChunk_2[10]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨2, by decide⟩, e2ConeChunk_2[10]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨2, by decide⟩, e2ConeChunk_2[22]'(by decide), List.getElem_mem (by decide), by rfl⟩
end

/-- `[机证]` `utNestLK4D5E2` 157-STEP / 142-WORD MINIMAL CAUSAL CONE LOWER BOUNDS:
    100% involution-symmetric, 100% `P_d`-sound across all 142 words, embeds 4-critical `H_7^(E2)`
    and triangular `K_3`, forcing `3 <= r_K` AND `4 <= r_+ = r_NFA` over every `[OrderedFieldK K]`! -/
theorem theorem_E2_cone_142word_lower_bounds (K : Type) [OrderedFieldK K] :
    utNestLK4D5E2.isClosed 0 = true ∧
    (∀ w, B_E2_Cone w ↔ W_E2_Cone (invWord w)) ∧
    (∀ w, W_E2_Cone w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_E2_Cone w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_E2_Cone B_E2_Cone) ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_E2_Cone B_E2_Cone) ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_E2_Cone B_E2_Cone) := by
  have hlb := theorem_H7E2_universal_lower_bounds K W_E2_Cone B_E2_Cone e2U e2V e2_W_in_E2_Cone e2_B_in_E2_Cone
  refine ⟨utNestLK4D5E2_isClosed, E2_Cone_inv_iff, ?_, ?_, hlb.1, hlb.2.1, hlb.2.2⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hpd := pd_of_checkPdNatWord (List.all_eq_true.mp (e2ConeChunk_all_ok c) ns hmem)
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hpd := pd_of_checkPdNatWord (List.all_eq_true.mp (e2ConeChunk_all_ok c) ns hmem)
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩

-- ============================================================================
-- SECTION 8 (PILLAR 3): GENERAL `CausalDAG` CONFLICT PROPAGATION & TRIANGLE-FREE DICHOTOMY
-- ============================================================================

structure CausalDAG (Step : Type) where
  parent : Step → Step → Prop
  wordOf : Step → Option Word

inductive Ancestor {Step : Type} (D : CausalDAG Step) : Step → Step → Prop
  | refl (s : Step) : Ancestor D s s
  | step {a b c : Step} : D.parent a b → Ancestor D b c → Ancestor D a c

def ValidSchedule {Step : Type} (D : CausalDAG Step) (S : Step → Prop) : Prop :=
  ∀ s p, S s → D.parent p s → S p

def CausalCone {Step : Type} (D : CausalDAG Step) (Target : Step → Prop) (s : Step) : Prop :=
  ∃ t, Target t ∧ Ancestor D s t

def EmittedPos {Step : Type} (D : CausalDAG Step) (S : Step → Prop) (w : Word) : Prop :=
  ∃ s, S s ∧ D.wordOf s = some w

def EmittedNeg {Step : Type} (D : CausalDAG Step) (S : Step → Prop) (w : Word) : Prop :=
  EmittedPos D S (invWord w)

def HasConflictGraph (n : Nat) (E : Fin n → Fin n → Prop) (W B : Word → Prop) : Prop :=
  ∃ u v : Fin n → Word, (∀ i, W (u i ++ v i)) ∧ (∀ i j, E i j → B (u i ++ v j))

def HasTriangularK3 (W B : Word → Prop) : Prop :=
  HasConflictGraph 3 (fun i j => i.val < j.val) W B

theorem theorem_ancestor_trans {Step : Type} (D : CausalDAG Step) {a b c : Step}
    (h1 : Ancestor D a b) (h2 : Ancestor D b c) : Ancestor D a c := by
  induction h1 with
  | refl _ => exact h2
  | step hp _ ih => exact Ancestor.step hp (ih h2)

theorem theorem_causal_cone_is_valid_schedule {Step : Type} (D : CausalDAG Step) (Target : Step → Prop) :
    ValidSchedule D (CausalCone D Target) ∧ (∀ t, Target t → CausalCone D Target t) := by
  refine ⟨?_, fun t ht => ⟨t, ht, Ancestor.refl t⟩⟩
  rintro s p ⟨t, ht, hanc⟩ hp
  exact ⟨t, ht, Ancestor.step hp hanc⟩

theorem theorem_validSchedule_ancestor {Step : Type} (D : CausalDAG Step) {S : Step → Prop}
    (hval : ValidSchedule D S) {a b : Step} (hanc : Ancestor D a b) (hb : S b) : S a := by
  induction hanc with
  | refl _ => exact hb
  | step hp _ ih => exact hval _ _ (ih hb) hp

/-- `[机证]` MINIMALITY OF THE CAUSAL CONE OVER ALL VALID REDUCTION SCHEDULES:
    Every valid schedule `S` reaching `Target` contains `CausalCone D Target`, hence emits a
    superset of both its positive and negative promise words. -/
theorem theorem_causal_cone_minimality {Step : Type} (D : CausalDAG Step)
    (Target S : Step → Prop) (hval : ValidSchedule D S) (hreach : ∀ t, Target t → S t) :
    (∀ s, CausalCone D Target s → S s) ∧
    (∀ w, EmittedPos D (CausalCone D Target) w → EmittedPos D S w) ∧
    (∀ w, EmittedNeg D (CausalCone D Target) w → EmittedNeg D S w) := by
  have hsub : ∀ s, CausalCone D Target s → S s := by
    rintro s ⟨t, ht, hanc⟩
    exact theorem_validSchedule_ancestor D hval hanc (hreach t ht)
  exact ⟨hsub,
    fun w ⟨s, hs, hw⟩ => ⟨s, hsub s hs, hw⟩,
    fun w ⟨s, hs, hw⟩ => ⟨s, hsub s hs, hw⟩⟩

/-- `[机证]` GENERAL CAUSAL-CONE CONFLICT & RANK PROPAGATION THEOREM:
    Any conflict graph `(n, E)` (or triangular `K_3`) present in the minimal causal cone of `Target`
    propagates unconditionally to EVERY valid reduction schedule reaching `Target`, together with
    all chromatic lower bounds on `r_+ = r_NFA` and triangular lower bounds on `r_K`! -/
theorem theorem_causal_cone_conflict_propagation (K : Type) [OrderedFieldK K]
    {Step : Type} (D : CausalDAG Step) (Target S : Step → Prop)
    (hval : ValidSchedule D S) (hreach : ∀ t, Target t → S t) :
    (∀ n (E : Fin n → Fin n → Prop),
      HasConflictGraph n E (EmittedPos D (CausalCone D Target)) (EmittedNeg D (CausalCone D Target)) →
      HasConflictGraph n E (EmittedPos D S) (EmittedNeg D S)) ∧
    (∀ n k (E : Fin n → Fin n → Prop),
      HasConflictGraph n E (EmittedPos D (CausalCone D Target)) (EmittedNeg D (CausalCone D Target)) →
      (∀ c : Fin n → Fin k, ∃ i j, E i j ∧ c i = c j) →
      (∀ r ≤ k, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn (EmittedPos D S) (EmittedNeg D S)) ∧
      (∀ r ≤ k, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A (EmittedPos D S) (EmittedNeg D S))) ∧
    (HasTriangularK3 (EmittedPos D (CausalCone D Target)) (EmittedNeg D (CausalCone D Target)) →
      HasTriangularK3 (EmittedPos D S) (EmittedNeg D S) ∧
      (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep (EmittedPos D S) (EmittedNeg D S)) ∧
      (∀ r < 3, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A (EmittedPos D S) (EmittedNeg D S))) := by
  have hmin := theorem_causal_cone_minimality D Target S hval hreach
  have hprop : ∀ n (E : Fin n → Fin n → Prop),
      HasConflictGraph n E (EmittedPos D (CausalCone D Target)) (EmittedNeg D (CausalCone D Target)) →
      HasConflictGraph n E (EmittedPos D S) (EmittedNeg D S) := by
    rintro n E ⟨u, v, hd, he⟩
    exact ⟨u, v, fun i => hmin.2.1 _ (hd i), fun i j hij => hmin.2.2 _ (he i j hij)⟩
  refine ⟨hprop, ?_, ?_⟩
  · intro n k E hcg hnoCol
    rcases hprop n E hcg with ⟨u, v, hd, he⟩
    have hnn : ∀ r ≤ k, ∀ nn : NonNegLinearRep K r,
        ¬ NonNegPromiseCertifies nn (EmittedPos D S) (EmittedNeg D S) := by
      intro r hr nn hcert
      rcases theorem_nonneg_promise_ge_chromatic K nn _ _ u v E hcert hd he with ⟨c, hc⟩
      rcases hnoCol (fun i => ⟨(c i).val, by have := (c i).isLt; omega⟩) with ⟨i, j, hij, heq⟩
      exact hc i j hij (Fin.ext (by simpa using congrArg Fin.val heq))
    exact ⟨hnn, fun r hr A hA => hnn r hr (nfaToNonNeg K A) (theorem_nfa_compiles_to_nonneg K A _ _ hA)⟩
  · intro hk3
    rcases hprop 3 (fun i j => i.val < j.val) hk3 with ⟨u, v, hd, he⟩
    have htri := theorem_triangular_Km_rank_ge_m K 3 (EmittedPos D S) (EmittedNeg D S) u v hd he
    exact ⟨⟨u, v, hd, he⟩, htri.1, htri.2⟩

/-- `[机证]` EXACT TRIANGLE-FREE SCHEDULE DICHOTOMY:
    There exists a valid reduction schedule `S` reaching `Target` whose emitted promise trace is
    free of triangular `K_3` IF AND ONLY IF the minimal causal cone `CausalCone D Target` itself
    is free of triangular `K_3`! -/
theorem theorem_trifree_schedule_iff_cone_trifree {Step : Type} (D : CausalDAG Step)
    (Target : Step → Prop) :
    (∃ S : Step → Prop, ValidSchedule D S ∧ (∀ t, Target t → S t) ∧
      ¬ HasTriangularK3 (EmittedPos D S) (EmittedNeg D S)) ↔
    ¬ HasTriangularK3 (EmittedPos D (CausalCone D Target)) (EmittedNeg D (CausalCone D Target)) := by
  constructor
  · rintro ⟨S, hval, hreach, hnoK3⟩ hconeK3
    have hmin := theorem_causal_cone_minimality D Target S hval hreach
    rcases hconeK3 with ⟨u, v, hd, he⟩
    exact hnoK3 ⟨u, v, fun i => hmin.2.1 _ (hd i), fun i j hij => hmin.2.2 _ (he i j hij)⟩
  · intro hconeNoK3
    have hcc := theorem_causal_cone_is_valid_schedule D Target
    exact ⟨CausalCone D Target, hcc.1, hcc.2, hconeNoK3⟩

def mut9ConeChunk_0 : List (List Nat) := [
  [8, 11, 1, 1, 1, 10, 5],
  [8, 17, 1, 1, 1, 10, 5],
  [8, 19, 1, 1, 1, 10, 5],
  [8, 11, 15, 21, 1, 10, 5],
  [8, 25, 1, 1, 1, 10, 5],
  [8, 31, 1, 1, 1, 10, 5],
  [8, 17, 23, 35, 1, 10, 5],
  [8, 19, 27, 41, 1, 10, 5],
  [8, 25, 37, 51, 1, 10, 5],
  [6, 9, 2, 2, 2, 40, 53, 1, 1, 1, 10, 5],
  [8, 31, 43, 59, 1, 10, 5],
  [8, 47, 63, 75, 1, 10, 5],
  [6, 9, 2, 2, 2, 54, 39, 1, 1, 1, 14, 5, 1, 4, 6, 81, 2, 2, 2, 40, 53, 1, 1, 1, 10, 5],
  [6, 9, 2, 2, 2, 40, 53, 1, 84, 54, 39, 1, 56, 40, 69, 1, 1, 1, 10, 5],
  [6, 9, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 91, 2, 80, 66, 45, 1, 1, 1, 10, 5],
  [6, 9, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 91, 1, 10, 5],
  [6, 9, 2, 72, 56, 40, 29, 85, 97, 1, 10, 5],
  [6, 9, 2, 2, 2, 46, 65, 79, 2, 66, 77, 103, 115, 1, 10, 5],
  [6, 9, 2, 2, 2, 46, 65, 79, 1, 106, 80, 66, 45, 1, 62, 46, 29, 1, 1, 1, 14, 5, 1, 4, 6, 87, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 119, 2, 80, 66, 45, 1, 1, 1, 10, 5],
  [6, 9, 2, 2, 2, 46, 65, 79, 1, 106, 80, 66, 45, 1, 62, 46, 29, 1, 1, 1, 14, 5, 1, 4, 6, 87, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 119, 1, 10, 5],
]

def mut9ConeChunk_1 : List (List Nat) := [
  [6, 9, 2, 2, 2, 70, 39, 55, 2, 40, 53, 83, 2, 54, 39, 1, 1, 1, 14, 5, 1, 4, 6, 81, 2, 72, 56, 40, 29, 85, 123, 1, 10, 5],
  [6, 9, 2, 2, 2, 30, 45, 61, 1, 112, 62, 46, 29, 1, 86, 30, 39, 55, 71, 2, 56, 40, 69, 95, 2, 70, 39, 55, 2, 40, 53, 83, 125, 2, 84, 54, 39, 1, 56, 40, 69, 1, 1, 1, 10, 5],
  [6, 9, 2, 2, 2, 30, 45, 61, 1, 112, 62, 46, 29, 1, 86, 30, 39, 55, 71, 2, 56, 40, 69, 95, 2, 70, 39, 55, 2, 40, 53, 83, 125, 1, 10, 5],
  [6, 9, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 91, 2, 80, 66, 45, 1, 1, 1, 102, 5, 3, 2, 6, 13, 2, 2, 2, 46, 65, 79, 2, 66, 77, 117, 133, 1, 10, 5],
  [6, 9, 2, 2, 2, 46, 65, 79, 1, 106, 80, 66, 45, 1, 62, 46, 29, 1, 1, 1, 14, 5, 1, 4, 6, 87, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 119, 1, 14, 5, 1, 4, 6, 120, 80, 66, 45, 1, 62, 46, 29, 1, 1, 1, 88, 5, 3, 2, 6, 13, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 105, 1, 10, 5],
  [6, 9, 2, 72, 56, 40, 29, 85, 97, 1, 88, 5, 3, 2, 6, 13, 2, 2, 2, 30, 45, 61, 1, 112, 62, 46, 29, 1, 86, 30, 39, 55, 71, 2, 56, 40, 69, 95, 2, 70, 39, 55, 2, 40, 53, 83, 125, 1, 10, 5],
  [6, 9, 2, 2, 2, 40, 53, 1, 1, 1, 14, 5, 1, 4, 6, 93, 2, 126, 84, 54, 39, 1, 56, 40, 69, 1, 96, 70, 39, 55, 1, 72, 56, 40, 29, 85, 2, 30, 45, 61, 111, 2, 62, 46, 29, 1, 1, 1, 10, 5],
  [6, 9, 2, 2, 2, 46, 65, 79, 1, 120, 80, 66, 45, 1, 62, 46, 29, 1, 1, 1, 88, 5, 3, 2, 6, 13, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 105, 2, 80, 66, 45, 1, 1, 1, 102, 5, 3, 2, 6, 13, 2, 2, 2, 46, 65, 79, 2, 66, 77, 117, 141, 1, 10, 5],
  [6, 9, 2, 2, 2, 70, 39, 55, 2, 40, 53, 83, 2, 54, 39, 1, 1, 1, 14, 5, 1, 4, 6, 81, 2, 72, 56, 40, 29, 85, 123, 1, 88, 5, 3, 2, 6, 13, 2, 2, 2, 30, 45, 61, 1, 112, 62, 46, 29, 1, 86, 30, 39, 55, 71, 2, 56, 40, 69, 95, 2, 70, 39, 55, 2, 40, 53, 83, 125, 1, 10, 5],
  [6, 9, 2, 2, 2, 54, 39, 1, 1, 1, 14, 5, 1, 4, 6, 81, 2, 2, 2, 40, 53, 1, 1, 1, 14, 5, 1, 4, 6, 121, 2, 126, 84, 54, 39, 1, 56, 40, 69, 1, 96, 70, 39, 55, 1, 72, 56, 40, 29, 85, 2, 30, 45, 61, 111, 2, 62, 46, 29, 1, 1, 1, 10, 5],
  [6, 9, 2, 2, 2, 46, 65, 79, 1, 120, 80, 66, 45, 1, 62, 46, 29, 1, 1, 1, 88, 5, 3, 2, 6, 13, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 105, 2, 80, 66, 45, 1, 1, 1, 102, 5, 3, 2, 6, 13, 2, 2, 2, 46, 65, 79, 2, 66, 77, 117, 141, 1, 14, 5, 1, 4, 6, 142, 118, 78, 65, 1, 80, 66, 45, 1, 1, 1, 14, 5, 1, 4, 6, 101, 2, 2, 2, 46, 65, 79, 1, 106, 80, 66, 45, 1, 62, 46, 29, 1, 1, 1, 14, 5, 1, 4, 6, 87, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 119, 1, 10, 5],
  [6, 9, 2, 2, 2, 46, 65, 79, 1, 106, 80, 66, 45, 1, 62, 46, 29, 1, 1, 1, 14, 5, 1, 4, 6, 87, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 119, 1, 14, 5, 1, 4, 6, 120, 80, 66, 45, 1, 62, 46, 29, 1, 1, 1, 88, 5, 3, 2, 6, 13, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 105, 1, 14, 5, 1, 4, 6, 106, 80, 66, 45, 1, 62, 46, 29, 1, 1, 1, 14, 5, 1, 4, 6, 87, 2, 2, 2, 30, 45, 61, 1, 112, 62, 46, 29, 1, 86, 30, 39, 55, 71, 2, 56, 40, 69, 95, 2, 70, 39, 55, 2, 40, 53, 83, 125, 2, 84, 54, 39, 1, 56, 40, 69, 1, 1, 1, 10, 5],
  [6, 9, 2, 2, 2, 46, 65, 79, 1, 106, 80, 66, 45, 1, 62, 46, 29, 1, 1, 1, 14, 5, 1, 4, 6, 87, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 119, 1, 14, 5, 1, 4, 6, 120, 80, 66, 45, 1, 62, 46, 29, 1, 1, 1, 88, 5, 3, 2, 6, 13, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 105, 1, 14, 5, 1, 4, 6, 106, 80, 66, 45, 1, 62, 46, 29, 1, 1, 1, 14, 5, 1, 4, 6, 87, 2, 2, 2, 30, 45, 61, 1, 112, 62, 46, 29, 1, 86, 30, 39, 55, 71, 2, 56, 40, 69, 95, 2, 70, 39, 55, 2, 40, 53, 83, 125, 1, 10, 5],
  [6, 9, 2, 2, 2, 70, 39, 55, 2, 40, 53, 83, 2, 54, 39, 1, 1, 1, 14, 5, 1, 4, 6, 81, 2, 72, 56, 40, 29, 85, 123, 1, 88, 5, 3, 2, 6, 13, 2, 2, 2, 30, 45, 61, 1, 112, 62, 46, 29, 1, 86, 30, 39, 55, 71, 2, 56, 40, 69, 95, 2, 70, 39, 55, 2, 40, 53, 83, 125, 1, 122, 5, 3, 2, 6, 13, 2, 2, 2, 54, 39, 1, 1, 1, 82, 5, 3, 2, 6, 13, 2, 2, 2, 40, 53, 1, 1, 1, 10, 5],
  [6, 9, 2, 2, 2, 46, 65, 79, 1, 120, 80, 66, 45, 1, 62, 46, 29, 1, 1, 1, 88, 5, 3, 2, 6, 13, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 105, 2, 80, 66, 45, 1, 1, 1, 102, 5, 3, 2, 6, 13, 2, 2, 2, 46, 65, 79, 2, 66, 77, 117, 141, 1, 14, 5, 1, 4, 6, 142, 118, 78, 65, 1, 80, 66, 45, 1, 1, 1, 14, 5, 1, 4, 6, 101, 2, 2, 2, 46, 65, 79, 1, 106, 80, 66, 45, 1, 62, 46, 29, 1, 1, 1, 14, 5, 1, 4, 6, 87, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 119, 1, 14, 5, 1, 4, 6, 120, 80, 66, 45, 1, 62, 46, 29, 1, 1, 1, 88, 5, 3, 2, 6, 13, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 105, 1, 10, 5],
  [6, 9, 2, 2, 2, 40, 53, 1, 1, 1, 14, 5, 1, 4, 6, 93, 2, 126, 84, 54, 39, 1, 56, 40, 69, 1, 96, 70, 39, 55, 1, 72, 56, 40, 29, 85, 2, 30, 45, 61, 111, 2, 62, 46, 29, 1, 1, 1, 88, 5, 3, 2, 6, 13, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 105, 5, 3, 2, 6, 13, 2, 106, 80, 66, 45, 1, 62, 46, 29, 1, 1, 1, 14, 5, 1, 4, 6, 87, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 119, 5, 3, 2, 6, 13, 2, 120, 80, 66, 45, 1, 62, 46, 29, 1, 1, 1, 88, 5, 3, 2, 6, 13, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 105, 2, 80, 66, 45, 1, 1, 1, 10, 5],
  [6, 9, 2, 2, 2, 54, 39, 1, 1, 1, 14, 5, 1, 4, 6, 81, 2, 2, 2, 40, 53, 1, 1, 1, 14, 5, 1, 4, 6, 121, 2, 126, 84, 54, 39, 1, 56, 40, 69, 1, 96, 70, 39, 55, 1, 72, 56, 40, 29, 85, 2, 30, 45, 61, 111, 2, 62, 46, 29, 1, 1, 1, 88, 5, 3, 2, 6, 13, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 105, 5, 3, 2, 6, 13, 2, 106, 80, 66, 45, 1, 62, 46, 29, 1, 1, 1, 14, 5, 1, 4, 6, 87, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 119, 5, 3, 2, 6, 13, 2, 120, 80, 66, 45, 1, 62, 46, 29, 1, 1, 1, 88, 5, 3, 2, 6, 13, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 105, 2, 80, 66, 45, 1, 1, 1, 10, 5],
  [6, 9, 2, 2, 2, 70, 39, 55, 2, 40, 53, 83, 1, 126, 84, 54, 39, 1, 56, 40, 69, 1, 96, 70, 39, 55, 1, 72, 56, 40, 29, 85, 2, 30, 45, 61, 111, 2, 62, 46, 29, 1, 1, 1, 88, 5, 3, 2, 6, 13, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 105, 5, 3, 2, 6, 13, 2, 106, 80, 66, 45, 1, 62, 46, 29, 1, 1, 1, 14, 5, 1, 4, 6, 87, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 119, 5, 3, 2, 6, 13, 2, 120, 80, 66, 45, 1, 62, 46, 29, 1, 1, 1, 88, 5, 3, 2, 6, 13, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 105, 2, 80, 66, 45, 1, 1, 1, 102, 5, 3, 2, 6, 13, 2, 2, 2, 46, 65, 79, 2, 66, 77, 117, 141, 5, 3, 2, 6, 13, 2, 142, 118, 78, 65, 1, 80, 66, 45, 1, 1, 1, 14, 5, 1, 4, 6, 101, 2, 2, 2, 46, 65, 79, 1, 106, 80, 66, 45, 1, 62, 46, 29, 1, 1, 1, 14, 5, 1, 4, 6, 87, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 119, 2, 80, 66, 45, 1, 1, 1, 10, 5],
  [6, 9, 2, 2, 2, 46, 65, 79, 1, 120, 80, 66, 45, 1, 62, 46, 29, 1, 1, 1, 88, 5, 3, 2, 6, 13, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 105, 2, 80, 66, 45, 1, 1, 1, 102, 5, 3, 2, 6, 13, 2, 2, 2, 46, 65, 79, 2, 66, 77, 117, 141, 1, 14, 5, 1, 4, 6, 142, 118, 78, 65, 1, 80, 66, 45, 1, 1, 1, 14, 5, 1, 4, 6, 101, 2, 2, 2, 46, 65, 79, 1, 106, 80, 66, 45, 1, 62, 46, 29, 1, 1, 1, 14, 5, 1, 4, 6, 87, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 119, 1, 14, 5, 1, 4, 6, 120, 80, 66, 45, 1, 62, 46, 29, 1, 1, 1, 88, 5, 3, 2, 6, 13, 2, 2, 2, 30, 45, 61, 2, 46, 65, 79, 105, 1, 14, 5, 1, 4, 6, 106, 80, 66, 45, 1, 62, 46, 29, 1, 1, 1, 14, 5, 1, 4, 6, 87, 2, 2, 2, 30, 45, 61, 1, 112, 62, 46, 29, 1, 86, 30, 39, 55, 71, 2, 56, 40, 69, 95, 2, 70, 39, 55, 2, 40, 53, 83, 125, 1, 10, 5],
]

def mut9ConeChunk : Fin 2 → List (List Nat)
  | ⟨0, _⟩ => mut9ConeChunk_0
  | ⟨1, _⟩ => mut9ConeChunk_1

def W_Mut9_C5Cone (w : Word) : Prop := ∃ c : Fin 2, ∃ ns ∈ mut9ConeChunk c, w = decWord ns
def B_Mut9_C5Cone (w : Word) : Prop := ∃ c : Fin 2, ∃ ns ∈ mut9ConeChunk c, w = invWord (decWord ns)

def mut9K3U : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 3, .neg 5, .pos 1]
  | ⟨1, _⟩ => [.pos 3, .neg 5, .pos 1, .pos 1, .pos 1, .pos 35, .neg 20, .neg 28, .pos 1, .pos 20, .neg 27, .neg 42, .neg 1]
  | ⟨2, _⟩ => [.pos 3, .neg 5, .pos 1, .pos 1, .pos 1, .pos 20, .neg 27, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 47, .pos 1]

def mut9K3V : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 20, .neg 27, .neg 1, .neg 1, .neg 1, .pos 5, .neg 3]
  | ⟨1, _⟩ => [.pos 63, .pos 42, .pos 27, .neg 20, .neg 1, .pos 28, .pos 20, .neg 35, .neg 1, .pos 48, .pos 35, .neg 20, .neg 28, .neg 1, .pos 36, .pos 28, .pos 20, .neg 15, .neg 43, .pos 1, .pos 15, .neg 23, .neg 31, .neg 56, .pos 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 44, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .pos 1, .pos 23, .neg 33, .neg 40, .neg 53, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 53, .pos 40, .pos 33, .neg 23, .neg 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 44, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .pos 1, .pos 23, .neg 33, .neg 40, .neg 60, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 60, .pos 40, .pos 33, .neg 23, .neg 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 44, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .pos 1, .pos 23, .neg 33, .neg 40, .neg 53, .pos 1, .pos 40, .pos 33, .neg 23, .neg 1, .neg 1, .neg 1, .pos 51, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 23, .neg 33, .neg 40, .pos 1, .pos 33, .neg 39, .neg 59, .neg 71, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 71, .pos 59, .pos 39, .neg 33, .neg 1, .pos 40, .pos 33, .neg 23, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 51, .pos 1, .pos 1, .pos 1, .pos 23, .neg 33, .neg 40, .neg 1, .pos 53, .pos 40, .pos 33, .neg 23, .neg 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 44, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .pos 1, .pos 23, .neg 33, .neg 40, .neg 60, .pos 1, .pos 40, .pos 33, .neg 23, .neg 1, .neg 1, .neg 1, .pos 5, .neg 3]
  | ⟨2, _⟩ => [.pos 63, .pos 42, .pos 27, .neg 20, .neg 1, .pos 28, .pos 20, .neg 35, .neg 1, .pos 48, .pos 35, .neg 20, .neg 28, .neg 1, .pos 36, .pos 28, .pos 20, .neg 15, .neg 43, .pos 1, .pos 15, .neg 23, .neg 31, .neg 56, .pos 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 5, .neg 3]

section
set_option maxRecDepth 8192
private theorem mut9ConeChunk_0_ok : mut9ConeChunk_0.all checkPdNatWord = true := by rfl
private theorem mut9ConeChunk_1_ok : mut9ConeChunk_1.all checkPdNatWord = true := by rfl

private theorem mut9ConeChunk_all_ok : ∀ c : Fin 2, (mut9ConeChunk c).all checkPdNatWord = true
  | ⟨0, _⟩ => mut9ConeChunk_0_ok
  | ⟨1, _⟩ => mut9ConeChunk_1_ok

private theorem mut9K3_diag : ∀ i : Fin 3, W_Mut9_C5Cone (mut9K3U i ++ mut9K3V i)
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, mut9ConeChunk_0[9]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨1, by decide⟩, mut9ConeChunk_1[17]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨1, by decide⟩, mut9ConeChunk_1[6]'(by decide), List.getElem_mem (by decide), by rfl⟩

private theorem mut9K3_upper : ∀ i j : Fin 3, i.val < j.val → B_Mut9_C5Cone (mut9K3U i ++ mut9K3V j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  dsimp only at hij
  have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨1, by decide⟩, mut9ConeChunk_1[18]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨1, by decide⟩, mut9ConeChunk_1[2]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨1, by decide⟩, mut9ConeChunk_1[1]'(by decide), List.getElem_mem (by decide), by rfl⟩
end

/-- `[机证]` THREE-FAMILY REAL CLOSED-UTLC CAUSAL-CONE `K_3` OBSTRUCTION:
    All three concrete closed-UTLC minimal causal cones —
      (1) `utNestLK4D5E1` (`173` steps, `74` pos / `74` neg = `148` words),
      (2) `utMut9_MixL3R4_Dkeep1` (`103` steps, `39` pos / `39` neg = `78` words),
      (3) `utNestLK4D5E2` (`157` steps, `71` pos / `71` neg = `142` words) —
    contain pure-kernel certified triangular `K_3`s (`HasTriangularK3`), blocking EVERY valid
    reduction schedule reaching their target subgraphs from staying triangle-free! -/
theorem theorem_three_real_utlc_causal_cones_contain_K3 (K : Type) [OrderedFieldK K] :
    (∀ w, W_Mut9_C5Cone w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Mut9_C5Cone w → ValidWord w ∧ ¬ inPd w) ∧
    HasTriangularK3 W_H7_Cone B_H7_Cone ∧
    HasTriangularK3 W_Mut9_C5Cone B_Mut9_C5Cone ∧
    HasTriangularK3 W_E2_Cone B_E2_Cone ∧
    (∀ W_tr B_tr, (∀ w, W_E2_Cone w → W_tr w) → (∀ w, B_E2_Cone w → B_tr w) →
      (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_tr B_tr)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hpd := pd_of_checkPdNatWord (List.all_eq_true.mp (mut9ConeChunk_all_ok c) ns hmem)
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hpd := pd_of_checkPdNatWord (List.all_eq_true.mp (mut9ConeChunk_all_ok c) ns hmem)
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩
  · refine ⟨fun i => h7U ⟨i.val, by omega⟩, fun i => h7V ⟨i.val, by omega⟩,
      fun i => h7_W_in_H7_Cone ⟨i.val, by omega⟩, ?_⟩
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    dsimp only at hij
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h7_B_in_H7_Cone 0 1 (Or.inl ⟨rfl, rfl⟩)
    · exact h7_B_in_H7_Cone 0 2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact h7_B_in_H7_Cone 1 2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  · exact ⟨mut9K3U, mut9K3V, mut9K3_diag, mut9K3_upper⟩
  · let idx3 : Fin 3 → Fin 7 := fun i =>
      match i.val with
      | 0 => ⟨0, by decide⟩
      | 1 => ⟨2, by decide⟩
      | _ => ⟨6, by decide⟩
    refine ⟨fun i => e2U (idx3 i), fun i => e2V (idx3 i), fun i => e2_W_in_E2_Cone (idx3 i), ?_⟩
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    dsimp only at hij
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact e2_B_in_E2_Cone 0 2 (Or.inl ⟨rfl, rfl⟩)
    · exact e2_B_in_E2_Cone 0 6 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · exact e2_B_in_E2_Cone 2 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
  · intro W_tr B_tr hW hB
    exact (theorem_H7E2_universal_lower_bounds K W_tr B_tr e2U e2V
      (fun i => hW _ (e2_W_in_E2_Cone i)) (fun i j he => hB _ (e2_B_in_E2_Cone i j he))).1

-- ============================================================================
-- SECTION 9: UNIFIED TRACK 53E MASTER THEOREM
-- ============================================================================

/-- `[机证]` UNIFIED TRACK 53E MASTER THEOREM OVER EVERY `[OrderedFieldK K]`:
    Combines:
      1. Universal `r_+ = r_NFA` equivalence (`theorem_nonneg_iff_nfa`),
      2. Exact tight `r_K = 3 < 4 = r_+ = r_NFA` across ALL FOUR tiers of `utNestLK4D5E1(1464)`
         (`H7_alone`, `H7_sym`, `H7_cone`, AND the ENTIRE UNFILTERED 998-word `Full_1464`!),
      3. Brand-new second 32-cell closed-UTLC family `utNestLK4D5E2(1681)` (`E2_alone` exact `3 < 4`,
         `E2_sym` 28-word exact `3 < 4`, and `E2_cone` 142-word `K_3` + `H_7^(E2)` lower bounds),
      4. Three-family closed-UTLC causal-cone `K_3` obstruction (`utNestLK4D5E1`, `utMut9`, `utNestLK4D5E2`)! -/
theorem track53e_master (K : Type) [OrderedFieldK K] :
    (∀ r W B, (∃ nn : NonNegLinearRep K r, NonNegPromiseCertifies nn W B) ↔
              (∃ A : PromiseSafeNFA r, NFAPromiseCertifies A W B)) ∧
    -- Pillar 1: ALL FOUR tiers of utNestLK4D5E1(1464) exact r_K = 3 < 4 = r_+ = r_NFA!
    (SignedPromiseCertifies (chen2Rep3Gen K c2AloneX c2AloneY c2AloneZ) W_H7_Alone B_H7_Alone ∧
     NFAPromiseCertifies h7AloneNFA4 W_H7_Alone B_H7_Alone) ∧
    (SignedPromiseCertifies (chen2Rep3Gen K c2SymX c2SymY c2SymZ) W_H7_Sym B_H7_Sym ∧
     NFAPromiseCertifies h7SymNFA4 W_H7_Sym B_H7_Sym) ∧
    (SignedPromiseCertifies (chen2Rep3Gen K c2ConeX c2ConeY c2ConeZ) W_H7_Cone B_H7_Cone ∧
     NFAPromiseCertifies h7ConeNFA4 W_H7_Cone B_H7_Cone) ∧
    ((∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Full1464 B_Full1464) ∧
     SignedPromiseCertifies (full1464Rep3 K) W_Full1464 B_Full1464 ∧
     (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_Full1464 B_Full1464) ∧
     NonNegPromiseCertifies (nfaToNonNeg K full1464NFA4) W_Full1464 B_Full1464 ∧
     (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_Full1464 B_Full1464) ∧
     NFAPromiseCertifies full1464NFA4 W_Full1464 B_Full1464) ∧
    -- Pillar 2: Brand-new utNestLK4D5E2(1681) exact 3 < 4 on E2_alone & E2_sym + E2_cone lower bounds!
    ((∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_E2_Sym B_E2_Sym) ∧
     SignedPromiseCertifies (chen2Rep3Gen K c2E2SymX c2E2SymY c2E2SymZ) W_E2_Sym B_E2_Sym ∧
     (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_E2_Sym B_E2_Sym) ∧
     NonNegPromiseCertifies (nfaToNonNeg K e2SymNFA4) W_E2_Sym B_E2_Sym ∧
     (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_E2_Sym B_E2_Sym) ∧
     NFAPromiseCertifies e2SymNFA4 W_E2_Sym B_E2_Sym) ∧
    -- Pillar 3: Three real closed-UTLC causal cones all contain K_3!
    (HasTriangularK3 W_H7_Cone B_H7_Cone ∧
     HasTriangularK3 W_Mut9_C5Cone B_Mut9_C5Cone ∧
     HasTriangularK3 W_E2_Cone B_E2_Cone) := by
  have h1 := theorem_H7_alone_exact_3_vs_4 K
  have h2 := theorem_H7_sym_exact_3_vs_4 K
  have h3 := theorem_H7_cone_exact_3_vs_4 K
  have h4 := theorem_Full1464_exact_rK_3_vs_rplus_rNFA_4 K
  have h5 := theorem_E2_sym_exact_3_vs_4 K
  have h6 := theorem_three_real_utlc_causal_cones_contain_K3 K
  exact ⟨fun r W B => theorem_nonneg_iff_nfa K r W B,
    ⟨h1.2.2.2.2.1, h1.2.2.2.2.2.2.2.2⟩,
    ⟨h2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2⟩,
    ⟨h3.2.2.2.2.1, h3.2.2.2.2.2.2.2.2⟩,
    ⟨h4.2.2.2.2.1, h4.2.2.2.2.2.1, h4.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.1,
     h4.2.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.2⟩,
    ⟨h5.2.2.2.2.1, h5.2.2.2.2.2.1, h5.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.1,
     h5.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2⟩,
    ⟨h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1⟩⟩

end Track53E
