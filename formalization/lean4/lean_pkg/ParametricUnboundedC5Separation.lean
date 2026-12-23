/-
  Track 50E:
    Pillar 1 — Universal Unbounded Real Closed-UTLC Signed-vs-Nonnegative Rank Separation
               (`∀ k ≥ 1, r_K = 2*k < 3*k = r_+ = r_NFA`) Directly on the Dynamic S8S10 Reducer
               & Disjoint-Union Constant-Rank Collapse Audit:
                 * Pillar 1A (`[证伪]` / `[机证]`): Closed parallel pairing `utParNestL k`
                   (`k` disjoint copies of `nest_L_k3_d4` on pairwise-disjoint non-`{±1}`
                   timestamp alphabets without cross-block negative words) does NOT lift
                   `2 < 3` to `2k < 3k`: `theorem_disjoint_union_collapses_to_constant_rank`
                   proves that any disjoint union of `k` blocks certified by block-supported
                   2D signed Parikh WFAs and `{±1}`-self-looping 3-state NFAs collapses back
                   to constant `r_K = 2 < 3 = r_+ = r_NFA` independent of `k`.
                 * Pillar 1B (`[机证]`): Universal all-`k` dynamic S8S10 realization of the
                   `k`-fold join `Join^k C_5` inside `(W_reach tr, B_reach tr)` on the concrete
                   closed UTLC family `utTowerB2Sol (10 * k + 1)`:
                     - Exact quadratic trace `NetSteps (compileUTerm (utTowerB2Sol (10 * k + 1)))
                       (200 * k^2 + 90 * k + 6) tr stEnd` with `tr.length = 5 * k * (5 * k + 1)`,
                     - Unique stage-marker invariant (`r_s = st.nextTs + 2` appears ONCE in its
                       own bead word and ZERO times in every other Target-Rung bead word!),
                     - Exact `2k`-dim signed `repJoinMarked K k` + embedded `K_{2k}` lower bound
                       (`r_K = 2*k` over EVERY field `K`),
                     - Exact `3k`-state `nfaJoinMarked k` + chromatic lower bound
                       `chi(Join^k C_5) = 3*k` (`r_+ = r_NFA = 3*k` over EVERY ordered field `K`)!

    Pillar 2 — Zero-Ancestor Involution `C_5 => K_3` Obstruction & Certified Non-`B_3`
               (Zero-Church-Numeral) `D5R_B3_Dkeep1_cbac` Step-331 Dichotomy:
                 * Universal algebraic `theorem_involution_shared_c5_forces_k3`: for EVERY
                   involution-symmetric promise (`∀ w, B w ↔ W (invWord w)` — which holds
                   automatically for EVERY full dynamic S8S10 trace `(W_reach tr, B_reach tr)`),
                   ANY shared-endpoint Type-II `C_5` (`u 3 = u 1 ∧ v 4 = v 1`) unconditionally
                   induces a full triangular `K_3` clique on the inverses of those 6 core words
                   alone (`r_K >= 3`, ZERO extra ancestors needed!).
                 * Applied directly to Sprint 48E's 8-word crown jewel `(W5_NestL873, B5_NestL873)`,
                   proving its 8-word involution closure ALONE forces `r_K >= 3`.
                 * Pure-kernel certified brand-new non-`B_3` (0 Church numerals!) 24-cell closed
                   UTLC witness `utD5R_Dkeep1` at FIFO step 331 (0 diffs vs exact RationalNet):
                     - Exact sub-promise separation `r_K(W5_Dk; B5_Dk) = 2 < 3 = r_+ = r_NFA`
                       via explicit 6-letter 2D signed Parikh WFA and explicit 3-state NFA,
                     - Simultaneous zero-ancestor involution-closure collapse `r_K >= 3`!

  Standalone Init-only Lean 4.24.0 formalization (zero extra dependencies, zero placeholders).
-/

namespace Track50E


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

-- Exact Free-Reduction Algebra (1-to-1 with S8S10 wire concatenation)

def freeReduceAux : Word → Word → Word
  | [], acc => acc.reverse
  | a :: rest, [] => freeReduceAux rest [a]
  | a :: rest, b :: bs =>
      if a = b.inv then freeReduceAux rest bs
      else freeReduceAux rest (a :: b :: bs)

def catWord (u v : Word) : Word :=
  match u with
  | [] => v
  | _ :: _ =>
    match v with
    | [] => u
    | _ :: _ => freeReduceAux (u ++ v) []

theorem catWord_nil_left (v : Word) : catWord [] v = v := rfl
theorem catWord_nil_right : ∀ u : Word, catWord u [] = u
  | [] => rfl
  | _ :: _ => rfl

theorem freeReduceAux_valid : ∀ (w acc : Word),
    ValidWord w → ValidWord acc → ValidWord (freeReduceAux w acc)
  | [], acc, _, hacc => by
      intro x hx
      exact hacc x (List.mem_reverse.mp hx)
  | a :: rest, [], hw, _ => by
      exact freeReduceAux_valid rest [a]
        (fun x hx => hw x (List.mem_cons_of_mem _ hx))
        (fun x hx => by
          rcases List.mem_singleton.mp hx with rfl
          exact hw x (List.mem_cons_self ..))
  | a :: rest, b :: bs, hw, hacc => by
      unfold freeReduceAux
      by_cases h : a = b.inv
      · simp only [h, ite_true]
        exact freeReduceAux_valid rest bs
          (fun x hx => hw x (List.mem_cons_of_mem _ hx))
          (fun x hx => hacc x (List.mem_cons_of_mem _ hx))
      · simp only [h, ite_false]
        exact freeReduceAux_valid rest (a :: b :: bs)
          (fun x hx => hw x (List.mem_cons_of_mem _ hx))
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hw x (List.mem_cons_self ..)
            · exact hacc x hx')

theorem catWord_valid {u v : Word} (hu : ValidWord u) (hv : ValidWord v) :
    ValidWord (catWord u v) := by
  cases u with
  | nil => exact hv
  | cons a as =>
    cases v with
    | nil => exact hu
    | cons b bs =>
      exact freeReduceAux_valid ((a :: as) ++ (b :: bs)) [] (validWord_append hu hv) (fun _ h => nomatch h)

theorem evalWord_freeReduceAux : ∀ (w acc : Word) (s : Stack),
    ValidStack s → ValidWord w → ValidWord acc →
    evalWord (freeReduceAux w acc) s = evalWord w (evalWord acc.reverse s)
  | [], acc, s, _, _, _ => by simp [freeReduceAux, evalWord]
  | a :: rest, [], s, hs, hw, _ => by
      have ha := hw a (List.mem_cons_self ..)
      have hrest : ValidWord rest := fun x hx => hw x (List.mem_cons_of_mem _ hx)
      have h1 : ValidWord [a] := fun x hx => by
        rcases List.mem_singleton.mp hx with rfl; exact ha
      simpa [freeReduceAux, evalWord] using evalWord_freeReduceAux rest [a] s hs hrest h1
  | a :: rest, b :: bs, s, hs, hw, hacc => by
      have ha := hw a (List.mem_cons_self ..)
      have hb := hacc b (List.mem_cons_self ..)
      have hrest : ValidWord rest := fun x hx => hw x (List.mem_cons_of_mem _ hx)
      have hbs : ValidWord bs := fun x hx => hacc x (List.mem_cons_of_mem _ hx)
      have hbsRev : ValidWord bs.reverse := fun x hx => hbs x (List.mem_reverse.mp hx)
      unfold freeReduceAux
      by_cases h : a = b.inv
      · simp only [h, ite_true]
        rw [evalWord_freeReduceAux rest bs s hs hrest hbs]
        simp only [List.reverse_cons, evalWord_append, evalWord]
        rw [stepLetter_inv_left hb (evalWord_valid hbsRev hs)]
      · simp only [h, ite_false]
        have hacc' : ValidWord (a :: b :: bs) := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ha
          · exact hacc x hx'
        rw [evalWord_freeReduceAux rest (a :: b :: bs) s hs hrest hacc']
        simp only [List.reverse_cons, evalWord_append, evalWord]

theorem evalWord_catWord {u v : Word} {s : Stack}
    (hs : ValidStack s) (hu : ValidWord u) (hv : ValidWord v) :
    evalWord (catWord u v) s = evalWord v (evalWord u s) := by
  cases u with
  | nil => rfl
  | cons a as =>
    cases v with
    | nil => rfl
    | cons b bs =>
      unfold catWord
      rw [evalWord_freeReduceAux ((a :: as) ++ (b :: bs)) [] s hs (validWord_append hu hv) (fun _ h => nomatch h)]
      simp [evalWord, evalWord_append]

def IsReduced : Word → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b ≠ a.inv ∧ IsReduced (b :: rest)

theorem isReduced_tail {a : SignedLetter} {w : Word} (h : IsReduced (a :: w)) : IsReduced w := by
  cases w with
  | nil => trivial
  | cons b rest => exact h.2

theorem isReduced_append_right {u v : Word} (h : IsReduced (u ++ v)) : IsReduced v := by
  induction u with
  | nil => exact h
  | cons a rest ih => exact ih (isReduced_tail h)

def BoundaryOk : Word → Word → Prop
  | b :: _, a :: _ => a ≠ b.inv
  | _, _ => True

theorem freeReduceAux_of_reduced : ∀ (w acc : Word),
    IsReduced w → BoundaryOk acc w →
    freeReduceAux w acc = acc.reverse ++ w
  | [], acc, _, _ => by simp [freeReduceAux]
  | a :: rest, [], hw, _ => by
      unfold freeReduceAux
      have hmid : BoundaryOk [a] rest := by
        cases rest with
        | nil => trivial
        | cons c cs => exact hw.1
      rw [freeReduceAux_of_reduced rest [a] (isReduced_tail hw) hmid]
      simp
  | a :: rest, b :: bs, hw, hbd => by
      have hne : a ≠ b.inv := hbd
      unfold freeReduceAux
      simp only [hne, ite_false]
      have hmid : BoundaryOk (a :: b :: bs) rest := by
        cases rest with
        | nil => trivial
        | cons d ds => exact hw.1
      rw [freeReduceAux_of_reduced rest (a :: b :: bs) (isReduced_tail hw) hmid]
      simp [List.append_assoc]

theorem catWord_append_of_reduced {u v : Word}
    (hu : IsReduced u) (hv : IsReduced v)
    (hbd : ∀ a b u' v', u = u' ++ [a] → v = b :: v' → b ≠ a.inv) :
    catWord u v = u ++ v ∧ IsReduced (u ++ v) := by
  have hred : IsReduced (u ++ v) := by
    induction u with
    | nil => exact hv
    | cons x xs ih =>
      cases xs with
      | nil =>
        cases v with
        | nil => trivial
        | cons y ys => exact ⟨hbd x y [] ys rfl rfl, hv⟩
      | cons x2 xs2 =>
        refine ⟨hu.1, ih hu.2 (fun a b u' v' hu' hv' => hbd a b (x :: u') v' (by simp [hu']) hv')⟩
  refine ⟨?_, hred⟩
  cases u with
  | nil => rfl
  | cons x xs =>
    cases v with
    | nil => simp [catWord]
    | cons y ys =>
      unfold catWord
      simpa using freeReduceAux_of_reduced ((x :: xs) ++ (y :: ys)) [] hred trivial

theorem isReduced_invWord : ∀ {w : Word}, IsReduced w → IsReduced (invWord w)
  | [], _ => trivial
  | [a], _ => by simp [invWord, IsReduced]
  | a :: b :: rest, h => by
      have hrec : IsReduced (invWord (b :: rest)) := isReduced_invWord h.2
      rw [invWord_cons]
      have hbd : ∀ x y u' v', invWord (b :: rest) = u' ++ [x] → [a.inv] = y :: v' → y ≠ x.inv := by
        intro x y u' v' hu' hv'
        have hy : y = a.inv := by cases hv'; rfl
        rw [invWord_cons] at hu'
        have hx : x = b.inv := by
          have := List.append_inj_right' hu' rfl
          cases this; rfl
        subst hy; subst hx
        rw [SignedLetter.inv_inv]
        intro heq
        apply h.1
        exact heq.symm
      exact (catWord_append_of_reduced hrec (v := [a.inv]) trivial hbd).2

theorem evalWord_inv_lt_iff {wa wb : Word} (hwa : ValidWord wa) (hwb : ValidWord wb) :
    ptLt (evalWord wb [0]) (evalWord wa [0]) ↔
      ptLt [0] (evalWord (catWord wa (invWord wb)) [0]) := by
  have h0 : ValidStack [0] := trivial
  have hva : ValidStack (evalWord wa [0]) := evalWord_valid hwa h0
  have hvb : ValidStack (evalWord wb [0]) := evalWord_valid hwb h0
  have hinv : ValidWord (invWord wb) := invWord_valid hwb
  rw [evalWord_catWord h0 hwa hinv]
  constructor
  · intro hlt
    have h1 := evalWord_strictMono hinv hvb hva hlt
    rwa [evalWord_inv_left hwb h0] at h1
  · intro hlt
    have h1 := evalWord_strictMono hwb h0 (evalWord_valid hinv hva) hlt
    rwa [evalWord_inv_right hwb hva] at h1

theorem evalWord_inv_gt_iff {wa wb : Word} (hwa : ValidWord wa) (hwb : ValidWord wb) :
    ptLt (evalWord wa [0]) (evalWord wb [0]) ↔
      ptLt (evalWord (catWord wa (invWord wb)) [0]) [0] := by
  have h0 : ValidStack [0] := trivial
  have hva : ValidStack (evalWord wa [0]) := evalWord_valid hwa h0
  have hvb : ValidStack (evalWord wb [0]) := evalWord_valid hwb h0
  have hinv : ValidWord (invWord wb) := invWord_valid hwb
  rw [evalWord_catWord h0 hwa hinv]
  constructor
  · intro hlt
    have h1 := evalWord_strictMono hinv hva hvb hlt
    rwa [evalWord_inv_left hwb h0] at h1
  · intro hlt
    have h1 := evalWord_strictMono hwb (evalWord_valid hinv hva) h0 hlt
    rwa [evalWord_inv_right hwb hva] at h1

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

-- ============================================================================
-- SECTION 3: UNBOUNDED DYNAMIC S8S10 INTERACTION-NET REDUCER & SOLITON MACROS
-- ============================================================================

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

def utBPoly : UTerm :=
  .lam (.lam (.lam
    (.app (.lam (.app (.lam (.app (.var 1) (.var 2))) (.var 0)))
          (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.var 0)))) (.var 0))))))

/-- Minimal 12-cell closed-UTLC eraser-guarded soliton combinator
    `B2_sol = λa b. (λf. (λ_. f) f) (λc. b (a c))`. -/
def utB2Sol : UTerm :=
  .lam (.lam
    (.app (.lam (.app (.lam (.var 1)) (.var 0)))
          (.lam (.app (.var 1) (.app (.var 2) (.var 0))))))

/-- Right-associated tower `Tower(B2_sol, n + 1) = B2_sol (B2_sol (... B2_sol))`. -/
def utTowerB2Sol : Nat → UTerm
  | 0 => utB2Sol
  | n + 1 => .app utB2Sol (utTowerB2Sol n)

def utTswap (d : Nat) : UTerm := .app (utDriverR d) utB3
def utTpoly (d : Nat) : UTerm := .app (utDriverR d) utBPoly

theorem utB2Sol_isClosed : utB2Sol.isClosed 0 = true := rfl
theorem utB3_isClosed : utB3.isClosed 0 = true := rfl
theorem utBPoly_isClosed : utBPoly.isClosed 0 = true := rfl

theorem utDriverR_isClosed (d : Nat) : (utDriverR d).isClosed 0 = true := by
  cases d with
  | zero => rfl
  | succ n =>
    unfold utDriverR
    change (utDriverR.go (n + 1)).isClosed 1 = true
    have hgo : ∀ k : Nat, (utDriverR.go k).isClosed 1 = true := by
      intro k
      induction k with
      | zero => rfl
      | succ k' ih =>
        change (match Nat.blt 0 1 with | true => (utDriverR.go k').isClosed 1 | false => false) = true
        rw [ih]; rfl
    exact hgo (n + 1)

theorem utTowerB2Sol_isClosed : ∀ n : Nat, (utTowerB2Sol n).isClosed 0 = true
  | 0 => utB2Sol_isClosed
  | n + 1 => by simp [utTowerB2Sol, UTerm.isClosed, utB2Sol_isClosed, utTowerB2Sol_isClosed n]

theorem utTswap_isClosed (d : Nat) : (utTswap d).isClosed 0 = true := by
  simp [utTswap, UTerm.isClosed, utDriverR_isClosed d, utB3_isClosed]

theorem utTpoly_isClosed (d : Nat) : (utTpoly d).isClosed 0 = true := by
  simp [utTpoly, UTerm.isClosed, utDriverR_isClosed d, utBPoly_isClosed]

inductive CellKind where
  | lam | app | dupPos | dupNeg | eraPos | eraNeg | nfrcPos | nfrcNeg
  deriving DecidableEq, Repr

structure Cell where
  kind : CellKind
  word : Word
  deriving DecidableEq, Repr

inductive PortRef where
  | root
  | cell (id port : Nat)
  deriving DecidableEq, Repr

def PortRef.idOpt : PortRef → Option Nat
  | .root => none
  | .cell id _ => some id

def PortRef.ltBound (p : PortRef) (b : Nat) : Prop :=
  match p with
  | .root => True
  | .cell id _ => id < b

def PortRef.notIn (p : PortRef) (xs : List Nat) : Prop :=
  match p with
  | .root => True
  | .cell id _ => id ∉ xs

structure NetState where
  nid : Nat
  nextTs : Nat
  nodes : Nat → Option Cell
  mate : PortRef → Option (PortRef × Word)

def NetState.empty : NetState :=
  { nid := 0, nextTs := 2, nodes := fun _ => none, mate := fun _ => none }

def fnSet {α β : Type} [DecidableEq α] (f : α → Option β) (k : α) (v : Option β) : α → Option β :=
  fun x => if x = k then v else f x

def wireLink (m : PortRef → Option (PortRef × Word)) (a b : PortRef) (w : Word) :
    PortRef → Option (PortRef × Word) :=
  if a = b then m
  else fnSet (fnSet m a (some (b, w))) b (some (a, invWord w))

def allocCell (st : NetState) (k : CellKind) (w : Word := []) : Nat × NetState :=
  (st.nid, { st with nid := st.nid + 1, nodes := fnSet st.nodes st.nid (some ⟨k, w⟩) })

def linkState (st : NetState) (a b : PortRef) (w : Word) : NetState :=
  { st with mate := wireLink st.mate a b w }

def shiftWord : Nat → Word
  | 0 => []
  | n + 1 => .neg 1 :: shiftWord n

def popVar : List (Nat × (PortRef × Nat)) → Nat → Option (PortRef × Nat) × List (Nat × (PortRef × Nat))
  | [], _ => (none, [])
  | (k, v) :: rest, target =>
      if k = target then (some v, rest)
      else
        let (res, rest') := popVar rest target
        (res, (k, v) :: rest')

def lookupVar : List (Nat × (PortRef × Nat)) → Nat → Option (PortRef × Nat)
  | [], _ => none
  | (k, v) :: rest, target => if k = target then some v else lookupVar rest target

def filterNotIn (va : List (Nat × (PortRef × Nat))) :
    List (Nat × (PortRef × Nat)) → List (Nat × (PortRef × Nat))
  | [] => []
  | kv :: rest =>
      match lookupVar va kv.1 with
      | none => kv :: filterNotIn va rest
      | some _ => filterNotIn va rest

def mergeAppVars (vf : List (Nat × (PortRef × Nat))) :
    List (Nat × (PortRef × Nat)) → List (Nat × (PortRef × Nat)) → NetState →
    List (Nat × (PortRef × Nat)) × NetState
  | [], vsAcc, st => (vsAcc, st)
  | (j, (p, k)) :: rest, vsAcc, st =>
      match lookupVar vf j with
      | some (q, h) =>
          let (d, s1) := allocCell st .dupNeg (shiftWord j)
          let s2 := linkState (linkState s1 (.cell d 1) q (shiftWord h)) (.cell d 2) p (shiftWord k)
          mergeAppVars vf rest ((j, (.cell d 0, 0)) :: vsAcc) s2
      | none =>
          mergeAppVars vf rest ((j, (p, k)) :: vsAcc) st

inductive CompileOut where
  | port (p : PortRef)
  | fvar (u : Nat)

/-- Direct 1-to-1 S8S10 closed-UTLC net compiler (identical to `Main/colors.py` without temp chains). -/
def compileDirect : UTerm → NetState → CompileOut × List (Nat × (PortRef × Nat)) × NetState
  | .var u, st => (.fvar u, [], st)
  | .lam body, st =>
      let (res, vs, st1) := compileDirect body st
      let (i, st2) := allocCell st1 .lam []
      match res with
      | .port bPort =>
          let st3 := linkState st2 (.cell i 2) bPort []
          let (opt0, vsRest) := popVar vs 0
          let vsOut := vsRest.map (fun kv => (kv.1 - 1, (kv.2.1, kv.2.2 + 1)))
          match opt0 with
          | some (p, k) => (.port (.cell i 0), vsOut, linkState st3 (.cell i 1) p (shiftWord k))
          | none =>
              let (e, stE) := allocCell st3 .eraNeg []
              (.port (.cell i 0), vsOut, linkState stE (.cell i 1) (.cell e 0) [])
      | .fvar 0 =>
          let st3 := linkState st2 (.cell i 2) (.cell i 1) []
          let vsOut := vs.map (fun kv => (kv.1 - 1, (kv.2.1, kv.2.2 + 1)))
          (.port (.cell i 0), vsOut, st3)
      | .fvar (u + 1) =>
          let vs1 := (u + 1, (.cell i 2, 0)) :: vs
          let (opt0, vsRest) := popVar vs1 0
          let vsOut := vsRest.map (fun kv => (kv.1 - 1, (kv.2.1, kv.2.2 + 1)))
          match opt0 with
          | some (p, k) => (.port (.cell i 0), vsOut, linkState st2 (.cell i 1) p (shiftWord k))
          | none =>
              let (e, stE) := allocCell st2 .eraNeg []
              (.port (.cell i 0), vsOut, linkState stE (.cell i 1) (.cell e 0) [])
  | .app fn arg, st =>
      let (rF, vf0, st1) := compileDirect fn st
      let (rA, va0, st2) := compileDirect arg st1
      let (i, st3) := allocCell st2 .app []
      let (vf, st4) := match rF with
        | .port pF => (vf0, linkState st3 (.cell i 0) pF [])
        | .fvar uF => ((uF, (.cell i 0, 0)) :: vf0, st3)
      let (va, st5) := match rA with
        | .port pA => (va0, linkState st4 (.cell i 1) pA [])
        | .fvar uA => ((uA, (.cell i 1, 0)) :: va0, st4)
      let vsInit := filterNotIn va vf
      let (vsFinal, stFinal) := mergeAppVars vf va vsInit st5
      (.port (.cell i 2), vsFinal, stFinal)

def compileUTerm (t : UTerm) : NetState :=
  let (r, _, st1) := compileDirect t NetState.empty
  let (k, st2) := allocCell st1 .nfrcNeg []
  let st3 := linkState st2 .root (.cell k 1) []
  match r with
  | .port p => linkState st3 (.cell k 0) p []
  | .fvar _ => st3

-- Clean node/wire assertions & framing helpers:
def HasNode (st : NetState) (id : Nat) (c : Cell) : Prop :=
  id < st.nid ∧ st.nodes id = some c

def HasWire (st : NetState) (a b : PortRef) (w : Word) : Prop :=
  a ≠ b ∧ a.ltBound st.nid ∧ b.ltBound st.nid ∧
  st.mate a = some (b, w) ∧ st.mate b = some (a, invWord w)

theorem HasWire.symm {st : NetState} {a b : PortRef} {w : Word} (h : HasWire st a b w) :
    HasWire st b a (invWord w) :=
  ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2, by rw [invWord_invWord]; exact h.2.2.2.1⟩

theorem HasWire.det {st : NetState} {a b1 b2 : PortRef} {w1 w2 : Word}
    (h1 : HasWire st a b1 w1) (h2 : HasWire st a b2 w2) : b1 = b2 ∧ w1 = w2 := by
  have heq := h1.2.2.2.1.symm.trans h2.2.2.2.1
  cases heq
  exact ⟨rfl, rfl⟩

theorem HasWire.ne_of_mate_ne {st : NetState} {a b p q : PortRef} {w1 w2 : Word}
    (h1 : HasWire st a b w1) (h2 : HasWire st p q w2) (hbq : b ≠ q) : a ≠ p := by
  intro rfl
  exact hbq (HasWire.det h1 h2).1

theorem fnSet_eq {α β : Type} [DecidableEq α] (f : α → Option β) (k : α) (v : Option β) :
    fnSet f k v k = v := by simp [fnSet]

theorem fnSet_ne {α β : Type} [DecidableEq α] (f : α → Option β) {k x : α} (v : Option β) (h : x ≠ k) :
    fnSet f k v x = f x := by simp [fnSet, h]

theorem wireLink_left {m : PortRef → Option (PortRef × Word)} {a b : PortRef} (hab : a ≠ b) (w : Word) :
    wireLink m a b w a = some (b, w) := by
  unfold wireLink
  simp [hab, fnSet]

theorem wireLink_right {m : PortRef → Option (PortRef × Word)} {a b : PortRef} (hab : a ≠ b) (w : Word) :
    wireLink m a b w b = some (a, invWord w) := by
  unfold wireLink
  simp [hab, fnSet]

theorem wireLink_ne {m : PortRef → Option (PortRef × Word)} {a b x : PortRef} (w : Word)
    (hxa : x ≠ a) (hxb : x ≠ b) : wireLink m a b w x = m x := by
  unfold wireLink
  by_cases hab : a = b
  · simp [hab]
  · simp [hab, fnSet, hxa, hxb]

def clearCellPorts (m : PortRef → Option (PortRef × Word)) (id : Nat) : PortRef → Option (PortRef × Word) :=
  fnSet (fnSet (fnSet m (.cell id 0) none) (.cell id 1) none) (.cell id 2) none

theorem clearCellPorts_ne (m : PortRef → Option (PortRef × Word)) {id : Nat} {p : PortRef}
    (h : p.idOpt ≠ some id) : clearCellPorts m id p = m p := by
  unfold clearCellPorts
  have h0 : p ≠ .cell id 0 := fun heq => h (by subst heq; rfl)
  have h1 : p ≠ .cell id 1 := fun heq => h (by subst heq; rfl)
  have h2 : p ≠ .cell id 2 := fun heq => h (by subst heq; rfl)
  simp [fnSet, h0, h1, h2]

def eraseTwo (st : NetState) (i j : Nat) : NetState :=
  { st with
    nodes := fnSet (fnSet st.nodes i none) j none
    mate := clearCellPorts (clearCellPorts st.mate i) j }

def linkList (st : NetState) : List (PortRef × PortRef × Word) → NetState
  | [] => st
  | (a, b, w) :: rest => linkList (linkState st a b w) rest

def alloc2 (st : NetState) (k1 k2 : CellKind) (w1 w2 : Word) : NetState :=
  (allocCell (allocCell st k1 w1).2 k2 w2).2

def alloc4 (st : NetState) (k1 k2 k3 k4 : CellKind) (w1 w2 w3 w4 : Word) : NetState :=
  (allocCell (allocCell (allocCell (allocCell st k1 w1).2 k2 w2).2 k3 w3).2 k4 w4).2

def betaPost (st : NetState) (i j : Nat) (w : Word)
    (pL1 pL2 pA1 pA2 : PortRef) (wL1 wL2 wA1 wA2 : Word) : NetState :=
  let v := catWord [.pos st.nextTs] w
  let st0 := { eraseTwo st i j with nextTs := st.nextTs + 1 }
  linkList st0 [(pL1, pA1, catWord (invWord wL1) (catWord v wA1)),
                (pL2, pA2, catWord (invWord wL2) (catWord v wA2))]

def dupLamArcs (b : Nat) (w wL1 wL2 wN1 wN2 : Word) (pL1 pL2 pN1 pN2 : PortRef) :
    List (PortRef × PortRef × Word) :=
  [ (.cell b 0, pN1, catWord w wN1),
    (.cell (b + 1) 0, pN2, catWord w wN2),
    (.cell (b + 2) 0, pL1, wL1),
    (.cell (b + 3) 0, pL2, wL2),
    (.cell (b + 2) 1, .cell b 1, []),
    (.cell (b + 2) 2, .cell (b + 1) 1, []),
    (.cell (b + 3) 1, .cell b 2, []),
    (.cell (b + 3) 2, .cell (b + 1) 2, []) ]

def dupLamPost (st : NetState) (i j : Nat) (wb w : Word)
    (pL1 pL2 pN1 pN2 : PortRef) (wL1 wL2 wN1 wN2 : Word) : NetState :=
  let vW := catWord (catWord wb (invWord w)) [.neg st.nextTs]
  let st0 := { eraseTwo st i j with nextTs := st.nextTs + 1 }
  linkList (alloc4 st0 .lam .lam .dupPos .dupNeg [] [] vW vW)
    (dupLamArcs st.nid w wL1 wL2 wN1 wN2 pL1 pL2 pN1 pN2)

def dupAppArcs (b : Nat) (w wP1 wP2 wA1 wA2 : Word) (pP1 pP2 pA1 pA2 : PortRef) :
    List (PortRef × PortRef × Word) :=
  [ (pP1, .cell b 0, catWord (invWord wP1) w),
    (pP2, .cell (b + 1) 0, catWord (invWord wP2) w),
    (.cell (b + 2) 0, pA1, wA1),
    (.cell (b + 3) 0, pA2, wA2),
    (.cell b 1, .cell (b + 2) 1, []),
    (.cell b 2, .cell (b + 3) 1, []),
    (.cell (b + 1) 1, .cell (b + 2) 2, []),
    (.cell (b + 1) 2, .cell (b + 3) 2, []) ]

def dupAppPost (st : NetState) (i j : Nat) (wa w : Word)
    (pP1 pP2 pA1 pA2 : PortRef) (wP1 wP2 wA1 wA2 : Word) : NetState :=
  let vW := catWord wa w
  linkList (alloc4 (eraseTwo st i j) .app .app .dupNeg .dupPos [] [] vW vW)
    (dupAppArcs st.nid w wP1 wP2 wA1 wA2 pP1 pP2 pA1 pA2)

def dupCommArcs (b : Nat) (w wP1 wP2 wN1 wN2 : Word) (pP1 pP2 pN1 pN2 : PortRef) :
    List (PortRef × PortRef × Word) :=
  [ (.cell b 0, pP1, wP1),
    (.cell (b + 1) 0, pP2, wP2),
    (.cell (b + 2) 0, pN1, wN1),
    (.cell (b + 3) 0, pN2, wN2),
    (.cell b 1, .cell (b + 2) 1, w),
    (.cell b 2, .cell (b + 3) 1, w),
    (.cell (b + 1) 1, .cell (b + 2) 2, w),
    (.cell (b + 1) 2, .cell (b + 3) 2, w) ]

def dupCommPost (st : NetState) (i j : Nat) (wa wb w : Word)
    (pP1 pP2 pN1 pN2 : PortRef) (wP1 wP2 wN1 wN2 : Word) : NetState :=
  let uW := catWord wb (invWord w)
  let vW := catWord wa w
  linkList (alloc4 (eraseTwo st i j) .dupNeg .dupNeg .dupPos .dupPos uW uW vW vW)
    (dupCommArcs st.nid w wP1 wP2 wN1 wN2 pP1 pP2 pN1 pN2)

def dupAnnPost (st : NetState) (i j : Nat) (w : Word)
    (pP1 pP2 pN1 pN2 : PortRef) (wP1 wP2 wN1 wN2 : Word) : NetState :=
  linkList (eraseTwo st i j)
    [(pP1, pN1, catWord (invWord wP1) (catWord w wN1)),
     (pP2, pN2, catWord (invWord wP2) (catWord w wN2))]

def eraTwoArcs (b : Nat) (p1 p2 : PortRef) (w1 w2 : Word) : List (PortRef × PortRef × Word) :=
  [ (.cell b 0, p1, w1), (.cell (b + 1) 0, p2, w2) ]

def eraTwoPost (st : NetState) (i j : Nat) (k1 k2 : CellKind)
    (p1 p2 : PortRef) (w1 w2 : Word) : NetState :=
  linkList (alloc2 (eraseTwo st i j) k1 k2 [] []) (eraTwoArcs st.nid p1 p2 w1 w2)

def commEmitWord (wa wb w : Word) (cmp : Sign3) : Word :=
  let z := catWord (catWord wa w) (invWord wb)
  if cmp = .pos then z else invWord z

/-- Exact 11-rule unbounded dynamic S8S10 interaction-net step relation (with exact COMM emission). -/
inductive NetStep : NetState → Option Word → NetState → Prop where
  | beta {st : NetState} {i j : Nat} {w : Word}
      {pL1 pL2 pA1 pA2 : PortRef} {wL1 wL2 wA1 wA2 : Word}
      (hij : i ≠ j)
      (hi : HasNode st i ⟨.lam, []⟩)
      (hj : HasNode st j ⟨.app, []⟩)
      (h0 : HasWire st (.cell i 0) (.cell j 0) w)
      (hL1 : HasWire st (.cell i 1) pL1 wL1)
      (hL2 : HasWire st (.cell i 2) pL2 wL2)
      (hA1 : HasWire st (.cell j 1) pA1 wA1)
      (hA2 : HasWire st (.cell j 2) pA2 wA2)
      (hoL1 : pL1.notIn [i, j]) (hoL2 : pL2.notIn [i, j])
      (hoA1 : pA1.notIn [i, j]) (hoA2 : pA2.notIn [i, j])
      (hd1 : pL1 ≠ pA1) (hd2 : pL2 ≠ pA2)
      (hd12a : pL1 ≠ pL2) (hd12b : pL1 ≠ pA2) (hd21a : pA1 ≠ pL2) (hd21b : pA1 ≠ pA2) :
      NetStep st none (betaPost st i j w pL1 pL2 pA1 pA2 wL1 wL2 wA1 wA2)
  | dupLam {st : NetState} {i j : Nat} {wb w : Word}
      {pL1 pL2 pN1 pN2 : PortRef} {wL1 wL2 wN1 wN2 : Word}
      (hij : i ≠ j)
      (hi : HasNode st i ⟨.lam, []⟩)
      (hj : HasNode st j ⟨.dupNeg, wb⟩)
      (h0 : HasWire st (.cell i 0) (.cell j 0) w)
      (hL1 : HasWire st (.cell i 1) pL1 wL1)
      (hL2 : HasWire st (.cell i 2) pL2 wL2)
      (hN1 : HasWire st (.cell j 1) pN1 wN1)
      (hN2 : HasWire st (.cell j 2) pN2 wN2)
      (hoL1 : pL1.notIn [i, j]) (hoL2 : pL2.notIn [i, j])
      (hoN1 : pN1.notIn [i, j]) (hoN2 : pN2.notIn [i, j])
      (hdLN11 : pL1 ≠ pN1) (hdLN12 : pL1 ≠ pN2) (hdLN21 : pL2 ≠ pN1) (hdLN22 : pL2 ≠ pN2)
      (hdLL : pL1 ≠ pL2) (hdNN : pN1 ≠ pN2) :
      NetStep st none (dupLamPost st i j wb w pL1 pL2 pN1 pN2 wL1 wL2 wN1 wN2)
  | dupApp {st : NetState} {i j : Nat} {wa w : Word}
      {pP1 pP2 pA1 pA2 : PortRef} {wP1 wP2 wA1 wA2 : Word}
      (hij : i ≠ j)
      (hi : HasNode st i ⟨.dupPos, wa⟩)
      (hj : HasNode st j ⟨.app, []⟩)
      (h0 : HasWire st (.cell i 0) (.cell j 0) w)
      (hP1 : HasWire st (.cell i 1) pP1 wP1)
      (hP2 : HasWire st (.cell i 2) pP2 wP2)
      (hA1 : HasWire st (.cell j 1) pA1 wA1)
      (hA2 : HasWire st (.cell j 2) pA2 wA2)
      (hoP1 : pP1.notIn [i, j]) (hoP2 : pP2.notIn [i, j])
      (hoA1 : pA1.notIn [i, j]) (hoA2 : pA2.notIn [i, j])
      (hdPA11 : pP1 ≠ pA1) (hdPA12 : pP1 ≠ pA2) (hdPA21 : pP2 ≠ pA1) (hdPA22 : pP2 ≠ pA2)
      (hdPP : pP1 ≠ pP2) (hdAA : pA1 ≠ pA2) :
      NetStep st none (dupAppPost st i j wa w pP1 pP2 pA1 pA2 wP1 wP2 wA1 wA2)
  | dupComm {st : NetState} {i j : Nat} {wa wb w : Word} {cmp : Sign3}
      {pP1 pP2 pN1 pN2 : PortRef} {wP1 wP2 wN1 wN2 : Word}
      (hij : i ≠ j)
      (hi : HasNode st i ⟨.dupPos, wa⟩)
      (hj : HasNode st j ⟨.dupNeg, wb⟩)
      (h0 : HasWire st (.cell i 0) (.cell j 0) w)
      (hP1 : HasWire st (.cell i 1) pP1 wP1)
      (hP2 : HasWire st (.cell i 2) pP2 wP2)
      (hN1 : HasWire st (.cell j 1) pN1 wN1)
      (hN2 : HasWire st (.cell j 2) pN2 wN2)
      (hoP1 : pP1.notIn [i, j]) (hoP2 : pP2.notIn [i, j])
      (hoN1 : pN1.notIn [i, j]) (hoN2 : pN2.notIn [i, j])
      (hdPN11 : pP1 ≠ pN1) (hdPN12 : pP1 ≠ pN2) (hdPN21 : pP2 ≠ pN1) (hdPN22 : pP2 ≠ pN2)
      (hdPP : pP1 ≠ pP2) (hdNN : pN1 ≠ pN2)
      (hcmp : stackCmp3 (evalWord (catWord (catWord wa w) (invWord wb)) [0]) [0] = cmp)
      (hnz : cmp ≠ .zero) :
      NetStep st (some (commEmitWord wa wb w cmp)) (dupCommPost st i j wa wb w pP1 pP2 pN1 pN2 wP1 wP2 wN1 wN2)
  | dupAnn {st : NetState} {i j : Nat} {wa wb w : Word}
      {pP1 pP2 pN1 pN2 : PortRef} {wP1 wP2 wN1 wN2 : Word}
      (hij : i ≠ j)
      (hi : HasNode st i ⟨.dupPos, wa⟩)
      (hj : HasNode st j ⟨.dupNeg, wb⟩)
      (h0 : HasWire st (.cell i 0) (.cell j 0) w)
      (hP1 : HasWire st (.cell i 1) pP1 wP1)
      (hP2 : HasWire st (.cell i 2) pP2 wP2)
      (hN1 : HasWire st (.cell j 1) pN1 wN1)
      (hN2 : HasWire st (.cell j 2) pN2 wN2)
      (hoP1 : pP1.notIn [i, j]) (hoP2 : pP2.notIn [i, j])
      (hoN1 : pN1.notIn [i, j]) (hoN2 : pN2.notIn [i, j])
      (hd1 : pP1 ≠ pN1) (hd2 : pP2 ≠ pN2)
      (hd12a : pP1 ≠ pP2) (hd12b : pP1 ≠ pN2) (hd21a : pN1 ≠ pP2) (hd21b : pN1 ≠ pN2)
      (hzero : stackCmp3 (evalWord (catWord (catWord wa w) (invWord wb)) [0]) [0] = .zero) :
      NetStep st none (dupAnnPost st i j w pP1 pP2 pN1 pN2 wP1 wP2 wN1 wN2)
  | eraPosEraNeg {st : NetState} {i j : Nat} {w : Word}
      (hij : i ≠ j)
      (hi : HasNode st i ⟨.eraPos, []⟩)
      (hj : HasNode st j ⟨.eraNeg, []⟩)
      (h0 : HasWire st (.cell i 0) (.cell j 0) w) :
      NetStep st none (eraseTwo st i j)
  | eraPosApp {st : NetState} {i j : Nat} {w : Word}
      {pA1 pA2 : PortRef} {wA1 wA2 : Word}
      (hij : i ≠ j)
      (hi : HasNode st i ⟨.eraPos, []⟩)
      (hj : HasNode st j ⟨.app, []⟩)
      (h0 : HasWire st (.cell i 0) (.cell j 0) w)
      (hA1 : HasWire st (.cell j 1) pA1 wA1)
      (hA2 : HasWire st (.cell j 2) pA2 wA2)
      (hoA1 : pA1.notIn [i, j]) (hoA2 : pA2.notIn [i, j]) (hd : pA1 ≠ pA2) :
      NetStep st none (eraTwoPost st i j .eraNeg .eraPos pA1 pA2 wA1 wA2)
  | eraPosDupNeg {st : NetState} {i j : Nat} {wb w : Word}
      {pN1 pN2 : PortRef} {wN1 wN2 : Word}
      (hij : i ≠ j)
      (hi : HasNode st i ⟨.eraPos, []⟩)
      (hj : HasNode st j ⟨.dupNeg, wb⟩)
      (h0 : HasWire st (.cell i 0) (.cell j 0) w)
      (hN1 : HasWire st (.cell j 1) pN1 wN1)
      (hN2 : HasWire st (.cell j 2) pN2 wN2)
      (hoN1 : pN1.notIn [i, j]) (hoN2 : pN2.notIn [i, j]) (hd : pN1 ≠ pN2) :
      NetStep st none (eraTwoPost st i j .eraPos .eraPos pN1 pN2 wN1 wN2)
  | lamEraNeg {st : NetState} {i j : Nat} {w : Word}
      {pL1 pL2 : PortRef} {wL1 wL2 : Word}
      (hij : i ≠ j)
      (hi : HasNode st i ⟨.lam, []⟩)
      (hj : HasNode st j ⟨.eraNeg, []⟩)
      (h0 : HasWire st (.cell i 0) (.cell j 0) w)
      (hL1 : HasWire st (.cell i 1) pL1 wL1)
      (hL2 : HasWire st (.cell i 2) pL2 wL2)
      (hoL1 : pL1.notIn [i, j]) (hoL2 : pL2.notIn [i, j]) (hd : pL1 ≠ pL2) :
      NetStep st none (eraTwoPost st i j .eraPos .eraNeg pL1 pL2 wL1 wL2)
  | dupPosEraNeg {st : NetState} {i j : Nat} {wa w : Word}
      {pP1 pP2 : PortRef} {wP1 wP2 : Word}
      (hij : i ≠ j)
      (hi : HasNode st i ⟨.dupPos, wa⟩)
      (hj : HasNode st j ⟨.eraNeg, []⟩)
      (h0 : HasWire st (.cell i 0) (.cell j 0) w)
      (hP1 : HasWire st (.cell i 1) pP1 wP1)
      (hP2 : HasWire st (.cell i 2) pP2 wP2)
      (hoP1 : pP1.notIn [i, j]) (hoP2 : pP2.notIn [i, j]) (hd : pP1 ≠ pP2) :
      NetStep st none (eraTwoPost st i j .eraNeg .eraNeg pP1 pP2 wP1 wP2)
  | nfrcAnn {st : NetState} {i j : Nat} {w : Word}
      {p1 p2 : PortRef} {w1 w2 : Word}
      (hij : i ≠ j)
      (hi : HasNode st i ⟨.nfrcPos, []⟩)
      (hj : HasNode st j ⟨.nfrcNeg, []⟩)
      (h0 : HasWire st (.cell i 0) (.cell j 0) w)
      (hp1 : HasWire st (.cell i 1) p1 w1)
      (hp2 : HasWire st (.cell j 1) p2 w2)
      (ho1 : p1.notIn [i, j]) (ho2 : p2.notIn [i, j]) (hd : p1 ≠ p2) :
      NetStep st none (linkState (eraseTwo st i j) p1 p2 (catWord (invWord w1) (catWord w w2)))

/-- Multi-step dynamic S8S10 net trace tracking exact step count `steps` and positive `COMM` word list `ws`. -/
inductive NetSteps : NetState → Nat → List Word → NetState → Prop where
  | refl (st : NetState) : NetSteps st 0 [] st
  | step {st1 st2 st3 : NetState} {n : Nat} {ew : Option Word} {ws : List Word}
      (h1 : NetStep st1 ew st2) (h2 : NetSteps st2 n ws st3) :
      NetSteps st1 (n + 1) (match ew with | none => ws | some w => w :: ws) st3

def W_reach (ws : List Word) (w : Word) : Prop := w ∈ ws
def B_reach (ws : List Word) (w : Word) : Prop := invWord w ∈ ws

theorem NetSteps.trans {st1 st2 st3 : NetState} {n1 n2 : Nat} {ws1 ws2 : List Word}
    (h1 : NetSteps st1 n1 ws1 st2) (h2 : NetSteps st2 n2 ws2 st3) :
    NetSteps st1 (n1 + n2) (ws1 ++ ws2) st3 := by
  induction h1 with
  | refl _ => simpa using h2
  | step s1 _ ih =>
    have h := NetSteps.step s1 (ih h2)
    cases ‹Option Word› with
    | none => simpa [Nat.succ_add] using h
    | some w => simpa [Nat.succ_add, List.cons_append] using h

theorem NetSteps.single {st1 st2 : NetState} {ew : Option Word} (h : NetStep st1 ew st2) :
    NetSteps st1 1 (match ew with | none => [] | some w => [w]) st2 :=
  NetSteps.step h (NetSteps.refl st2)

/-- Frame invariant: nodes and wires strictly disjoint from `killed` are untouched across a multi-step macro. -/
def FramePres (st st' : NetState) (killed : List Nat) : Prop :=
  st.nid ≤ st'.nid ∧
  (∀ id c, id ∉ killed → HasNode st id c → HasNode st' id c) ∧
  (∀ a b w, a.notIn killed → b.notIn killed → HasWire st a b w → HasWire st' a b w)

theorem FramePres.refl (st : NetState) (killed : List Nat) : FramePres st st killed :=
  ⟨Nat.le_refl _, fun _ _ _ h => h, fun _ _ _ _ _ h => h⟩

theorem FramePres.trans {st1 st2 st3 : NetState} {k1 k2 : List Nat}
    (h1 : FramePres st1 st2 k1) (h2 : FramePres st2 st3 k2) :
    FramePres st1 st3 (k1 ++ k2) := by
  refine ⟨Nat.le_trans h1.1 h2.1, ?_, ?_⟩
  · intro id c hnot hnd
    have hnot1 : id ∉ k1 := fun h => hnot (List.mem_append_left k2 h)
    have hnot2 : id ∉ k2 := fun h => hnot (List.mem_append_right k1 h)
    exact h2.2.1 id c hnot2 (h1.2.1 id c hnot1 hnd)
  · intro a b w ha hb hw
    have ha1 : a.notIn k1 := by cases a with | root => trivial | cell id _ => exact fun h => ha (List.mem_append_left k2 h)
    have ha2 : a.notIn k2 := by cases a with | root => trivial | cell id _ => exact fun h => ha (List.mem_append_right k1 h)
    have hb1 : b.notIn k1 := by cases b with | root => trivial | cell id _ => exact fun h => hb (List.mem_append_left k2 h)
    have hb2 : b.notIn k2 := by cases b with | root => trivial | cell id _ => exact fun h => hb (List.mem_append_right k1 h)
    exact h2.2.2 a b w ha2 hb2 (h1.2.2 a b w ha1 hb1 hw)

theorem FramePres.weaken {st st' : NetState} {k1 k2 : List Nat}
    (h : FramePres st st' k1) (hsub : ∀ x, x ∈ k1 → x ∈ k2) : FramePres st st' k2 := by
  refine ⟨h.1, fun id c hnot => h.2.1 id c (fun hc => hnot (hsub id hc)), ?_⟩
  intro a b w ha hb
  apply h.2.2 a b w
  · cases a with | root => trivial | cell id _ => exact fun hc => ha (hsub id hc)
  · cases b with | root => trivial | cell id _ => exact fun hc => hb (hsub id hc)

theorem FramePres.of_fresh_kill {st1 st2 st3 : NetState} {k1 : List Nat} {f : Nat}
    (h1 : FramePres st1 st2 k1) (h2 : FramePres st2 st3 [f]) (hf : st1.nid ≤ f) :
    FramePres st1 st3 k1 := by
  refine ⟨Nat.le_trans h1.1 h2.1, ?_, ?_⟩
  · intro id c hnot hnd
    have hnef : id ≠ f := by have := hnd.1; omega
    exact h2.2.1 id c (by simp [hnef]) (h1.2.1 id c hnot hnd)
  · intro a b w ha hb hw
    have haf : a.notIn [f] := by cases a with | root => trivial | cell id _ => have := hw.2.1; simp [PortRef.ltBound] at this; simp [PortRef.notIn]; omega
    have hbf : b.notIn [f] := by cases b with | root => trivial | cell id _ => have := hw.2.2.1; simp [PortRef.ltBound] at this; simp [PortRef.notIn]; omega
    exact h2.2.2 a b w haf hbf (h1.2.2 a b w ha hb hw)

theorem FramePres.of_fresh_kills {st1 st2 st3 : NetState} {k1 k2 : List Nat}
    (h1 : FramePres st1 st2 k1) (h2 : FramePres st2 st3 k2)
    (hfresh : ∀ x ∈ k2, x ∈ k1 ∨ st1.nid ≤ x) :
    FramePres st1 st3 k1 := by
  refine ⟨Nat.le_trans h1.1 h2.1, ?_, ?_⟩
  · intro id c hnot hnd
    have hnot2 : id ∉ k2 := fun hmem => by
      rcases hfresh id hmem with h1m | hge
      · exact hnot h1m
      · have := hnd.1; omega
    exact h2.2.1 id c hnot2 (h1.2.1 id c hnot hnd)
  · intro a b w ha hb hw
    have ha2 : a.notIn k2 := by
      cases a with
      | root => trivial
      | cell id _ =>
        intro hmem
        rcases hfresh id hmem with h1m | hge
        · exact ha h1m
        · have := hw.2.1; simp [PortRef.ltBound] at this; omega
    have hb2 : b.notIn k2 := by
      cases b with
      | root => trivial
      | cell id _ =>
        intro hmem
        rcases hfresh id hmem with h1m | hge
        · exact hb h1m
        · have := hw.2.2.1; simp [PortRef.ltBound] at this; omega
    exact h2.2.2 a b w ha2 hb2 (h1.2.2 a b w ha hb hw)

-- Low-level link/alloc wire & node helpers (make every macro proof 15 lines!):
theorem portLtBound_mono {p : PortRef} {b1 b2 : Nat} (hp : p.ltBound b1) (hle : b1 ≤ b2) :
    p.ltBound b2 := by
  cases p with
  | root => trivial
  | cell id _ => exact Nat.lt_of_lt_of_le hp hle

theorem hasWire_linkState_self {st : NetState} {a b : PortRef} {w : Word}
    (hab : a ≠ b) (ha : a.ltBound st.nid) (hb : b.ltBound st.nid) :
    HasWire (linkState st a b w) a b w :=
  ⟨hab, ha, hb, wireLink_left hab w, wireLink_right hab w⟩

theorem hasWire_linkState_other {st : NetState} {a b x y : PortRef} {w1 w2 : Word}
    (hw : HasWire st x y w1) (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) :
    HasWire (linkState st a b w2) x y w1 :=
  ⟨hw.1, hw.2.1, hw.2.2.1, by dsimp only [linkState]; rw [wireLink_ne _ hxa hxb]; exact hw.2.2.2.1,
   by dsimp only [linkState]; rw [wireLink_ne _ hya hyb]; exact hw.2.2.2.2⟩

theorem hasNode_linkState {st : NetState} {a b : PortRef} {w : Word} {id : Nat} {c : Cell} :
    HasNode (linkState st a b w) id c ↔ HasNode st id c := Iff.rfl

theorem hasNode_allocCell_self (st : NetState) (k : CellKind) (w : Word) :
    HasNode (allocCell st k w).2 (allocCell st k w).1 ⟨k, w⟩ :=
  ⟨Nat.lt_succ_self st.nid, fnSet_eq st.nodes st.nid (some ⟨k, w⟩)⟩

theorem hasNode_allocCell_other {st : NetState} {k : CellKind} {w : Word} {id : Nat} {c : Cell}
    (h : HasNode st id c) : HasNode (allocCell st k w).2 id c :=
  ⟨Nat.lt_succ_of_lt h.1, by
    have hne : id ≠ st.nid := by have := h.1; omega
    exact (fnSet_ne st.nodes (some ⟨k, w⟩) hne).trans h.2⟩

theorem hasWire_allocCell {st : NetState} {k : CellKind} {w0 : Word} {a b : PortRef} {w : Word}
    (h : HasWire st a b w) : HasWire (allocCell st k w0).2 a b w :=
  ⟨h.1, portLtBound_mono h.2.1 (Nat.le_succ _), portLtBound_mono h.2.2.1 (Nat.le_succ _), h.2.2.2.1, h.2.2.2.2⟩

theorem portRef_ne_cell_of_lt {p : PortRef} {b k : Nat} (hp : p.ltBound b) (hge : b ≤ k) (port : Nat) :
    p ≠ .cell k port := by
  cases p with
  | root => intro h; cases h
  | cell id _ => intro h; cases h; simp [PortRef.ltBound] at hp; omega

theorem hasNode_eraseTwo_other {st : NetState} {i j id : Nat} {c : Cell}
    (hnot : id ∉ [i, j]) (h : HasNode st id c) : HasNode (eraseTwo st i j) id c := by
  have hi : id ≠ i := fun heq => hnot (by simp [heq])
  have hj : id ≠ j := fun heq => hnot (by simp [heq])
  exact ⟨h.1, by simp [eraseTwo, fnSet, hi, hj, h.2]⟩

theorem hasWire_eraseTwo_other {st : NetState} {i j : Nat} {a b : PortRef} {w : Word}
    (ha : a.notIn [i, j]) (hb : b.notIn [i, j]) (hw : HasWire st a b w) :
    HasWire (eraseTwo st i j) a b w := by
  have hai : a.idOpt ≠ some i := by cases a with | root => simp [PortRef.idOpt] | cell id _ => simp [PortRef.idOpt]; intro heq; exact ha (by simp [heq])
  have haj : a.idOpt ≠ some j := by cases a with | root => simp [PortRef.idOpt] | cell id _ => simp [PortRef.idOpt]; intro heq; exact ha (by simp [heq])
  have hbi : b.idOpt ≠ some i := by cases b with | root => simp [PortRef.idOpt] | cell id _ => simp [PortRef.idOpt]; intro heq; exact hb (by simp [heq])
  have hbj : b.idOpt ≠ some j := by cases b with | root => simp [PortRef.idOpt] | cell id _ => simp [PortRef.idOpt]; intro heq; exact hb (by simp [heq])
  exact ⟨hw.1, hw.2.1, hw.2.2.1,
    by simp only [eraseTwo, clearCellPorts_ne _ haj, clearCellPorts_ne _ hai]; exact hw.2.2.2.1,
    by simp only [eraseTwo, clearCellPorts_ne _ hbj, clearCellPorts_ne _ hbi]; exact hw.2.2.2.2⟩

theorem portRef_ne_of_notIn {p : PortRef} {id : Nat} {xs : List Nat}
    (hp : p.notIn xs) (hid : id ∈ xs) (port : Nat) : p ≠ .cell id port := by
  cases p with
  | root => intro h; cases h
  | cell pid _ => intro h; cases h; exact hp hid

/-- Eraser-guarded 2-port `P`-soliton bead (`pid` is `.dupPos w`, `eid` is `.eraPos` on port 2). -/
structure BeadP (st : NetState) (pid eid : Nat) (w : Word) (p1 p0 : PortRef) (w0 : Word) : Prop where
  hne : pid ≠ eid
  hP : HasNode st pid ⟨.dupPos, w⟩
  hE : HasNode st eid ⟨.eraPos, []⟩
  h2 : HasWire st (.cell pid 2) (.cell eid 0) []
  h1 : HasWire st (.cell pid 1) p1 []
  h0 : HasWire st (.cell pid 0) p0 w0

/-- Eraser-guarded 2-port `N`-soliton bead (`nid` is `.dupNeg w`, `eid` is `.eraNeg` on port 2). -/
structure BeadN (st : NetState) (nid eid : Nat) (w : Word) (p1 p0 : PortRef) (w0 : Word) : Prop where
  hne : nid ≠ eid
  hN : HasNode st nid ⟨.dupNeg, w⟩
  hE : HasNode st eid ⟨.eraNeg, []⟩
  h2 : HasWire st (.cell nid 2) (.cell eid 0) []
  h1 : HasWire st (.cell nid 1) p1 []
  h0 : HasWire st (.cell nid 0) p0 w0

theorem BeadP.frame {st st' : NetState} {k : List Nat} {pid eid : Nat} {w : Word} {p1 p0 : PortRef} {w0 : Word}
    (hb : BeadP st pid eid w p1 p0 w0) (hf : FramePres st st' k)
    (hp : pid ∉ k) (he : eid ∉ k) (hp1 : p1.notIn k) (hp0 : p0.notIn k) :
    BeadP st' pid eid w p1 p0 w0 :=
  ⟨hb.hne, hf.2.1 _ _ hp hb.hP, hf.2.1 _ _ he hb.hE,
   hf.2.2 _ _ _ hp he hb.h2, hf.2.2 _ _ _ hp hp1 hb.h1, hf.2.2 _ _ _ hp hp0 hb.h0⟩

theorem BeadN.frame {st st' : NetState} {k : List Nat} {nid eid : Nat} {w : Word} {p1 p0 : PortRef} {w0 : Word}
    (hb : BeadN st nid eid w p1 p0 w0) (hf : FramePres st st' k)
    (hn : nid ∉ k) (he : eid ∉ k) (hp1 : p1.notIn k) (hp0 : p0.notIn k) :
    BeadN st' nid eid w p1 p0 w0 :=
  ⟨hb.hne, hf.2.1 _ _ hn hb.hN, hf.2.1 _ _ he hb.hE,
   hf.2.2 _ _ _ hn he hb.h2, hf.2.2 _ _ _ hn hp1 hb.h1, hf.2.2 _ _ _ hn hp0 hb.h0⟩

theorem ne_of_hasWire_outside_two {st : NetState} {i j : Nat} {x y p q : PortRef} {ww wq : Word}
    (hx : x.notIn [i, j]) (hy : y.notIn [i, j])
    (hww : HasWire st x y ww) (hq : HasWire st p q wq)
    (hqij : q.idOpt = some i ∨ q.idOpt = some j) : x ≠ p ∧ y ≠ p := by
  constructor
  · exact HasWire.ne_of_mate_ne hww hq (by
      intro heq; subst heq
      cases y with
      | root =>
        cases hqij with
        | inl h1 => cases h1
        | inr h2 => cases h2
      | cell yid yp =>
        cases hqij with
        | inl h1 => cases h1; exact hy (by simp)
        | inr h2 => cases h2; exact hy (by simp))
  · exact HasWire.ne_of_mate_ne hww.symm hq (by
      intro heq; subst heq
      cases x with
      | root =>
        cases hqij with
        | inl h1 => cases h1
        | inr h2 => cases h2
      | cell xid xp =>
        cases hqij with
        | inl h1 => cases h1; exact hx (by simp)
        | inr h2 => cases h2; exact hx (by simp))

/-- Macro-Lemma 1 (`beta_macro`): 1 `NetStep`, `nextTs += 1`, exact framing outside `[i, j]`. -/
theorem beta_macro {st : NetState} {i j : Nat} {w : Word}
    {pL1 pL2 pA1 pA2 : PortRef} {wL1 wL2 wA1 wA2 : Word}
    (hij : i ≠ j)
    (hi : HasNode st i ⟨.lam, []⟩)
    (hj : HasNode st j ⟨.app, []⟩)
    (h0 : HasWire st (.cell i 0) (.cell j 0) w)
    (hL1 : HasWire st (.cell i 1) pL1 wL1)
    (hL2 : HasWire st (.cell i 2) pL2 wL2)
    (hA1 : HasWire st (.cell j 1) pA1 wA1)
    (hA2 : HasWire st (.cell j 2) pA2 wA2)
    (hoL1 : pL1.notIn [i, j]) (hoL2 : pL2.notIn [i, j])
    (hoA1 : pA1.notIn [i, j]) (hoA2 : pA2.notIn [i, j]) :
    let v := catWord [.pos st.nextTs] w
    ∃ st', NetSteps st 1 [] st' ∧ st'.nextTs = st.nextTs + 1 ∧
      FramePres st st' [i, j] ∧
      HasWire st' pL1 pA1 (catWord (invWord wL1) (catWord v wA1)) ∧
      HasWire st' pL2 pA2 (catWord (invWord wL2) (catWord v wA2)) := by
  have hd1 : pL1 ≠ pA1 := HasWire.ne_of_mate_ne hL1.symm hA1.symm (by intro h; cases h; exact hij rfl)
  have hd2 : pL2 ≠ pA2 := HasWire.ne_of_mate_ne hL2.symm hA2.symm (by intro h; cases h; exact hij rfl)
  have hd12a : pL1 ≠ pL2 := HasWire.ne_of_mate_ne hL1.symm hL2.symm (by intro h; cases h)
  have hd12b : pL1 ≠ pA2 := HasWire.ne_of_mate_ne hL1.symm hA2.symm (by intro h; cases h)
  have hd21a : pA1 ≠ pL2 := HasWire.ne_of_mate_ne hA1.symm hL2.symm (by intro h; cases h)
  have hd21b : pA1 ≠ pA2 := HasWire.ne_of_mate_ne hA1.symm hA2.symm (by intro h; cases h)
  let st2 := betaPost st i j w pL1 pL2 pA1 pA2 wL1 wL2 wA1 wA2
  refine ⟨st2, NetSteps.single (NetStep.beta hij hi hj h0 hL1 hL2 hA1 hA2 hoL1 hoL2 hoA1 hoA2 hd1 hd2 hd12a hd12b hd21a hd21b), rfl, ?_, ?_, ?_⟩
  · refine ⟨Nat.le_refl _, fun id c hnot hnd => hasNode_eraseTwo_other hnot hnd, ?_⟩
    intro a b ww ha hb hww
    have ⟨haL1, hbL1⟩ := ne_of_hasWire_outside_two ha hb hww hL1.symm (Or.inl rfl)
    have ⟨haL2, hbL2⟩ := ne_of_hasWire_outside_two ha hb hww hL2.symm (Or.inl rfl)
    have ⟨haA1, hbA1⟩ := ne_of_hasWire_outside_two ha hb hww hA1.symm (Or.inr rfl)
    have ⟨haA2, hbA2⟩ := ne_of_hasWire_outside_two ha hb hww hA2.symm (Or.inr rfl)
    exact hasWire_linkState_other (hasWire_linkState_other (hasWire_eraseTwo_other ha hb hww) haL1 haA1 hbL1 hbA1) haL2 haA2 hbL2 hbA2
  · exact hasWire_linkState_other (hasWire_linkState_self hd1 hL1.2.2.1 hA1.2.2.1) hd12a hd12b hd21a hd21b
  · exact hasWire_linkState_self hd2 hL2.2.2.1 hA2.2.2.1

theorem portNotIn_sub {p : PortRef} {xs ys : List Nat} (hp : p.notIn ys) (hsub : ∀ z, z ∈ xs → z ∈ ys) :
    p.notIn xs := by
  cases p with
  | root => trivial
  | cell id _ => exact fun hm => hp (hsub id hm)


theorem cell_ne_id {a b p q : Nat} (h : a ≠ b) : PortRef.cell a p ≠ .cell b q :=
  fun heq => h (by cases heq; rfl)

theorem cell_ne_port {a b p q : Nat} (h : p ≠ q) : PortRef.cell a p ≠ .cell b q :=
  fun heq => h (by cases heq; rfl)

def PortInArcs (p : PortRef) : List (PortRef × PortRef × Word) → Prop
  | [] => False
  | (a, b, _) :: rest => p = a ∨ p = b ∨ PortInArcs p rest

theorem nid_linkList : ∀ (st : NetState) (ls : List (PortRef × PortRef × Word)), (linkList st ls).nid = st.nid
  | _, [] => rfl
  | st, (a, b, w) :: rest => nid_linkList (linkState st a b w) rest

theorem nextTs_linkList : ∀ (st : NetState) (ls : List (PortRef × PortRef × Word)), (linkList st ls).nextTs = st.nextTs
  | _, [] => rfl
  | st, (a, b, w) :: rest => nextTs_linkList (linkState st a b w) rest

theorem hasNode_linkList (id : Nat) (c : Cell) :
    ∀ (st : NetState) (ls : List (PortRef × PortRef × Word)), HasNode (linkList st ls) id c ↔ HasNode st id c
  | _, [] => Iff.rfl
  | st, (a, b, w) :: rest => hasNode_linkList id c (linkState st a b w) rest

theorem hasWire_linkList_other :
    ∀ {ls : List (PortRef × PortRef × Word)} {st : NetState} {x y : PortRef} {w : Word},
      HasWire st x y w → ¬ PortInArcs x ls → ¬ PortInArcs y ls →
      HasWire (linkList st ls) x y w
  | [], _, _, _, _, h, _, _ => h
  | (a, b, wab) :: rest, st, _, _, _, h, hx, hy =>
      hasWire_linkList_other (ls := rest) (st := linkState st a b wab)
        (hasWire_linkState_other h
          (fun heq => hx (Or.inl heq))
          (fun heq => hx (Or.inr (Or.inl heq)))
          (fun heq => hy (Or.inl heq))
          (fun heq => hy (Or.inr (Or.inl heq))))
        (fun hm => hx (Or.inr (Or.inr hm)))
        (fun hm => hy (Or.inr (Or.inr hm)))

theorem hasWire_linkList_head {st : NetState} {a b : PortRef} {w : Word}
    {rest : List (PortRef × PortRef × Word)}
    (hab : a ≠ b) (ha : a.ltBound st.nid) (hb : b.ltBound st.nid)
    (ha_r : ¬ PortInArcs a rest) (hb_r : ¬ PortInArcs b rest) :
    HasWire (linkList st ((a, b, w) :: rest)) a b w :=
  hasWire_linkList_other (ls := rest) (st := linkState st a b w) (hasWire_linkState_self hab ha hb) ha_r hb_r

theorem hasNode_alloc2 (st : NetState) (k1 k2 : CellKind) (w1 w2 : Word) :
    (alloc2 st k1 k2 w1 w2).nid = st.nid + 2 ∧
    (alloc2 st k1 k2 w1 w2).nextTs = st.nextTs ∧
    HasNode (alloc2 st k1 k2 w1 w2) st.nid ⟨k1, w1⟩ ∧
    HasNode (alloc2 st k1 k2 w1 w2) (st.nid + 1) ⟨k2, w2⟩ ∧
    (∀ id c, HasNode st id c → HasNode (alloc2 st k1 k2 w1 w2) id c) ∧
    (∀ x y w, HasWire st x y w → HasWire (alloc2 st k1 k2 w1 w2) x y w) :=
  ⟨rfl, rfl,
   hasNode_allocCell_other (hasNode_allocCell_self st k1 w1),
   hasNode_allocCell_self (allocCell st k1 w1).2 k2 w2,
   fun _ _ h => hasNode_allocCell_other (hasNode_allocCell_other h),
   fun _ _ _ h => hasWire_allocCell (hasWire_allocCell h)⟩

theorem hasNode_alloc4 (st : NetState) (k1 k2 k3 k4 : CellKind) (w1 w2 w3 w4 : Word) :
    (alloc4 st k1 k2 k3 k4 w1 w2 w3 w4).nid = st.nid + 4 ∧
    (alloc4 st k1 k2 k3 k4 w1 w2 w3 w4).nextTs = st.nextTs ∧
    HasNode (alloc4 st k1 k2 k3 k4 w1 w2 w3 w4) st.nid ⟨k1, w1⟩ ∧
    HasNode (alloc4 st k1 k2 k3 k4 w1 w2 w3 w4) (st.nid + 1) ⟨k2, w2⟩ ∧
    HasNode (alloc4 st k1 k2 k3 k4 w1 w2 w3 w4) (st.nid + 2) ⟨k3, w3⟩ ∧
    HasNode (alloc4 st k1 k2 k3 k4 w1 w2 w3 w4) (st.nid + 3) ⟨k4, w4⟩ ∧
    (∀ id c, HasNode st id c → HasNode (alloc4 st k1 k2 k3 k4 w1 w2 w3 w4) id c) ∧
    (∀ x y w, HasWire st x y w → HasWire (alloc4 st k1 k2 k3 k4 w1 w2 w3 w4) x y w) :=
  ⟨rfl, rfl,
   hasNode_allocCell_other (hasNode_allocCell_other (hasNode_allocCell_other (hasNode_allocCell_self st k1 w1))),
   hasNode_allocCell_other (hasNode_allocCell_other (hasNode_allocCell_self _ k2 w2)),
   hasNode_allocCell_other (hasNode_allocCell_self _ k3 w3),
   hasNode_allocCell_self _ k4 w4,
   fun _ _ h => hasNode_allocCell_other (hasNode_allocCell_other (hasNode_allocCell_other (hasNode_allocCell_other h))),
   fun _ _ _ h => hasWire_allocCell (hasWire_allocCell (hasWire_allocCell (hasWire_allocCell h)))⟩

-- General 1-shot wire & frame helper for `eraTwoPost`:
theorem eraTwoPost_spec {st : NetState} {i j : Nat} {k1 k2 : CellKind}
    {p1 p2 q1 q2 : PortRef} {w1 w2 : Word}
    (hp1 : p1.ltBound st.nid) (hp2 : p2.ltBound st.nid) (hd : p1 ≠ p2)
    (hq1 : HasWire st p1 q1 (invWord w1)) (hq2 : HasWire st p2 q2 (invWord w2))
    (hq1ij : q1.idOpt = some i ∨ q1.idOpt = some j)
    (hq2ij : q2.idOpt = some i ∨ q2.idOpt = some j) :
    let s' := eraTwoPost st i j k1 k2 p1 p2 w1 w2
    s'.nid = st.nid + 2 ∧ s'.nextTs = st.nextTs ∧
    FramePres st s' [i, j] ∧
    HasNode s' st.nid ⟨k1, []⟩ ∧ HasNode s' (st.nid + 1) ⟨k2, []⟩ ∧
    HasWire s' (.cell st.nid 0) p1 w1 ∧ HasWire s' (.cell (st.nid + 1) 0) p2 w2 := by
  let sA := alloc2 (eraseTwo st i j) k1 k2 [] []
  have hA := hasNode_alloc2 (eraseTwo st i j) k1 k2 [] []
  have hnidA : sA.nid = st.nid + 2 := hA.1
  have hb0 : (PortRef.cell st.nid 0).ltBound sA.nid := by rw [hnidA]; change st.nid < st.nid + 2; omega
  have hb1 : (PortRef.cell (st.nid + 1) 0).ltBound sA.nid := by rw [hnidA]; change st.nid + 1 < st.nid + 2; omega
  have hp1' : p1.ltBound sA.nid := portLtBound_mono hp1 (by rw [hnidA]; omega)
  have hp2' : p2.ltBound sA.nid := portLtBound_mono hp2 (by rw [hnidA]; omega)
  have hne10 : p1 ≠ .cell st.nid 0 := portRef_ne_cell_of_lt hp1 (Nat.le_refl st.nid) 0
  have hne11 : p1 ≠ .cell (st.nid + 1) 0 := portRef_ne_cell_of_lt hp1 (Nat.le_succ st.nid) 0
  have hne20 : p2 ≠ .cell st.nid 0 := portRef_ne_cell_of_lt hp2 (Nat.le_refl st.nid) 0
  have hne21 : p2 ≠ .cell (st.nid + 1) 0 := portRef_ne_cell_of_lt hp2 (Nat.le_succ st.nid) 0
  refine ⟨by unfold eraTwoPost; rw [nid_linkList]; exact hnidA,
          by unfold eraTwoPost; rw [nextTs_linkList]; exact hA.2.1, ?_,
          (hasNode_linkList _ _ sA _).mpr hA.2.2.1,
          (hasNode_linkList _ _ sA _).mpr hA.2.2.2.1, ?_, ?_⟩
  · refine ⟨by unfold eraTwoPost; rw [nid_linkList, hnidA]; omega,
            fun id c hnot hnd => (hasNode_linkList id c sA _).mpr (hA.2.2.2.2.1 _ _ (hasNode_eraseTwo_other hnot hnd)),
            fun x y ww hx hy hww => ?_⟩
    have ⟨hx1, hy1⟩ := ne_of_hasWire_outside_two hx hy hww hq1 hq1ij
    have ⟨hx2, hy2⟩ := ne_of_hasWire_outside_two hx hy hww hq2 hq2ij
    have hxF : ∀ k, st.nid ≤ k → x ≠ .cell k 0 := fun k hk => portRef_ne_cell_of_lt hww.2.1 hk 0
    have hyF : ∀ k, st.nid ≤ k → y ≠ .cell k 0 := fun k hk => portRef_ne_cell_of_lt hww.2.2.1 hk 0
    exact hasWire_linkList_other (hA.2.2.2.2.2 _ _ _ (hasWire_eraseTwo_other hx hy hww))
      (by simp [eraTwoArcs, PortInArcs, hxF st.nid (Nat.le_refl _), hxF (st.nid + 1) (Nat.le_succ _), hx1, hx2])
      (by simp [eraTwoArcs, PortInArcs, hyF st.nid (Nat.le_refl _), hyF (st.nid + 1) (Nat.le_succ _), hy1, hy2])
  · exact hasWire_linkList_head hne10.symm hb0 hp1'
      (by simp [PortInArcs, cell_ne_id (by omega : st.nid ≠ st.nid + 1), hne20.symm])
      (by simp [PortInArcs, hne11, hd])
  · exact hasWire_linkList_head hne21.symm hb1 hp2'
      (by simp [PortInArcs]) (by simp [PortInArcs])


theorem hasWire_linkList_idx {st : NetState} {a b : PortRef} {w : Word}
    {pref rest : List (PortRef × PortRef × Word)}
    (hab : a ≠ b) (ha : a.ltBound st.nid) (hb : b.ltBound st.nid)
    (ha_r : ¬ PortInArcs a rest) (hb_r : ¬ PortInArcs b rest) :
    HasWire (linkList st (pref ++ (a, b, w) :: rest)) a b w := by
  induction pref generalizing st with
  | nil => exact hasWire_linkList_head hab ha hb ha_r hb_r
  | cons e es ih =>
    rcases e with ⟨u, v, wuv⟩
    exact ih (st := linkState st u v wuv) ha hb

theorem not_portInArcs_of_forall {p : PortRef} : ∀ {ls : List (PortRef × PortRef × Word)},
    (∀ a b w, (a, b, w) ∈ ls → p ≠ a ∧ p ≠ b) → ¬ PortInArcs p ls
  | [], _ => id
  | (a, b, w) :: rest, hall => by
      have ⟨h1, h2⟩ := hall a b w (List.mem_cons_self ..)
      rintro (rfl | rfl | hr)
      · exact h1 rfl
      · exact h2 rfl
      · exact not_portInArcs_of_forall (fun x y z hm => hall x y z (List.mem_cons_of_mem _ hm)) hr

-- Helper for proving `a ≠ b` on fresh cells / old ports cleanly:
theorem fresh_ne_old {p : PortRef} {b k port : Nat} (hp : p.ltBound b) (hk : b ≤ k) :
    PortRef.cell k port ≠ p := (portRef_ne_cell_of_lt hp hk port).symm

theorem lamEraNeg_step_spec {st : NetState} {i j : Nat} {w wL1 wL2 : Word} {pL1 pL2 : PortRef}
    (hij : i ≠ j) (hi : HasNode st i ⟨.lam, []⟩) (hj : HasNode st j ⟨.eraNeg, []⟩)
    (h0 : HasWire st (.cell i 0) (.cell j 0) w)
    (hL1 : HasWire st (.cell i 1) pL1 wL1) (hL2 : HasWire st (.cell i 2) pL2 wL2)
    (hoL1 : pL1.notIn [i, j]) (hoL2 : pL2.notIn [i, j]) (hd : pL1 ≠ pL2) :
    ∃ st', NetStep st none st' ∧ st'.nid = st.nid + 2 ∧ st'.nextTs = st.nextTs ∧
      FramePres st st' [i, j] ∧
      HasNode st' st.nid ⟨.eraPos, []⟩ ∧ HasNode st' (st.nid + 1) ⟨.eraNeg, []⟩ ∧
      HasWire st' (.cell st.nid 0) pL1 wL1 ∧ HasWire st' (.cell (st.nid + 1) 0) pL2 wL2 := by
  have hE := eraTwoPost_spec (st := st) (i := i) (j := j) (k1 := .eraPos) (k2 := .eraNeg)
    hL1.2.2.1 hL2.2.2.1 hd hL1.symm hL2.symm (Or.inl rfl) (Or.inl rfl)
  exact ⟨_, NetStep.lamEraNeg hij hi hj h0 hL1 hL2 hoL1 hoL2 hd,
    hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2⟩

theorem eraPosApp_step_spec {st : NetState} {i j : Nat} {w wA1 wA2 : Word} {pA1 pA2 : PortRef}
    (hij : i ≠ j) (hi : HasNode st i ⟨.eraPos, []⟩) (hj : HasNode st j ⟨.app, []⟩)
    (h0 : HasWire st (.cell i 0) (.cell j 0) w)
    (hA1 : HasWire st (.cell j 1) pA1 wA1) (hA2 : HasWire st (.cell j 2) pA2 wA2)
    (hoA1 : pA1.notIn [i, j]) (hoA2 : pA2.notIn [i, j]) (hd : pA1 ≠ pA2) :
    ∃ st', NetStep st none st' ∧ st'.nid = st.nid + 2 ∧ st'.nextTs = st.nextTs ∧
      FramePres st st' [i, j] ∧
      HasNode st' st.nid ⟨.eraNeg, []⟩ ∧ HasNode st' (st.nid + 1) ⟨.eraPos, []⟩ ∧
      HasWire st' (.cell st.nid 0) pA1 wA1 ∧ HasWire st' (.cell (st.nid + 1) 0) pA2 wA2 := by
  have hE := eraTwoPost_spec (st := st) (i := i) (j := j) (k1 := .eraNeg) (k2 := .eraPos)
    hA1.2.2.1 hA2.2.2.1 hd hA1.symm hA2.symm (Or.inr rfl) (Or.inr rfl)
  exact ⟨_, NetStep.eraPosApp hij hi hj h0 hA1 hA2 hoA1 hoA2 hd,
    hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2⟩

theorem eraPosDupNeg_step_spec {st : NetState} {i j : Nat} {wb w wN1 wN2 : Word} {pN1 pN2 : PortRef}
    (hij : i ≠ j) (hi : HasNode st i ⟨.eraPos, []⟩) (hj : HasNode st j ⟨.dupNeg, wb⟩)
    (h0 : HasWire st (.cell i 0) (.cell j 0) w)
    (hN1 : HasWire st (.cell j 1) pN1 wN1) (hN2 : HasWire st (.cell j 2) pN2 wN2)
    (hoN1 : pN1.notIn [i, j]) (hoN2 : pN2.notIn [i, j]) (hd : pN1 ≠ pN2) :
    ∃ st', NetStep st none st' ∧ st'.nid = st.nid + 2 ∧ st'.nextTs = st.nextTs ∧
      FramePres st st' [i, j] ∧
      HasNode st' st.nid ⟨.eraPos, []⟩ ∧ HasNode st' (st.nid + 1) ⟨.eraPos, []⟩ ∧
      HasWire st' (.cell st.nid 0) pN1 wN1 ∧ HasWire st' (.cell (st.nid + 1) 0) pN2 wN2 := by
  have hE := eraTwoPost_spec (st := st) (i := i) (j := j) (k1 := .eraPos) (k2 := .eraPos)
    hN1.2.2.1 hN2.2.2.1 hd hN1.symm hN2.symm (Or.inr rfl) (Or.inr rfl)
  exact ⟨_, NetStep.eraPosDupNeg hij hi hj h0 hN1 hN2 hoN1 hoN2 hd,
    hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2⟩

theorem dupPosEraNeg_step_spec {st : NetState} {i j : Nat} {wa w wP1 wP2 : Word} {pP1 pP2 : PortRef}
    (hij : i ≠ j) (hi : HasNode st i ⟨.dupPos, wa⟩) (hj : HasNode st j ⟨.eraNeg, []⟩)
    (h0 : HasWire st (.cell i 0) (.cell j 0) w)
    (hP1 : HasWire st (.cell i 1) pP1 wP1) (hP2 : HasWire st (.cell i 2) pP2 wP2)
    (hoP1 : pP1.notIn [i, j]) (hoP2 : pP2.notIn [i, j]) (hd : pP1 ≠ pP2) :
    ∃ st', NetStep st none st' ∧ st'.nid = st.nid + 2 ∧ st'.nextTs = st.nextTs ∧
      FramePres st st' [i, j] ∧
      HasNode st' st.nid ⟨.eraNeg, []⟩ ∧ HasNode st' (st.nid + 1) ⟨.eraNeg, []⟩ ∧
      HasWire st' (.cell st.nid 0) pP1 wP1 ∧ HasWire st' (.cell (st.nid + 1) 0) pP2 wP2 := by
  have hE := eraTwoPost_spec (st := st) (i := i) (j := j) (k1 := .eraNeg) (k2 := .eraNeg)
    hP1.2.2.1 hP2.2.2.1 hd hP1.symm hP2.symm (Or.inl rfl) (Or.inl rfl)
  exact ⟨_, NetStep.dupPosEraNeg hij hi hj h0 hP1 hP2 hoP1 hoP2 hd,
    hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2⟩

theorem eraPosEraNeg_step_spec {st : NetState} {i j : Nat} {w : Word}
    (hij : i ≠ j) (hi : HasNode st i ⟨.eraPos, []⟩) (hj : HasNode st j ⟨.eraNeg, []⟩)
    (h0 : HasWire st (.cell i 0) (.cell j 0) w) :
    ∃ st', NetStep st none st' ∧ st'.nid = st.nid ∧ st'.nextTs = st.nextTs ∧
      FramePres st st' [i, j] :=
  ⟨eraseTwo st i j, NetStep.eraPosEraNeg hij hi hj h0, rfl, rfl,
    ⟨Nat.le_refl _, fun _ _ hnot hnd => hasNode_eraseTwo_other hnot hnd,
     fun _ _ _ hx hy hww => hasWire_eraseTwo_other hx hy hww⟩⟩

theorem dupLam_step_spec {st : NetState} {i j : Nat} {wb w wL1 wL2 wN1 wN2 : Word}
    {pL1 pL2 pN1 pN2 : PortRef}
    (hij : i ≠ j) (hi : HasNode st i ⟨.lam, []⟩) (hj : HasNode st j ⟨.dupNeg, wb⟩)
    (h0 : HasWire st (.cell i 0) (.cell j 0) w)
    (hL1 : HasWire st (.cell i 1) pL1 wL1) (hL2 : HasWire st (.cell i 2) pL2 wL2)
    (hN1 : HasWire st (.cell j 1) pN1 wN1) (hN2 : HasWire st (.cell j 2) pN2 wN2)
    (hoL1 : pL1.notIn [i, j]) (hoL2 : pL2.notIn [i, j])
    (hoN1 : pN1.notIn [i, j]) (hoN2 : pN2.notIn [i, j])
    (hdLN11 : pL1 ≠ pN1) (hdLN12 : pL1 ≠ pN2) (hdLN21 : pL2 ≠ pN1) (hdLN22 : pL2 ≠ pN2)
    (hdLL : pL1 ≠ pL2) (hdNN : pN1 ≠ pN2) :
    let vW := catWord (catWord wb (invWord w)) [.neg st.nextTs]
    ∃ st', NetStep st none st' ∧ st'.nid = st.nid + 4 ∧ st'.nextTs = st.nextTs + 1 ∧
      FramePres st st' [i, j] ∧
      HasNode st' st.nid ⟨.lam, []⟩ ∧ HasNode st' (st.nid + 1) ⟨.lam, []⟩ ∧
      HasNode st' (st.nid + 2) ⟨.dupPos, vW⟩ ∧ HasNode st' (st.nid + 3) ⟨.dupNeg, vW⟩ ∧
      HasWire st' (.cell st.nid 0) pN1 (catWord w wN1) ∧
      HasWire st' (.cell (st.nid + 1) 0) pN2 (catWord w wN2) ∧
      HasWire st' (.cell (st.nid + 2) 0) pL1 wL1 ∧
      HasWire st' (.cell (st.nid + 3) 0) pL2 wL2 ∧
      HasWire st' (.cell (st.nid + 2) 1) (.cell st.nid 1) [] ∧
      HasWire st' (.cell (st.nid + 1) 1) (.cell (st.nid + 2) 2) [] ∧
      HasWire st' (.cell (st.nid + 3) 1) (.cell st.nid 2) [] ∧
      HasWire st' (.cell (st.nid + 1) 2) (.cell (st.nid + 3) 2) [] := by
  let vW := catWord (catWord wb (invWord w)) [.neg st.nextTs]
  let st0 := { eraseTwo st i j with nextTs := st.nextTs + 1 }
  let sA := alloc4 st0 .lam .lam .dupPos .dupNeg [] [] vW vW
  have hA := hasNode_alloc4 st0 .lam .lam .dupPos .dupNeg [] [] vW vW
  have hnidA : sA.nid = st.nid + 4 := hA.1
  have hstep := NetStep.dupLam hij hi hj h0 hL1 hL2 hN1 hN2 hoL1 hoL2 hoN1 hoN2
      hdLN11 hdLN12 hdLN21 hdLN22 hdLL hdNN
  have hW : ∀ (sX : NetState), sX.nid = st.nid + 4 →
      HasWire (linkList sX (dupLamArcs st.nid w wL1 wL2 wN1 wN2 pL1 pL2 pN1 pN2)) (.cell st.nid 0) pN1 (catWord w wN1) ∧
      HasWire (linkList sX (dupLamArcs st.nid w wL1 wL2 wN1 wN2 pL1 pL2 pN1 pN2)) (.cell (st.nid + 1) 0) pN2 (catWord w wN2) ∧
      HasWire (linkList sX (dupLamArcs st.nid w wL1 wL2 wN1 wN2 pL1 pL2 pN1 pN2)) (.cell (st.nid + 2) 0) pL1 wL1 ∧
      HasWire (linkList sX (dupLamArcs st.nid w wL1 wL2 wN1 wN2 pL1 pL2 pN1 pN2)) (.cell (st.nid + 3) 0) pL2 wL2 ∧
      HasWire (linkList sX (dupLamArcs st.nid w wL1 wL2 wN1 wN2 pL1 pL2 pN1 pN2)) (.cell (st.nid + 2) 1) (.cell st.nid 1) [] ∧
      HasWire (linkList sX (dupLamArcs st.nid w wL1 wL2 wN1 wN2 pL1 pL2 pN1 pN2)) (.cell (st.nid + 1) 1) (.cell (st.nid + 2) 2) [] ∧
      HasWire (linkList sX (dupLamArcs st.nid w wL1 wL2 wN1 wN2 pL1 pL2 pN1 pN2)) (.cell (st.nid + 3) 1) (.cell st.nid 2) [] ∧
      HasWire (linkList sX (dupLamArcs st.nid w wL1 wL2 wN1 wN2 pL1 pL2 pN1 pN2)) (.cell (st.nid + 1) 2) (.cell (st.nid + 3) 2) [] := by
    intro sX hnidX
    have hltN1 : pN1.ltBound sX.nid := portLtBound_mono hN1.2.2.1 (by rw [hnidX]; omega)
    have hltN2 : pN2.ltBound sX.nid := portLtBound_mono hN2.2.2.1 (by rw [hnidX]; omega)
    have hltL1 : pL1.ltBound sX.nid := portLtBound_mono hL1.2.2.1 (by rw [hnidX]; omega)
    have hltL2 : pL2.ltBound sX.nid := portLtBound_mono hL2.2.2.1 (by rw [hnidX]; omega)
    have hltC : ∀ k p, k < st.nid + 4 → (PortRef.cell k p).ltBound sX.nid := fun k p hk => by rw [hnidX]; exact hk
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine hasWire_linkList_idx (pref := []) (fresh_ne_old hN1.2.2.1 (by omega)) (hltC _ 0 (by omega)) hltN1 ?_ ?_
      · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h | h | h <;> cases h <;>
          exact ⟨by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega) | exact fresh_ne_old hN2.2.2.1 (by omega) | exact fresh_ne_old hL1.2.2.1 (by omega) | exact fresh_ne_old hL2.2.2.1 (by omega),
                 by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega) | exact fresh_ne_old hN2.2.2.1 (by omega) | exact fresh_ne_old hL1.2.2.1 (by omega) | exact fresh_ne_old hL2.2.2.1 (by omega)⟩
      · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h | h | h <;> cases h <;>
          exact ⟨by first | exact hdNN | exact hdLN11.symm | exact hdLN21.symm | exact portRef_ne_cell_of_lt hN1.2.2.1 (by omega) _,
                 by first | exact hdNN | exact hdLN11.symm | exact hdLN21.symm | exact portRef_ne_cell_of_lt hN1.2.2.1 (by omega) _⟩
    · refine hasWire_linkList_idx (pref := [(.cell st.nid 0, pN1, catWord w wN1)]) (fresh_ne_old hN2.2.2.1 (by omega)) (hltC _ 0 (by omega)) hltN2 ?_ ?_
      · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h | h <;> cases h <;>
          exact ⟨by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega) | exact fresh_ne_old hL1.2.2.1 (by omega) | exact fresh_ne_old hL2.2.2.1 (by omega),
                 by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega) | exact fresh_ne_old hL1.2.2.1 (by omega) | exact fresh_ne_old hL2.2.2.1 (by omega)⟩
      · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h | h <;> cases h <;>
          exact ⟨by first | exact hdLN12.symm | exact hdLN22.symm | exact portRef_ne_cell_of_lt hN2.2.2.1 (by omega) _,
                 by first | exact hdLN12.symm | exact hdLN22.symm | exact portRef_ne_cell_of_lt hN2.2.2.1 (by omega) _⟩
    · refine hasWire_linkList_idx (pref := [(.cell st.nid 0, pN1, catWord w wN1), (.cell (st.nid + 1) 0, pN2, catWord w wN2)])
        (fresh_ne_old hL1.2.2.1 (by omega)) (hltC _ 0 (by omega)) hltL1 ?_ ?_
      · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h <;> cases h <;>
          exact ⟨by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega) | exact fresh_ne_old hL2.2.2.1 (by omega),
                 by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega) | exact fresh_ne_old hL2.2.2.1 (by omega)⟩
      · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h <;> cases h <;>
          exact ⟨by first | exact hdLL | exact portRef_ne_cell_of_lt hL1.2.2.1 (by omega) _,
                 by first | exact hdLL | exact portRef_ne_cell_of_lt hL1.2.2.1 (by omega) _⟩
    · refine hasWire_linkList_idx (pref := [(.cell st.nid 0, pN1, catWord w wN1), (.cell (st.nid + 1) 0, pN2, catWord w wN2), (.cell (st.nid + 2) 0, pL1, wL1)])
        (fresh_ne_old hL2.2.2.1 (by omega)) (hltC _ 0 (by omega)) hltL2 ?_ ?_
      · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h <;> cases h <;>
          exact ⟨by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega),
                 by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega)⟩
      · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h <;> cases h <;>
          exact ⟨portRef_ne_cell_of_lt hL2.2.2.1 (by omega) _, portRef_ne_cell_of_lt hL2.2.2.1 (by omega) _⟩
    · refine hasWire_linkList_idx (pref := [(.cell st.nid 0, pN1, catWord w wN1), (.cell (st.nid + 1) 0, pN2, catWord w wN2), (.cell (st.nid + 2) 0, pL1, wL1), (.cell (st.nid + 3) 0, pL2, wL2)])
        (cell_ne_id (by omega)) (hltC _ 1 (by omega)) (hltC _ 1 (by omega)) ?_ ?_
      · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h <;> cases h <;>
          exact ⟨by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega),
                 by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega)⟩
      · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h <;> cases h <;>
          exact ⟨by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega),
                 by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega)⟩
    · refine (hasWire_linkList_idx (pref := [(.cell st.nid 0, pN1, catWord w wN1), (.cell (st.nid + 1) 0, pN2, catWord w wN2), (.cell (st.nid + 2) 0, pL1, wL1), (.cell (st.nid + 3) 0, pL2, wL2), (.cell (st.nid + 2) 1, .cell st.nid 1, [])])
        (cell_ne_id (by omega)) (hltC _ 2 (by omega)) (hltC _ 1 (by omega)) ?_ ?_).symm
      · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h <;> cases h <;>
          exact ⟨by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega),
                 by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega)⟩
      · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h <;> cases h <;>
          exact ⟨by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega),
                 by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega)⟩
    · refine hasWire_linkList_idx (pref := [(.cell st.nid 0, pN1, catWord w wN1), (.cell (st.nid + 1) 0, pN2, catWord w wN2), (.cell (st.nid + 2) 0, pL1, wL1), (.cell (st.nid + 3) 0, pL2, wL2), (.cell (st.nid + 2) 1, .cell st.nid 1, []), (.cell (st.nid + 2) 2, .cell (st.nid + 1) 1, [])])
        (cell_ne_id (by omega)) (hltC _ 1 (by omega)) (hltC _ 2 (by omega)) ?_ ?_
      · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; cases hm
        exact ⟨cell_ne_port (by omega), cell_ne_id (by omega)⟩
      · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; cases hm
        exact ⟨cell_ne_id (by omega), cell_ne_id (by omega)⟩
    · exact (hasWire_linkList_idx (pref := [(.cell st.nid 0, pN1, catWord w wN1), (.cell (st.nid + 1) 0, pN2, catWord w wN2), (.cell (st.nid + 2) 0, pL1, wL1), (.cell (st.nid + 3) 0, pL2, wL2), (.cell (st.nid + 2) 1, .cell st.nid 1, []), (.cell (st.nid + 2) 2, .cell (st.nid + 1) 1, []), (.cell (st.nid + 3) 1, .cell st.nid 2, [])])
        (cell_ne_id (by omega)) (hltC _ 2 (by omega)) (hltC _ 2 (by omega)) id id).symm
  have hWA := hW sA hnidA
  refine ⟨dupLamPost st i j wb w pL1 pL2 pN1 pN2 wL1 wL2 wN1 wN2, hstep,
    by unfold dupLamPost; rw [nid_linkList]; exact hnidA,
    by unfold dupLamPost; rw [nextTs_linkList]; exact hA.2.1,
    ?_,
    (hasNode_linkList _ _ sA _).mpr hA.2.2.1,
    (hasNode_linkList _ _ sA _).mpr hA.2.2.2.1,
    (hasNode_linkList _ _ sA _).mpr hA.2.2.2.2.1,
    (hasNode_linkList _ _ sA _).mpr hA.2.2.2.2.2.1,
    hWA.1, hWA.2.1, hWA.2.2.1, hWA.2.2.2.1, hWA.2.2.2.2.1, hWA.2.2.2.2.2.1, hWA.2.2.2.2.2.2.1, hWA.2.2.2.2.2.2.2⟩
  refine ⟨by unfold dupLamPost; rw [nid_linkList, hnidA]; omega,
          fun id c hnot hnd => (hasNode_linkList id c sA _).mpr (hA.2.2.2.2.2.2.1 _ _ (hasNode_eraseTwo_other hnot hnd)),
          fun x y ww hx hy hww => ?_⟩
  have ⟨hxL1, hyL1⟩ := ne_of_hasWire_outside_two hx hy hww hL1.symm (Or.inl rfl)
  have ⟨hxL2, hyL2⟩ := ne_of_hasWire_outside_two hx hy hww hL2.symm (Or.inl rfl)
  have ⟨hxN1, hyN1⟩ := ne_of_hasWire_outside_two hx hy hww hN1.symm (Or.inr rfl)
  have ⟨hxN2, hyN2⟩ := ne_of_hasWire_outside_two hx hy hww hN2.symm (Or.inr rfl)
  refine hasWire_linkList_other (hA.2.2.2.2.2.2.2 _ _ _ (hasWire_eraseTwo_other hx hy hww)) ?_ ?_
  · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
    simp only [dupLamArcs, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h | h | h <;> cases h <;>
      exact ⟨by first | exact hxN1 | exact hxN2 | exact hxL1 | exact hxL2 | exact portRef_ne_cell_of_lt hww.2.1 (by omega) _,
             by first | exact hxN1 | exact hxN2 | exact hxL1 | exact hxL2 | exact portRef_ne_cell_of_lt hww.2.1 (by omega) _⟩
  · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
    simp only [dupLamArcs, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h | h | h <;> cases h <;>
      exact ⟨by first | exact hyN1 | exact hyN2 | exact hyL1 | exact hyL2 | exact portRef_ne_cell_of_lt hww.2.2.1 (by omega) _,
             by first | exact hyN1 | exact hyN2 | exact hyL1 | exact hyL2 | exact portRef_ne_cell_of_lt hww.2.2.1 (by omega) _⟩

theorem dupApp_step_spec {st : NetState} {i j : Nat} {wa w wA1 wA2 : Word}
    {pP1 pP2 pA1 pA2 : PortRef}
    (hij : i ≠ j) (hi : HasNode st i ⟨.dupPos, wa⟩) (hj : HasNode st j ⟨.app, []⟩)
    (h0 : HasWire st (.cell i 0) (.cell j 0) w)
    (hP1 : HasWire st (.cell i 1) pP1 []) (hP2 : HasWire st (.cell i 2) pP2 [])
    (hA1 : HasWire st (.cell j 1) pA1 wA1) (hA2 : HasWire st (.cell j 2) pA2 wA2)
    (hoP1 : pP1.notIn [i, j]) (hoP2 : pP2.notIn [i, j])
    (hoA1 : pA1.notIn [i, j]) (hoA2 : pA2.notIn [i, j])
    (hdPA11 : pP1 ≠ pA1) (hdPA12 : pP1 ≠ pA2) (hdPA21 : pP2 ≠ pA1) (hdPA22 : pP2 ≠ pA2)
    (hdPP : pP1 ≠ pP2) (hdAA : pA1 ≠ pA2) :
    let vW := catWord wa w
    ∃ st', NetStep st none st' ∧ st'.nid = st.nid + 4 ∧ st'.nextTs = st.nextTs ∧
      FramePres st st' [i, j] ∧
      HasNode st' st.nid ⟨.app, []⟩ ∧ HasNode st' (st.nid + 1) ⟨.app, []⟩ ∧
      HasNode st' (st.nid + 2) ⟨.dupNeg, vW⟩ ∧ HasNode st' (st.nid + 3) ⟨.dupPos, vW⟩ ∧
      HasWire st' pP1 (.cell st.nid 0) w ∧
      HasWire st' pP2 (.cell (st.nid + 1) 0) w ∧
      HasWire st' (.cell (st.nid + 2) 0) pA1 wA1 ∧
      HasWire st' (.cell (st.nid + 3) 0) pA2 wA2 ∧
      HasWire st' (.cell (st.nid + 2) 1) (.cell st.nid 1) [] ∧
      HasWire st' (.cell (st.nid + 3) 1) (.cell st.nid 2) [] ∧
      HasWire st' (.cell (st.nid + 1) 1) (.cell (st.nid + 2) 2) [] ∧
      HasWire st' (.cell (st.nid + 1) 2) (.cell (st.nid + 3) 2) [] := by
  let vW := catWord wa w
  let sA := alloc4 (eraseTwo st i j) .app .app .dupNeg .dupPos [] [] vW vW
  have hA := hasNode_alloc4 (eraseTwo st i j) .app .app .dupNeg .dupPos [] [] vW vW
  have hnidA : sA.nid = st.nid + 4 := hA.1
  have hstep := NetStep.dupApp hij hi hj h0 hP1 hP2 hA1 hA2 hoP1 hoP2 hoA1 hoA2
      hdPA11 hdPA12 hdPA21 hdPA22 hdPP hdAA
  have hltP1 : pP1.ltBound sA.nid := portLtBound_mono hP1.2.2.1 (by rw [hnidA]; omega)
  have hltP2 : pP2.ltBound sA.nid := portLtBound_mono hP2.2.2.1 (by rw [hnidA]; omega)
  have hltA1 : pA1.ltBound sA.nid := portLtBound_mono hA1.2.2.1 (by rw [hnidA]; omega)
  have hltA2 : pA2.ltBound sA.nid := portLtBound_mono hA2.2.2.1 (by rw [hnidA]; omega)
  have hltC : ∀ k p, k < st.nid + 4 → (PortRef.cell k p).ltBound sA.nid := fun k p hk => by rw [hnidA]; exact hk
  refine ⟨dupAppPost st i j wa w pP1 pP2 pA1 pA2 [] [] wA1 wA2, hstep,
    by unfold dupAppPost; rw [nid_linkList]; exact hnidA,
    by unfold dupAppPost; rw [nextTs_linkList]; exact hA.2.1,
    ?_,
    (hasNode_linkList _ _ sA _).mpr hA.2.2.1,
    (hasNode_linkList _ _ sA _).mpr hA.2.2.2.1,
    (hasNode_linkList _ _ sA _).mpr hA.2.2.2.2.1,
    (hasNode_linkList _ _ sA _).mpr hA.2.2.2.2.2.1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by unfold dupAppPost; rw [nid_linkList, hnidA]; omega,
            fun id c hnot hnd => (hasNode_linkList id c sA _).mpr (hA.2.2.2.2.2.2.1 _ _ (hasNode_eraseTwo_other hnot hnd)),
            fun x y ww hx hy hww => ?_⟩
    have ⟨hxP1, hyP1⟩ := ne_of_hasWire_outside_two hx hy hww hP1.symm (Or.inl rfl)
    have ⟨hxP2, hyP2⟩ := ne_of_hasWire_outside_two hx hy hww hP2.symm (Or.inl rfl)
    have ⟨hxA1, hyA1⟩ := ne_of_hasWire_outside_two hx hy hww hA1.symm (Or.inr rfl)
    have ⟨hxA2, hyA2⟩ := ne_of_hasWire_outside_two hx hy hww hA2.symm (Or.inr rfl)
    refine hasWire_linkList_other (hA.2.2.2.2.2.2.2 _ _ _ (hasWire_eraseTwo_other hx hy hww)) ?_ ?_
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [dupAppArcs, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h | h | h <;> cases h <;>
        exact ⟨by first | exact hxP1 | exact hxP2 | exact hxA1 | exact hxA2 | exact portRef_ne_cell_of_lt hww.2.1 (by omega) _,
               by first | exact hxP1 | exact hxP2 | exact hxA1 | exact hxA2 | exact portRef_ne_cell_of_lt hww.2.1 (by omega) _⟩
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [dupAppArcs, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h | h | h <;> cases h <;>
        exact ⟨by first | exact hyP1 | exact hyP2 | exact hyA1 | exact hyA2 | exact portRef_ne_cell_of_lt hww.2.2.1 (by omega) _,
               by first | exact hyP1 | exact hyP2 | exact hyA1 | exact hyA2 | exact portRef_ne_cell_of_lt hww.2.2.1 (by omega) _⟩
  · refine hasWire_linkList_idx (pref := []) (portRef_ne_cell_of_lt hP1.2.2.1 (by omega) 0) hltP1 (hltC _ 0 (by omega)) ?_ ?_
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h | h <;> cases h <;>
        exact ⟨by first | exact hdPP | exact hdPA11 | exact hdPA12 | exact portRef_ne_cell_of_lt hP1.2.2.1 (by omega) _,
               by first | exact hdPP | exact hdPA11 | exact hdPA12 | exact portRef_ne_cell_of_lt hP1.2.2.1 (by omega) _⟩
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h | h <;> cases h <;>
        exact ⟨by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega) | exact fresh_ne_old hP2.2.2.1 (by omega) | exact fresh_ne_old hA1.2.2.1 (by omega) | exact fresh_ne_old hA2.2.2.1 (by omega),
               by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega) | exact fresh_ne_old hP2.2.2.1 (by omega) | exact fresh_ne_old hA1.2.2.1 (by omega) | exact fresh_ne_old hA2.2.2.1 (by omega)⟩
  · refine hasWire_linkList_idx (pref := [(pP1, .cell st.nid 0, w)]) (portRef_ne_cell_of_lt hP2.2.2.1 (by omega) 0) hltP2 (hltC _ 0 (by omega)) ?_ ?_
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h <;> cases h <;>
        exact ⟨by first | exact hdPA21 | exact hdPA22 | exact portRef_ne_cell_of_lt hP2.2.2.1 (by omega) _,
               by first | exact hdPA21 | exact hdPA22 | exact portRef_ne_cell_of_lt hP2.2.2.1 (by omega) _⟩
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h <;> cases h <;>
        exact ⟨by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega) | exact fresh_ne_old hA1.2.2.1 (by omega) | exact fresh_ne_old hA2.2.2.1 (by omega),
               by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega) | exact fresh_ne_old hA1.2.2.1 (by omega) | exact fresh_ne_old hA2.2.2.1 (by omega)⟩
  · refine hasWire_linkList_idx (pref := [(pP1, .cell st.nid 0, w), (pP2, .cell (st.nid + 1) 0, w)])
      (fresh_ne_old hA1.2.2.1 (by omega)) (hltC _ 0 (by omega)) hltA1 ?_ ?_
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h <;> cases h <;>
        exact ⟨by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega) | exact fresh_ne_old hA2.2.2.1 (by omega),
               by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega) | exact fresh_ne_old hA2.2.2.1 (by omega)⟩
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h <;> cases h <;>
        exact ⟨by first | exact hdAA | exact portRef_ne_cell_of_lt hA1.2.2.1 (by omega) _,
               by first | exact hdAA | exact portRef_ne_cell_of_lt hA1.2.2.1 (by omega) _⟩
  · refine hasWire_linkList_idx (pref := [(pP1, .cell st.nid 0, w), (pP2, .cell (st.nid + 1) 0, w), (.cell (st.nid + 2) 0, pA1, wA1)])
      (fresh_ne_old hA2.2.2.1 (by omega)) (hltC _ 0 (by omega)) hltA2 ?_ ?_
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h <;> cases h <;>
        exact ⟨by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega),
               by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega)⟩
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h <;> cases h <;>
        exact ⟨portRef_ne_cell_of_lt hA2.2.2.1 (by omega) _, portRef_ne_cell_of_lt hA2.2.2.1 (by omega) _⟩
  · refine (hasWire_linkList_idx (pref := [(pP1, .cell st.nid 0, w), (pP2, .cell (st.nid + 1) 0, w), (.cell (st.nid + 2) 0, pA1, wA1), (.cell (st.nid + 3) 0, pA2, wA2)])
      (cell_ne_id (by omega)) (hltC _ 1 (by omega)) (hltC _ 1 (by omega)) ?_ ?_).symm
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h <;> cases h <;>
        exact ⟨by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega),
               by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega)⟩
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h <;> cases h <;>
        exact ⟨by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega),
               by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega)⟩
  · refine (hasWire_linkList_idx (pref := [(pP1, .cell st.nid 0, w), (pP2, .cell (st.nid + 1) 0, w), (.cell (st.nid + 2) 0, pA1, wA1), (.cell (st.nid + 3) 0, pA2, wA2), (.cell st.nid 1, .cell (st.nid + 2) 1, [])])
      (cell_ne_id (by omega)) (hltC _ 2 (by omega)) (hltC _ 1 (by omega)) ?_ ?_).symm
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h <;> cases h <;>
        exact ⟨by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega),
               by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega)⟩
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h <;> cases h <;>
        exact ⟨by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega),
               by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega)⟩
  · refine hasWire_linkList_idx (pref := [(pP1, .cell st.nid 0, w), (pP2, .cell (st.nid + 1) 0, w), (.cell (st.nid + 2) 0, pA1, wA1), (.cell (st.nid + 3) 0, pA2, wA2), (.cell st.nid 1, .cell (st.nid + 2) 1, []), (.cell st.nid 2, .cell (st.nid + 3) 1, [])])
      (cell_ne_id (by omega)) (hltC _ 1 (by omega)) (hltC _ 2 (by omega)) ?_ ?_
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; cases hm
      exact ⟨cell_ne_port (by omega), cell_ne_id (by omega)⟩
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; cases hm
      exact ⟨cell_ne_id (by omega), cell_ne_id (by omega)⟩
  · exact hasWire_linkList_idx (pref := [(pP1, .cell st.nid 0, w), (pP2, .cell (st.nid + 1) 0, w), (.cell (st.nid + 2) 0, pA1, wA1), (.cell (st.nid + 3) 0, pA2, wA2), (.cell st.nid 1, .cell (st.nid + 2) 1, []), (.cell st.nid 2, .cell (st.nid + 3) 1, []), (.cell (st.nid + 1) 1, .cell (st.nid + 2) 2, [])])
      (cell_ne_id (by omega)) (hltC _ 2 (by omega)) (hltC _ 2 (by omega)) id id

theorem dupComm_step_spec {st : NetState} {i j : Nat} {wa wb : Word} {cmp : Sign3}
    {pP1 pP2 pN1 pN2 : PortRef}
    (hij : i ≠ j) (hi : HasNode st i ⟨.dupPos, wa⟩) (hj : HasNode st j ⟨.dupNeg, wb⟩)
    (h0 : HasWire st (.cell i 0) (.cell j 0) [])
    (hP1 : HasWire st (.cell i 1) pP1 []) (hP2 : HasWire st (.cell i 2) pP2 [])
    (hN1 : HasWire st (.cell j 1) pN1 []) (hN2 : HasWire st (.cell j 2) pN2 [])
    (hoP1 : pP1.notIn [i, j]) (hoP2 : pP2.notIn [i, j])
    (hoN1 : pN1.notIn [i, j]) (hoN2 : pN2.notIn [i, j])
    (hdPN11 : pP1 ≠ pN1) (hdPN12 : pP1 ≠ pN2) (hdPN21 : pP2 ≠ pN1) (hdPN22 : pP2 ≠ pN2)
    (hdPP : pP1 ≠ pP2) (hdNN : pN1 ≠ pN2)
    (hcmp : stackCmp3 (evalWord (catWord wa (invWord wb)) [0]) [0] = cmp)
    (hnz : cmp ≠ .zero) :
    let z := catWord wa (invWord wb)
    let zPos := if cmp = .pos then z else invWord z
    ∃ st', NetStep st (some zPos) st' ∧ st'.nid = st.nid + 4 ∧ st'.nextTs = st.nextTs ∧
      FramePres st st' [i, j] ∧
      HasNode st' st.nid ⟨.dupNeg, wb⟩ ∧ HasNode st' (st.nid + 1) ⟨.dupNeg, wb⟩ ∧
      HasNode st' (st.nid + 2) ⟨.dupPos, wa⟩ ∧ HasNode st' (st.nid + 3) ⟨.dupPos, wa⟩ ∧
      HasWire st' (.cell st.nid 0) pP1 [] ∧
      HasWire st' pP2 (.cell (st.nid + 1) 0) [] ∧
      HasWire st' (.cell (st.nid + 2) 0) pN1 [] ∧
      HasWire st' (.cell (st.nid + 3) 0) pN2 [] ∧
      HasWire st' (.cell st.nid 1) (.cell (st.nid + 2) 1) [] ∧
      HasWire st' (.cell st.nid 2) (.cell (st.nid + 3) 1) [] ∧
      HasWire st' (.cell (st.nid + 1) 1) (.cell (st.nid + 2) 2) [] ∧
      HasWire st' (.cell (st.nid + 1) 2) (.cell (st.nid + 3) 2) [] := by
  have hcmp' : stackCmp3 (evalWord (catWord (catWord wa []) (invWord wb)) [0]) [0] = cmp := by
    simpa [catWord_nil_right] using hcmp
  let sA := alloc4 (eraseTwo st i j) .dupNeg .dupNeg .dupPos .dupPos (catWord wb (invWord [])) (catWord wb (invWord [])) (catWord wa []) (catWord wa [])
  have hA := hasNode_alloc4 (eraseTwo st i j) .dupNeg .dupNeg .dupPos .dupPos (catWord wb (invWord [])) (catWord wb (invWord [])) (catWord wa []) (catWord wa [])
  have hnidA : sA.nid = st.nid + 4 := hA.1
  have hstep : NetStep st (some (if cmp = .pos then catWord wa (invWord wb) else invWord (catWord wa (invWord wb))))
      (dupCommPost st i j wa wb [] pP1 pP2 pN1 pN2 [] [] [] []) := by
    have h0' := NetStep.dupComm hij hi hj h0 hP1 hP2 hN1 hN2 hoP1 hoP2 hoN1 hoN2
        hdPN11 hdPN12 hdPN21 hdPN22 hdPP hdNN hcmp' hnz
    simpa [commEmitWord, catWord_nil_right] using h0'
  have hltP1 : pP1.ltBound sA.nid := portLtBound_mono hP1.2.2.1 (by rw [hnidA]; omega)
  have hltP2 : pP2.ltBound sA.nid := portLtBound_mono hP2.2.2.1 (by rw [hnidA]; omega)
  have hltN1 : pN1.ltBound sA.nid := portLtBound_mono hN1.2.2.1 (by rw [hnidA]; omega)
  have hltN2 : pN2.ltBound sA.nid := portLtBound_mono hN2.2.2.1 (by rw [hnidA]; omega)
  have hltC : ∀ k p, k < st.nid + 4 → (PortRef.cell k p).ltBound sA.nid := fun k p hk => by rw [hnidA]; exact hk
  refine ⟨dupCommPost st i j wa wb [] pP1 pP2 pN1 pN2 [] [] [] [], hstep,
    by unfold dupCommPost; rw [nid_linkList]; exact hnidA,
    by unfold dupCommPost; rw [nextTs_linkList]; exact hA.2.1,
    ?_,
    by have hwb : catWord wb (invWord []) = wb := by simp [invWord, catWord_nil_right]
       have hn := (hasNode_linkList st.nid ⟨.dupNeg, catWord wb (invWord [])⟩ sA (dupCommArcs st.nid [] [] [] [] [] pP1 pP2 pN1 pN2)).mpr hA.2.2.1
       rw [hwb] at hn; exact hn,
    by have hwb : catWord wb (invWord []) = wb := by simp [invWord, catWord_nil_right]
       have hn := (hasNode_linkList (st.nid + 1) ⟨.dupNeg, catWord wb (invWord [])⟩ sA (dupCommArcs st.nid [] [] [] [] [] pP1 pP2 pN1 pN2)).mpr hA.2.2.2.1
       rw [hwb] at hn; exact hn,
    by have hwa : catWord wa [] = wa := catWord_nil_right wa
       have hn := (hasNode_linkList (st.nid + 2) ⟨.dupPos, catWord wa []⟩ sA (dupCommArcs st.nid [] [] [] [] [] pP1 pP2 pN1 pN2)).mpr hA.2.2.2.2.1
       rw [hwa] at hn; exact hn,
    by have hwa : catWord wa [] = wa := catWord_nil_right wa
       have hn := (hasNode_linkList (st.nid + 3) ⟨.dupPos, catWord wa []⟩ sA (dupCommArcs st.nid [] [] [] [] [] pP1 pP2 pN1 pN2)).mpr hA.2.2.2.2.2.1
       rw [hwa] at hn; exact hn,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by unfold dupCommPost; rw [nid_linkList, hnidA]; omega,
            fun id c hnot hnd => (hasNode_linkList id c sA _).mpr (hA.2.2.2.2.2.2.1 _ _ (hasNode_eraseTwo_other hnot hnd)),
            fun x y ww hx hy hww => ?_⟩
    have ⟨hxP1, hyP1⟩ := ne_of_hasWire_outside_two hx hy hww hP1.symm (Or.inl rfl)
    have ⟨hxP2, hyP2⟩ := ne_of_hasWire_outside_two hx hy hww hP2.symm (Or.inl rfl)
    have ⟨hxN1, hyN1⟩ := ne_of_hasWire_outside_two hx hy hww hN1.symm (Or.inr rfl)
    have ⟨hxN2, hyN2⟩ := ne_of_hasWire_outside_two hx hy hww hN2.symm (Or.inr rfl)
    refine hasWire_linkList_other (hA.2.2.2.2.2.2.2 _ _ _ (hasWire_eraseTwo_other hx hy hww)) ?_ ?_
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [dupCommArcs, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h | h | h <;> cases h <;>
        exact ⟨by first | exact hxP1 | exact hxP2 | exact hxN1 | exact hxN2 | exact portRef_ne_cell_of_lt hww.2.1 (by omega) _,
               by first | exact hxP1 | exact hxP2 | exact hxN1 | exact hxN2 | exact portRef_ne_cell_of_lt hww.2.1 (by omega) _⟩
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [dupCommArcs, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h | h | h <;> cases h <;>
        exact ⟨by first | exact hyP1 | exact hyP2 | exact hyN1 | exact hyN2 | exact portRef_ne_cell_of_lt hww.2.2.1 (by omega) _,
               by first | exact hyP1 | exact hyP2 | exact hyN1 | exact hyN2 | exact portRef_ne_cell_of_lt hww.2.2.1 (by omega) _⟩
  · refine hasWire_linkList_idx (pref := []) (fresh_ne_old hP1.2.2.1 (by omega)) (hltC _ 0 (by omega)) hltP1 ?_ ?_
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h | h <;> cases h <;>
        exact ⟨by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega) | exact fresh_ne_old hP2.2.2.1 (by omega) | exact fresh_ne_old hN1.2.2.1 (by omega) | exact fresh_ne_old hN2.2.2.1 (by omega),
               by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega) | exact fresh_ne_old hP2.2.2.1 (by omega) | exact fresh_ne_old hN1.2.2.1 (by omega) | exact fresh_ne_old hN2.2.2.1 (by omega)⟩
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h | h <;> cases h <;>
        exact ⟨by first | exact hdPP | exact hdPN11 | exact hdPN12 | exact portRef_ne_cell_of_lt hP1.2.2.1 (by omega) _,
               by first | exact hdPP | exact hdPN11 | exact hdPN12 | exact portRef_ne_cell_of_lt hP1.2.2.1 (by omega) _⟩
  · refine (hasWire_linkList_idx (pref := [(.cell st.nid 0, pP1, [])]) (fresh_ne_old hP2.2.2.1 (by omega)) (hltC _ 0 (by omega)) hltP2 ?_ ?_).symm
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h <;> cases h <;>
        exact ⟨by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega) | exact fresh_ne_old hN1.2.2.1 (by omega) | exact fresh_ne_old hN2.2.2.1 (by omega),
               by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega) | exact fresh_ne_old hN1.2.2.1 (by omega) | exact fresh_ne_old hN2.2.2.1 (by omega)⟩
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h <;> cases h <;>
        exact ⟨by first | exact hdPN21 | exact hdPN22 | exact portRef_ne_cell_of_lt hP2.2.2.1 (by omega) _,
               by first | exact hdPN21 | exact hdPN22 | exact portRef_ne_cell_of_lt hP2.2.2.1 (by omega) _⟩
  · refine hasWire_linkList_idx (pref := [(.cell st.nid 0, pP1, []), (.cell (st.nid + 1) 0, pP2, [])])
      (fresh_ne_old hN1.2.2.1 (by omega)) (hltC _ 0 (by omega)) hltN1 ?_ ?_
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h <;> cases h <;>
        exact ⟨by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega) | exact fresh_ne_old hN2.2.2.1 (by omega),
               by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega) | exact fresh_ne_old hN2.2.2.1 (by omega)⟩
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h <;> cases h <;>
        exact ⟨by first | exact hdNN | exact portRef_ne_cell_of_lt hN1.2.2.1 (by omega) _,
               by first | exact hdNN | exact portRef_ne_cell_of_lt hN1.2.2.1 (by omega) _⟩
  · refine hasWire_linkList_idx (pref := [(.cell st.nid 0, pP1, []), (.cell (st.nid + 1) 0, pP2, []), (.cell (st.nid + 2) 0, pN1, [])])
      (fresh_ne_old hN2.2.2.1 (by omega)) (hltC _ 0 (by omega)) hltN2 ?_ ?_
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h <;> cases h <;>
        exact ⟨by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega),
               by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega)⟩
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h <;> cases h <;>
        exact ⟨portRef_ne_cell_of_lt hN2.2.2.1 (by omega) _, portRef_ne_cell_of_lt hN2.2.2.1 (by omega) _⟩
  · refine hasWire_linkList_idx (pref := [(.cell st.nid 0, pP1, []), (.cell (st.nid + 1) 0, pP2, []), (.cell (st.nid + 2) 0, pN1, []), (.cell (st.nid + 3) 0, pN2, [])])
      (cell_ne_id (by omega)) (hltC _ 1 (by omega)) (hltC _ 1 (by omega)) ?_ ?_
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h <;> cases h <;>
        exact ⟨by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega),
               by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega)⟩
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h <;> cases h <;>
        exact ⟨by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega),
               by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega)⟩
  · refine hasWire_linkList_idx (pref := [(.cell st.nid 0, pP1, []), (.cell (st.nid + 1) 0, pP2, []), (.cell (st.nid + 2) 0, pN1, []), (.cell (st.nid + 3) 0, pN2, []), (.cell st.nid 1, .cell (st.nid + 2) 1, [])])
      (cell_ne_id (by omega)) (hltC _ 2 (by omega)) (hltC _ 1 (by omega)) ?_ ?_
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h <;> cases h <;>
        exact ⟨by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega),
               by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega)⟩
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h <;> cases h <;>
        exact ⟨by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega),
               by first | exact cell_ne_id (by omega) | exact cell_ne_port (by omega)⟩
  · refine hasWire_linkList_idx (pref := [(.cell st.nid 0, pP1, []), (.cell (st.nid + 1) 0, pP2, []), (.cell (st.nid + 2) 0, pN1, []), (.cell (st.nid + 3) 0, pN2, []), (.cell st.nid 1, .cell (st.nid + 2) 1, []), (.cell st.nid 2, .cell (st.nid + 3) 1, [])])
      (cell_ne_id (by omega)) (hltC _ 1 (by omega)) (hltC _ 2 (by omega)) ?_ ?_
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; cases hm
      exact ⟨cell_ne_port (by omega), cell_ne_id (by omega)⟩
    · refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; cases hm
      exact ⟨cell_ne_id (by omega), cell_ne_id (by omega)⟩
  · exact hasWire_linkList_idx (pref := [(.cell st.nid 0, pP1, []), (.cell (st.nid + 1) 0, pP2, []), (.cell (st.nid + 2) 0, pN1, []), (.cell (st.nid + 3) 0, pN2, []), (.cell st.nid 1, .cell (st.nid + 2) 1, []), (.cell st.nid 2, .cell (st.nid + 3) 1, []), (.cell (st.nid + 1) 1, .cell (st.nid + 2) 2, [])])
      (cell_ne_id (by omega)) (hltC _ 2 (by omega)) (hltC _ 2 (by omega)) id id

/-- Macro-Lemma 2 (`soliton_dup_lam`): 2 `NetStep`s (`dupLam` + `lamEraNeg`), `nextTs += 1`, 0 COMM words. -/
theorem soliton_dup_lam {st : NetState} {i b eb : Nat} {wb w wL1 wL2 : Word}
    {pL1 pL2 pB1 : PortRef}
    (hib : i ≠ b) (hieb : i ≠ eb)
    (hi : HasNode st i ⟨.lam, []⟩)
    (hB : BeadN st b eb wb pB1 (.cell i 0) (invWord w))
    (hL1 : HasWire st (.cell i 1) pL1 wL1)
    (hL2 : HasWire st (.cell i 2) pL2 wL2)
    (hoL1 : pL1.notIn [i, b, eb]) (hoL2 : pL2.notIn [i, b, eb]) (hoB1 : pB1.notIn [i, b, eb]) :
    let vW := catWord (catWord wb (invWord w)) [.neg st.nextTs]
    ∃ st' c0 f0 e0 f1 e1,
      NetSteps st 2 [] st' ∧ st'.nextTs = st.nextTs + 1 ∧
      FramePres st st' [i, b, eb] ∧
      st.nid ≤ c0 ∧ st.nid ≤ f0 ∧ st.nid ≤ e0 ∧ st.nid ≤ f1 ∧ st.nid ≤ e1 ∧
      c0 ≠ f0 ∧ c0 ≠ e0 ∧ c0 ≠ f1 ∧ c0 ≠ e1 ∧ f0 ≠ e0 ∧ f0 ≠ f1 ∧ f0 ≠ e1 ∧ e0 ≠ f1 ∧ e0 ≠ e1 ∧ f1 ≠ e1 ∧
      HasNode st' c0 ⟨.lam, []⟩ ∧
      HasWire st' (.cell c0 0) pB1 w ∧
      BeadP st' f0 e0 vW (.cell c0 1) pL1 wL1 ∧
      BeadN st' f1 e1 vW (.cell c0 2) pL2 wL2 := by
  have h0 : HasWire st (.cell i 0) (.cell b 0) w := by simpa [invWord_invWord] using hB.h0.symm
  have hoL1_ib : pL1.notIn [i, b] := portNotIn_sub hoL1 (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl <;> simp)
  have hoL2_ib : pL2.notIn [i, b] := portNotIn_sub hoL2 (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl <;> simp)
  have hoB1_ib : pB1.notIn [i, b] := portNotIn_sub hoB1 (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl <;> simp)
  have hoEB_ib : (PortRef.cell eb 0).notIn [i, b] := by simp [PortRef.notIn, hieb.symm, hB.hne.symm]
  have hdLN11 : pL1 ≠ pB1 := HasWire.ne_of_mate_ne hL1.symm hB.h1.symm (by intro h; cases h; exact hib rfl)
  have hdLN12 : pL1 ≠ .cell eb 0 := portRef_ne_of_notIn hoL1 (by simp) 0
  have hdLN21 : pL2 ≠ pB1 := HasWire.ne_of_mate_ne hL2.symm hB.h1.symm (by intro h; cases h)
  have hdLN22 : pL2 ≠ .cell eb 0 := portRef_ne_of_notIn hoL2 (by simp) 0
  have hdLL : pL1 ≠ pL2 := HasWire.ne_of_mate_ne hL1.symm hL2.symm (by intro h; cases h)
  have hdNN : pB1 ≠ .cell eb 0 := portRef_ne_of_notIn hoB1 (by simp) 0
  obtain ⟨s1, hstep1, hs1_nid, hs1_ts, hF1, hnc0, hnc1, hnf0, hnf1,
          hwc0_pB1, hwc1_eb, hwf0_pL1, hwf1_pL2, hwf0_c0, hwc1_f0, hwf1_c0, hwc1_f1⟩ :=
    dupLam_step_spec hib hi hB.hN h0 hL1 hL2 hB.h1 hB.h2 hoL1_ib hoL2_ib hoB1_ib hoEB_ib
      hdLN11 hdLN12 hdLN21 hdLN22 hdLL hdNN
  have heb_lt : eb < st.nid := hB.hE.1
  have hneb : HasNode s1 eb ⟨.eraNeg, []⟩ := hF1.2.1 eb _ (by simp [hieb.symm, hB.hne.symm]) hB.hE
  obtain ⟨s2, hstep2, _, hs2_ts, hF2, hne0, hne1, hwe0_f0, hwe1_f1⟩ :=
    lamEraNeg_step_spec (by omega) hnc1 hneb hwc1_eb hwc1_f0 hwc1_f1
      (by simp [PortRef.notIn]; omega) (by simp [PortRef.notIn]; omega) (cell_ne_id (by omega))
  have hFAll : FramePres st s2 [i, b, eb] :=
    FramePres.of_fresh_kills (FramePres.weaken hF1 (fun x hx => by simp at hx ⊢; rcases hx with rfl | rfl <;> simp)) hF2
      (fun x hx => by
        simp at hx
        rcases hx with rfl | rfl
        · exact Or.inr (by omega)
        · exact Or.inl (by simp))
  have hpNot2 : ∀ q : PortRef, q.ltBound st.nid → q.notIn [i, b, eb] → q.notIn [st.nid + 1, eb] := by
    intro q hlt hno
    cases q with
    | root => trivial
    | cell id _ =>
      intro hm; simp at hm
      rcases hm with rfl | rfl
      · simp [PortRef.ltBound] at hlt; omega
      · exact hno (by simp)
  refine ⟨s2, st.nid, st.nid + 2, s1.nid, st.nid + 3, s1.nid + 1,
    NetSteps.step hstep1 (NetSteps.single hstep2), by rw [hs2_ts, hs1_ts], hFAll,
    by omega, by omega, by rw [hs1_nid]; omega, by omega, by rw [hs1_nid]; omega,
    by omega, by rw [hs1_nid]; omega, by omega, by rw [hs1_nid]; omega,
    by rw [hs1_nid]; omega, by omega, by rw [hs1_nid]; omega, by rw [hs1_nid]; omega, by rw [hs1_nid]; omega, by rw [hs1_nid]; omega,
    hF2.2.1 st.nid _ (by simp; omega) hnc0,
    by simpa [catWord_nil_right] using
      hF2.2.2 _ _ _ (by simp [PortRef.notIn]; omega) (hpNot2 pB1 hB.h1.2.2.1 hoB1) hwc0_pB1,
    ⟨by rw [hs1_nid]; omega, hF2.2.1 (st.nid + 2) _ (by simp; omega) hnf0, hne0, hwe0_f0.symm,
      hF2.2.2 _ _ _ (by simp [PortRef.notIn]; omega) (by simp [PortRef.notIn]; omega) hwf0_c0,
      hF2.2.2 _ _ _ (by simp [PortRef.notIn]; omega) (hpNot2 pL1 hL1.2.2.1 hoL1) hwf0_pL1⟩,
    ⟨by rw [hs1_nid]; omega, hF2.2.1 (st.nid + 3) _ (by simp; omega) hnf1, hne1, hwe1_f1.symm,
      hF2.2.2 _ _ _ (by simp [PortRef.notIn]; omega) (by simp [PortRef.notIn]; omega) hwf1_c0,
      hF2.2.2 _ _ _ (by simp [PortRef.notIn]; omega) (hpNot2 pL2 hL2.2.2.1 hoL2) hwf1_pL2⟩⟩

/-- Macro-Lemma 3 (`soliton_dup_app`): 2 `NetStep`s (`dupApp` + `eraPosApp`), `nextTs` UNCHANGED, 0 COMM words. -/
theorem soliton_dup_app {st : NetState} {b eb j : Nat} {wa w wA1 wA2 : Word}
    {pB1 pA1 pA2 : PortRef}
    (hbj : b ≠ j) (hebj : eb ≠ j)
    (hB : BeadP st b eb wa pB1 (.cell j 0) w)
    (hj : HasNode st j ⟨.app, []⟩)
    (hA1 : HasWire st (.cell j 1) pA1 wA1)
    (hA2 : HasWire st (.cell j 2) pA2 wA2)
    (hoB1 : pB1.notIn [b, eb, j]) (hoA1 : pA1.notIn [b, eb, j]) (hoA2 : pA2.notIn [b, eb, j]) :
    let vW := catWord wa w
    ∃ st' c0 f0 e0 f1 e1,
      NetSteps st 2 [] st' ∧ st'.nextTs = st.nextTs ∧
      FramePres st st' [b, eb, j] ∧
      st.nid ≤ c0 ∧ st.nid ≤ f0 ∧ st.nid ≤ e0 ∧ st.nid ≤ f1 ∧ st.nid ≤ e1 ∧
      c0 ≠ f0 ∧ c0 ≠ e0 ∧ c0 ≠ f1 ∧ c0 ≠ e1 ∧ f0 ≠ e0 ∧ f0 ≠ f1 ∧ f0 ≠ e1 ∧ e0 ≠ f1 ∧ e0 ≠ e1 ∧ f1 ≠ e1 ∧
      HasNode st' c0 ⟨.app, []⟩ ∧
      HasWire st' pB1 (.cell c0 0) w ∧
      BeadN st' f0 e0 vW (.cell c0 1) pA1 wA1 ∧
      BeadP st' f1 e1 vW (.cell c0 2) pA2 wA2 := by
  have hoB1_bj : pB1.notIn [b, j] := portNotIn_sub hoB1 (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl <;> simp)
  have hoA1_bj : pA1.notIn [b, j] := portNotIn_sub hoA1 (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl <;> simp)
  have hoA2_bj : pA2.notIn [b, j] := portNotIn_sub hoA2 (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl <;> simp)
  have hoEB_bj : (PortRef.cell eb 0).notIn [b, j] := by simp [PortRef.notIn, hB.hne.symm, hebj]
  have hdPA11 : pB1 ≠ pA1 := HasWire.ne_of_mate_ne hB.h1.symm hA1.symm (by intro h; cases h; exact hbj rfl)
  have hdPA12 : pB1 ≠ pA2 := HasWire.ne_of_mate_ne hB.h1.symm hA2.symm (by intro h; cases h)
  have hdPA21 : .cell eb 0 ≠ pA1 := (portRef_ne_of_notIn hoA1 (by simp) 0).symm
  have hdPA22 : .cell eb 0 ≠ pA2 := (portRef_ne_of_notIn hoA2 (by simp) 0).symm
  have hdPP : pB1 ≠ .cell eb 0 := portRef_ne_of_notIn hoB1 (by simp) 0
  have hdAA : pA1 ≠ pA2 := HasWire.ne_of_mate_ne hA1.symm hA2.symm (by intro h; cases h)
  obtain ⟨s1, hstep1, hs1_nid, hs1_ts, hF1, hnc0, hnc1, hnf0, hnf1,
          hwpB1_c0, hweb_c1, hwf0_pA1, hwf1_pA2, hwf0_c0, hwf1_c0, hwc1_f0, hwc1_f1⟩ :=
    dupApp_step_spec hbj hB.hP hj hB.h0 hB.h1 hB.h2 hA1 hA2 hoB1_bj hoEB_bj hoA1_bj hoA2_bj
      hdPA11 hdPA12 hdPA21 hdPA22 hdPP hdAA
  have heb_lt : eb < st.nid := hB.hE.1
  have hneb : HasNode s1 eb ⟨.eraPos, []⟩ := hF1.2.1 eb _ (by simp [hB.hne.symm, hebj]) hB.hE
  obtain ⟨s2, hstep2, _, hs2_ts, hF2, hne0, hne1, hwe0_f0, hwe1_f1⟩ :=
    eraPosApp_step_spec (by omega) hneb hnc1 hweb_c1 hwc1_f0 hwc1_f1
      (by simp [PortRef.notIn]; omega) (by simp [PortRef.notIn]; omega) (cell_ne_id (by omega))
  have hFAll : FramePres st s2 [b, eb, j] :=
    FramePres.of_fresh_kills (FramePres.weaken hF1 (fun x hx => by simp at hx ⊢; rcases hx with rfl | rfl <;> simp)) hF2
      (fun x hx => by
        simp at hx
        rcases hx with rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inr (by omega))
  have hpNot2 : ∀ q : PortRef, q.ltBound st.nid → q.notIn [b, eb, j] → q.notIn [eb, st.nid + 1] := by
    intro q hlt hno
    cases q with
    | root => trivial
    | cell id _ =>
      intro hm; simp at hm
      rcases hm with rfl | rfl
      · exact hno (by simp)
      · simp [PortRef.ltBound] at hlt; omega
  refine ⟨s2, st.nid, st.nid + 2, s1.nid, st.nid + 3, s1.nid + 1,
    NetSteps.step hstep1 (NetSteps.single hstep2), by rw [hs2_ts, hs1_ts], hFAll,
    by omega, by omega, by rw [hs1_nid]; omega, by omega, by rw [hs1_nid]; omega,
    by omega, by rw [hs1_nid]; omega, by omega, by rw [hs1_nid]; omega,
    by rw [hs1_nid]; omega, by omega, by rw [hs1_nid]; omega, by rw [hs1_nid]; omega, by rw [hs1_nid]; omega, by rw [hs1_nid]; omega,
    hF2.2.1 st.nid _ (by simp; omega) hnc0,
    hF2.2.2 _ _ _ (hpNot2 pB1 hB.h1.2.2.1 hoB1) (by simp [PortRef.notIn]; omega) hwpB1_c0,
    ⟨by rw [hs1_nid]; omega, hF2.2.1 (st.nid + 2) _ (by simp; omega) hnf0, hne0, hwe0_f0.symm,
      hF2.2.2 _ _ _ (by simp [PortRef.notIn]; omega) (by simp [PortRef.notIn]; omega) hwf0_c0,
      hF2.2.2 _ _ _ (by simp [PortRef.notIn]; omega) (hpNot2 pA1 hA1.2.2.1 hoA1) hwf0_pA1⟩,
    ⟨by rw [hs1_nid]; omega, hF2.2.1 (st.nid + 3) _ (by simp; omega) hnf1, hne1, hwe1_f1.symm,
      hF2.2.2 _ _ _ (by simp [PortRef.notIn]; omega) (by simp [PortRef.notIn]; omega) hwf1_c0,
      hF2.2.2 _ _ _ (by simp [PortRef.notIn]; omega) (hpNot2 pA2 hA2.2.2.1 hoA2) hwf1_pA2⟩⟩

/-- Macro-Lemma 4 (`soliton_dup_comm`): 4 `NetStep`s (`dupComm` + `eraPosDupNeg` + `dupPosEraNeg` + `eraPosEraNeg`)
    across empty wire `w = []`: elastically swaps `BeadP(wa)` and `BeadN(wb)` with ZERO weight mutation
    and emits the exact positive COMM word `zPos`! -/
theorem soliton_dup_comm {st : NetState} {bP eP bN eN : Nat} {wa wb : Word} {cmp : Sign3}
    {extP extN : PortRef}
    (hdPN : bP ≠ bN) (hdPeN : bP ≠ eN) (hdNeP : bN ≠ eP) (hdePeN : eP ≠ eN)
    (hP : BeadP st bP eP wa extP (.cell bN 0) [])
    (hN : BeadN st bN eN wb extN (.cell bP 0) [])
    (hoP : extP.notIn [bP, eP, bN, eN]) (hoN : extN.notIn [bP, eP, bN, eN])
    (hcmp : stackCmp3 (evalWord (catWord wa (invWord wb)) [0]) [0] = cmp)
    (hnz : cmp ≠ .zero) :
    let z := catWord wa (invWord wb)
    let zPos := if cmp = .pos then z else invWord z
    ∃ st' c0 y1 f0 x1,
      NetSteps st 4 [zPos] st' ∧ st'.nextTs = st.nextTs ∧
      FramePres st st' [bP, eP, bN, eN] ∧
      st.nid ≤ c0 ∧ st.nid ≤ y1 ∧ st.nid ≤ f0 ∧ st.nid ≤ x1 ∧
      c0 ≠ y1 ∧ c0 ≠ f0 ∧ c0 ≠ x1 ∧ y1 ≠ f0 ∧ y1 ≠ x1 ∧ f0 ≠ x1 ∧
      BeadN st' c0 y1 wb (.cell f0 1) extP [] ∧
      BeadP st' f0 x1 wa (.cell c0 1) extN [] := by
  have hoP_pn : extP.notIn [bP, bN] := portNotIn_sub hoP (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl <;> simp)
  have hoN_pn : extN.notIn [bP, bN] := portNotIn_sub hoN (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl <;> simp)
  have hoEP_pn : (PortRef.cell eP 0).notIn [bP, bN] := by simp [PortRef.notIn, hP.hne.symm, hdNeP.symm]
  have hoEN_pn : (PortRef.cell eN 0).notIn [bP, bN] := by simp [PortRef.notIn, hdPeN.symm, hN.hne.symm]
  have hdPN11 : extP ≠ extN := HasWire.ne_of_mate_ne hP.h1.symm hN.h1.symm (by intro h; cases h; exact hdPN rfl)
  have hdPN12 : extP ≠ .cell eN 0 := portRef_ne_of_notIn hoP (by simp) 0
  have hdPN21 : .cell eP 0 ≠ extN := (portRef_ne_of_notIn hoN (by simp) 0).symm
  have hdPN22 : PortRef.cell eP 0 ≠ .cell eN 0 := cell_ne_id hdePeN
  have hdPP : extP ≠ .cell eP 0 := portRef_ne_of_notIn hoP (by simp) 0
  have hdNN : extN ≠ .cell eN 0 := portRef_ne_of_notIn hoN (by simp) 0
  obtain ⟨s1, hstep1, hs1_nid, hs1_ts, hF1, hnc0, hnc1, hnf0, hnf1,
          hwc0_extP, hweP_c1, hwf0_extN, hwf1_eN, hwc0_f0, hwc0_f1, hwc1_f0, hwc1_f1⟩ :=
    dupComm_step_spec hdPN hP.hP hN.hN hP.h0 hP.h1 hP.h2 hN.h1 hN.h2
      hoP_pn hoEP_pn hoN_pn hoEN_pn hdPN11 hdPN12 hdPN21 hdPN22 hdPP hdNN hcmp hnz
  have heP_lt : eP < st.nid := hP.hE.1
  have heN_lt : eN < st.nid := hN.hE.1
  have hneP : HasNode s1 eP ⟨.eraPos, []⟩ := hF1.2.1 eP _ (by simp [hP.hne.symm, hdNeP.symm]) hP.hE
  have hneN : HasNode s1 eN ⟨.eraNeg, []⟩ := hF1.2.1 eN _ (by simp [hdPeN.symm, hN.hne.symm]) hN.hE
  obtain ⟨s2, hstep2, hs2_nid, hs2_ts, hF2, hnx1, hnx2, hwx1_f0, hwx2_f1⟩ :=
    eraPosDupNeg_step_spec (by omega) hneP hnc1 hweP_c1 hwc1_f0 hwc1_f1
      (by simp [PortRef.notIn]; omega) (by simp [PortRef.notIn]; omega) (cell_ne_id (by omega))
  have hnf1_2 : HasNode s2 (st.nid + 3) ⟨.dupPos, wa⟩ := hF2.2.1 (st.nid + 3) _ (by simp; omega) hnf1
  have hneN_2 : HasNode s2 eN ⟨.eraNeg, []⟩ := hF2.2.1 eN _ (by simp [hdePeN.symm]; omega) hneN
  have hwf1_eN_2 : HasWire s2 (.cell (st.nid + 3) 0) (.cell eN 0) [] :=
    hF2.2.2 _ _ _ (by simp [PortRef.notIn]; omega) (by simp [PortRef.notIn, hdePeN.symm]; omega) hwf1_eN
  have hwf1_c0_2 : HasWire s2 (.cell (st.nid + 3) 1) (.cell st.nid 2) [] :=
    (hF2.2.2 _ _ _ (by simp [PortRef.notIn]; omega) (by simp [PortRef.notIn]; omega) hwc0_f1).symm
  obtain ⟨s3, hstep3, _, hs3_ts, hF3, hny1, hny2, hwy1_c0, hwy2_x2⟩ :=
    dupPosEraNeg_step_spec (by omega) hnf1_2 hneN_2 hwf1_eN_2 hwf1_c0_2 hwx2_f1.symm
      (by simp [PortRef.notIn]; omega) (by simp [PortRef.notIn]; rw [hs1_nid]; omega) (cell_ne_id (by rw [hs1_nid]; omega))
  have hnx2_3 : HasNode s3 (s1.nid + 1) ⟨.eraPos, []⟩ := hF3.2.1 (s1.nid + 1) _ (by simp; rw [hs1_nid]; omega) hnx2
  obtain ⟨s4, hstep4, _, hs4_ts, hF4⟩ :=
    eraPosEraNeg_step_spec (by rw [hs2_nid, hs1_nid]; omega) hnx2_3 hny2 hwy2_x2.symm
  have hF12 : FramePres st s2 [bP, eP, bN, eN] :=
    FramePres.of_fresh_kills (FramePres.weaken hF1 (fun x hx => by simp at hx ⊢; rcases hx with rfl | rfl <;> simp)) hF2
      (fun x hx => by
        simp at hx
        rcases hx with rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inr (by omega))
  have hF123 : FramePres st s3 [bP, eP, bN, eN] :=
    FramePres.of_fresh_kills hF12 hF3
      (fun x hx => by
        simp at hx
        rcases hx with rfl | rfl
        · exact Or.inr (by omega)
        · exact Or.inl (by simp))
  have hFAll : FramePres st s4 [bP, eP, bN, eN] :=
    FramePres.of_fresh_kills hF123 hF4
      (fun x hx => by
        simp at hx
        rcases hx with rfl | rfl
        · exact Or.inr (by rw [hs1_nid]; omega)
        · exact Or.inr (by rw [hs2_nid, hs1_nid]; omega))
  have hpNot2 : ∀ q : PortRef, q.ltBound st.nid → q.notIn [bP, eP, bN, eN] → q.notIn [eP, st.nid + 1] := by
    intro q hlt hno
    cases q with
    | root => trivial
    | cell id _ =>
      intro hm; simp at hm
      rcases hm with rfl | rfl
      · exact hno (by simp)
      · simp [PortRef.ltBound] at hlt; omega
  have hpNot3 : ∀ q : PortRef, q.ltBound st.nid → q.notIn [bP, eP, bN, eN] → q.notIn [st.nid + 3, eN] := by
    intro q hlt hno
    cases q with
    | root => trivial
    | cell id _ =>
      intro hm; simp at hm
      rcases hm with rfl | rfl
      · simp [PortRef.ltBound] at hlt; omega
      · exact hno (by simp)
  have hpNot4 : ∀ q : PortRef, q.ltBound st.nid → q.notIn [s1.nid + 1, s2.nid + 1] := by
    intro q hlt
    cases q with
    | root => trivial
    | cell id _ =>
      intro hm; simp at hm; simp [PortRef.ltBound] at hlt; rw [hs2_nid, hs1_nid] at hm; omega
  refine ⟨s4, st.nid, s2.nid, st.nid + 2, s1.nid,
    NetSteps.step hstep1 (NetSteps.step hstep2 (NetSteps.step hstep3 (NetSteps.single hstep4))),
    by rw [hs4_ts, hs3_ts, hs2_ts, hs1_ts], hFAll,
    by omega, by rw [hs2_nid, hs1_nid]; omega, by omega, by rw [hs1_nid]; omega,
    by rw [hs2_nid, hs1_nid]; omega, by omega, by rw [hs1_nid]; omega,
    by rw [hs2_nid, hs1_nid]; omega, by rw [hs2_nid, hs1_nid]; omega, by rw [hs1_nid]; omega,
    ⟨by rw [hs2_nid, hs1_nid]; omega,
      hF4.2.1 _ _ (by simp; rw [hs2_nid, hs1_nid]; omega) (hF3.2.1 _ _ (by simp; omega) (hF2.2.1 _ _ (by simp; omega) hnc0)),
      hF4.2.1 _ _ (by simp; rw [hs2_nid, hs1_nid]; omega) hny1,
      hF4.2.2 _ _ _ (by simp [PortRef.notIn]; rw [hs2_nid, hs1_nid]; omega) (by simp [PortRef.notIn]; rw [hs2_nid, hs1_nid]; omega) hwy1_c0.symm,
      hF4.2.2 _ _ _ (by simp [PortRef.notIn]; rw [hs2_nid, hs1_nid]; omega) (by simp [PortRef.notIn]; rw [hs2_nid, hs1_nid]; omega)
        (hF3.2.2 _ _ _ (by simp [PortRef.notIn]; omega) (by simp [PortRef.notIn]; omega)
          (hF2.2.2 _ _ _ (by simp [PortRef.notIn]; omega) (by simp [PortRef.notIn]; omega) hwc0_f0)),
      hF4.2.2 _ _ _ (by simp [PortRef.notIn]; rw [hs2_nid, hs1_nid]; omega) (hpNot4 extP hP.h1.2.2.1)
        (hF3.2.2 _ _ _ (by simp [PortRef.notIn]; omega) (hpNot3 extP hP.h1.2.2.1 hoP)
          (hF2.2.2 _ _ _ (by simp [PortRef.notIn]; omega) (hpNot2 extP hP.h1.2.2.1 hoP) hwc0_extP))⟩,
    ⟨by rw [hs1_nid]; omega,
      hF4.2.1 _ _ (by simp; rw [hs2_nid, hs1_nid]; omega) (hF3.2.1 _ _ (by simp; omega) (hF2.2.1 _ _ (by simp; omega) hnf0)),
      hF4.2.1 _ _ (by simp; rw [hs2_nid, hs1_nid]; omega) (hF3.2.1 _ _ (by simp; rw [hs1_nid]; omega) hnx1),
      hF4.2.2 _ _ _ (by simp [PortRef.notIn]; rw [hs2_nid, hs1_nid]; omega) (by simp [PortRef.notIn]; rw [hs2_nid, hs1_nid]; omega)
        (hF3.2.2 _ _ _ (by simp [PortRef.notIn]; omega) (by simp [PortRef.notIn]; rw [hs1_nid]; omega) hwx1_f0.symm),
      (hF4.2.2 _ _ _ (by simp [PortRef.notIn]; rw [hs2_nid, hs1_nid]; omega) (by simp [PortRef.notIn]; rw [hs2_nid, hs1_nid]; omega)
        (hF3.2.2 _ _ _ (by simp [PortRef.notIn]; omega) (by simp [PortRef.notIn]; omega)
          (hF2.2.2 _ _ _ (by simp [PortRef.notIn]; omega) (by simp [PortRef.notIn]; omega) hwc0_f0))).symm,
      hF4.2.2 _ _ _ (by simp [PortRef.notIn]; rw [hs2_nid, hs1_nid]; omega) (hpNot4 extN hN.h1.2.2.1)
        (hF3.2.2 _ _ _ (by simp [PortRef.notIn]; omega) (hpNot3 extN hN.h1.2.2.1 hoN)
          (hF2.2.2 _ _ _ (by simp [PortRef.notIn]; omega) (hpNot2 extN hN.h1.2.2.1 hoN) hwf0_extN))⟩⟩

-- ============================================================================
-- SECTION 4: UNIVERSAL ALL-m CLOSED-UTLC K_m INDUCTION ON DYNAMIC S8S10 REDUCER
-- ============================================================================

/-- Weighted variant of `soliton_dup_lam` for internal `B2_sol` reduction (`L7 -- N3`),
    allowing non-empty aux wire weights `wN1, wN2` on `N3`. -/
theorem soliton_dup_lam_weighted {st : NetState} {i b eb : Nat} {wb w wL1 wL2 wN1 wN2 : Word}
    {pL1 pL2 pB1 : PortRef}
    (hib : i ≠ b) (hieb : i ≠ eb) (hbeb : b ≠ eb)
    (hi : HasNode st i ⟨.lam, []⟩)
    (hN : HasNode st b ⟨.dupNeg, wb⟩)
    (hE : HasNode st eb ⟨.eraNeg, []⟩)
    (h0 : HasWire st (.cell i 0) (.cell b 0) w)
    (hL1 : HasWire st (.cell i 1) pL1 wL1)
    (hL2 : HasWire st (.cell i 2) pL2 wL2)
    (hN1 : HasWire st (.cell b 1) pB1 wN1)
    (hN2 : HasWire st (.cell b 2) (.cell eb 0) wN2)
    (hoL1 : pL1.notIn [i, b, eb]) (hoL2 : pL2.notIn [i, b, eb]) (hoB1 : pB1.notIn [i, b, eb]) :
    let vW := catWord (catWord wb (invWord w)) [.neg st.nextTs]
    ∃ st' c0 f0 e0 f1 e1,
      NetSteps st 2 [] st' ∧ st'.nextTs = st.nextTs + 1 ∧
      FramePres st st' [i, b, eb] ∧
      st.nid ≤ c0 ∧ st.nid ≤ f0 ∧ st.nid ≤ e0 ∧ st.nid ≤ f1 ∧ st.nid ≤ e1 ∧
      c0 ≠ f0 ∧ c0 ≠ e0 ∧ c0 ≠ f1 ∧ c0 ≠ e1 ∧ f0 ≠ e0 ∧ f0 ≠ f1 ∧ f0 ≠ e1 ∧ e0 ≠ f1 ∧ e0 ≠ e1 ∧ f1 ≠ e1 ∧
      HasNode st' c0 ⟨.lam, []⟩ ∧
      HasWire st' (.cell c0 0) pB1 (catWord w wN1) ∧
      BeadP st' f0 e0 vW (.cell c0 1) pL1 wL1 ∧
      BeadN st' f1 e1 vW (.cell c0 2) pL2 wL2 := by
  have hoL1_ib : pL1.notIn [i, b] := portNotIn_sub hoL1 (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl <;> simp)
  have hoL2_ib : pL2.notIn [i, b] := portNotIn_sub hoL2 (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl <;> simp)
  have hoB1_ib : pB1.notIn [i, b] := portNotIn_sub hoB1 (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl <;> simp)
  have hoEB_ib : (PortRef.cell eb 0).notIn [i, b] := by simp [PortRef.notIn, hieb.symm, hbeb.symm]
  have hdLN11 : pL1 ≠ pB1 := HasWire.ne_of_mate_ne hL1.symm hN1.symm (by intro h; cases h; exact hib rfl)
  have hdLN12 : pL1 ≠ .cell eb 0 := portRef_ne_of_notIn hoL1 (by simp) 0
  have hdLN21 : pL2 ≠ pB1 := HasWire.ne_of_mate_ne hL2.symm hN1.symm (by intro h; cases h)
  have hdLN22 : pL2 ≠ .cell eb 0 := portRef_ne_of_notIn hoL2 (by simp) 0
  have hdLL : pL1 ≠ pL2 := HasWire.ne_of_mate_ne hL1.symm hL2.symm (by intro h; cases h)
  have hdNN : pB1 ≠ .cell eb 0 := portRef_ne_of_notIn hoB1 (by simp) 0
  obtain ⟨s1, hstep1, hs1_nid, hs1_ts, hF1, hnc0, hnc1, hnf0, hnf1,
          hwc0_pB1, hwc1_eb, hwf0_pL1, hwf1_pL2, hwf0_c0, hwc1_f0, hwf1_c0, hwc1_f1⟩ :=
    dupLam_step_spec hib hi hN h0 hL1 hL2 hN1 hN2 hoL1_ib hoL2_ib hoB1_ib hoEB_ib
      hdLN11 hdLN12 hdLN21 hdLN22 hdLL hdNN
  have heb_lt : eb < st.nid := hE.1
  have hneb : HasNode s1 eb ⟨.eraNeg, []⟩ := hF1.2.1 eb _ (by simp [hieb.symm, hbeb.symm]) hE
  obtain ⟨s2, hstep2, _, hs2_ts, hF2, hne0, hne1, hwe0_f0, hwe1_f1⟩ :=
    lamEraNeg_step_spec (by omega) hnc1 hneb hwc1_eb hwc1_f0 hwc1_f1
      (by simp [PortRef.notIn]; omega) (by simp [PortRef.notIn]; omega) (cell_ne_id (by omega))
  have hFAll : FramePres st s2 [i, b, eb] :=
    FramePres.of_fresh_kills (FramePres.weaken hF1 (fun x hx => by simp at hx ⊢; rcases hx with rfl | rfl <;> simp)) hF2
      (fun x hx => by
        simp at hx
        rcases hx with rfl | rfl
        · exact Or.inr (by omega)
        · exact Or.inl (by simp))
  have hpNot2 : ∀ q : PortRef, q.ltBound st.nid → q.notIn [i, b, eb] → q.notIn [st.nid + 1, eb] := by
    intro q hlt hno
    cases q with
    | root => trivial
    | cell id _ =>
      intro hm; simp at hm
      rcases hm with rfl | rfl
      · simp [PortRef.ltBound] at hlt; omega
      · exact hno (by simp)
  refine ⟨s2, st.nid, st.nid + 2, s1.nid, st.nid + 3, s1.nid + 1,
    NetSteps.step hstep1 (NetSteps.single hstep2), by rw [hs2_ts, hs1_ts], hFAll,
    by omega, by omega, by rw [hs1_nid]; omega, by omega, by rw [hs1_nid]; omega,
    by omega, by rw [hs1_nid]; omega, by omega, by rw [hs1_nid]; omega,
    by rw [hs1_nid]; omega, by omega, by rw [hs1_nid]; omega, by rw [hs1_nid]; omega, by rw [hs1_nid]; omega, by rw [hs1_nid]; omega,
    hF2.2.1 st.nid _ (by simp; omega) hnc0,
    hF2.2.2 _ _ _ (by simp [PortRef.notIn]; omega) (hpNot2 pB1 hN1.2.2.1 hoB1) hwc0_pB1,
    ⟨by rw [hs1_nid]; omega, hF2.2.1 (st.nid + 2) _ (by simp; omega) hnf0, hne0, hwe0_f0.symm,
      hF2.2.2 _ _ _ (by simp [PortRef.notIn]; omega) (by simp [PortRef.notIn]; omega) hwf0_c0,
      hF2.2.2 _ _ _ (by simp [PortRef.notIn]; omega) (hpNot2 pL1 hL1.2.2.1 hoL1) hwf0_pL1⟩,
    ⟨by rw [hs1_nid]; omega, hF2.2.1 (st.nid + 3) _ (by simp; omega) hnf1, hne1, hwe1_f1.symm,
      hF2.2.2 _ _ _ (by simp [PortRef.notIn]; omega) (by simp [PortRef.notIn]; omega) hwf1_c0,
      hF2.2.2 _ _ _ (by simp [PortRef.notIn]; omega) (hpNot2 pL2 hL2.2.2.1 hoL2) hwf1_pL2⟩⟩

-- ----------------------------------------------------------------------------
-- 4A. EXACT SYMBOLIC STACK TRANSITIONS FOR SPINE BLOCKS (`aBlk`, `lBlk`)
--     AND SINGLE-CANCELLATION / ZERO-CANCELLATION WORD LEMMAS
-- ----------------------------------------------------------------------------

theorem isReduced_append_left {u v : Word} (h : IsReduced (u ++ v)) : IsReduced u := by
  induction u with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b bs => exact ⟨h.1, ih h.2⟩

theorem freeReduceAux_append_of_reduced : ∀ (u v acc : Word),
    IsReduced u → BoundaryOk acc u →
    freeReduceAux (u ++ v) acc = freeReduceAux v (u.reverse ++ acc)
  | [], v, acc, _, _ => by simp
  | a :: rest, v, [], hu, _ => by
      have hmid : BoundaryOk [a] rest := by
        cases rest with
        | nil => trivial
        | cons c cs => exact hu.1
      change freeReduceAux (rest ++ v) [a] = freeReduceAux v ((a :: rest).reverse ++ [])
      rw [freeReduceAux_append_of_reduced rest v [a] (isReduced_tail hu) hmid]
      simp [List.reverse_cons]
  | a :: rest, v, b :: bs, hu, hbd => by
      have hne : a ≠ b.inv := hbd
      have hmid : BoundaryOk (a :: b :: bs) rest := by
        cases rest with
        | nil => trivial
        | cons d ds => exact hu.1
      have hstep : freeReduceAux (a :: (rest ++ v)) (b :: bs) = freeReduceAux (rest ++ v) (a :: b :: bs) := by
        simp [freeReduceAux, hne]
      change freeReduceAux (a :: (rest ++ v)) (b :: bs) = _
      rw [hstep, freeReduceAux_append_of_reduced rest v (a :: b :: bs) (isReduced_tail hu) hmid]
      simp [List.reverse_cons]

/-- Exact 1-letter boundary cancellation lemma: cancelling `[.neg 1]` against `.pos 1`
    when the adjacent letters in `u'` and `v'` do not cancel! -/
theorem catWord_cancel_one {u' v' : Word} {a b : SignedLetter}
    (hu : IsReduced (u' ++ [a]))
    (hv : IsReduced (b :: v'))
    (hcancel : b = a.inv)
    (hbd : ∀ x y u'' v'', u' = u'' ++ [x] → v' = y :: v'' → y ≠ x.inv) :
    catWord (u' ++ [a]) (b :: v') = u' ++ v' ∧ IsReduced (u' ++ v') := by
  have hu' : IsReduced u' := isReduced_append_left hu
  have hv' : IsReduced v' := isReduced_tail hv
  have hred : IsReduced (u' ++ v') := (catWord_append_of_reduced hu' hv' hbd).2
  refine ⟨?_, hred⟩
  have hstep : freeReduceAux ((u' ++ [a]) ++ (b :: v')) [] = freeReduceAux v' u'.reverse := by
    rw [List.append_assoc, freeReduceAux_append_of_reduced u' ([a] ++ b :: v') [] hu' trivial]
    simp only [List.append_nil, List.cons_append, List.nil_append]
    have h1 : freeReduceAux (a :: b :: v') u'.reverse = freeReduceAux (b :: v') (a :: u'.reverse) := by
      cases hrev : u'.reverse with
      | nil => rfl
      | cons r rs =>
        have hne : a ≠ r.inv := by
          have hu'eq : u' = rs.reverse ++ [r] := by
            have := congrArg List.reverse hrev
            simpa [List.reverse_reverse, List.reverse_cons] using this
          rw [hu'eq, List.append_assoc] at hu
          exact (isReduced_append_right hu).1
        simp only [freeReduceAux, hne, ite_false]
    rw [h1]
    simp only [freeReduceAux, hcancel, ite_true]
  have hbdRev : BoundaryOk u'.reverse v' := by
    cases hrev : u'.reverse with
    | nil => trivial
    | cons r rs =>
      cases hv'eq : v' with
      | nil => trivial
      | cons y ys =>
        have hu'eq : u' = rs.reverse ++ [r] := by
          have := congrArg List.reverse hrev
          simpa [List.reverse_reverse, List.reverse_cons] using this
        exact hbd r y rs.reverse ys hu'eq hv'eq
  have hredEq : freeReduceAux ((u' ++ [a]) ++ (b :: v')) [] = u' ++ v' := by
    rw [hstep, freeReduceAux_of_reduced v' u'.reverse hv' hbdRev, List.reverse_reverse]
  cases hU : u' ++ [a] with
  | nil =>
    have : (u' ++ [a]).length = 0 := by rw [hU]; rfl
    simp at this
  | cons x xs =>
    change freeReduceAux ((x :: xs) ++ (b :: v')) [] = u' ++ v'
    rw [← hU]
    exact hredEq

def lBlk (uPrev uCur vCur : Nat) : Word :=
  [.pos 1, .pos 1, .pos uCur, .neg uPrev, .neg vCur, .neg 1]

def aBlk (uPrev pPrev qPrev uCur vCur : Nat) : Word :=
  [.pos 1, .pos 1, .pos uCur, .neg uPrev, .neg vCur, .neg qPrev, .neg pPrev, .pos 1, .pos qPrev]

def spinePrefix : List Nat → Stack
  | [] => []
  | u :: us => u :: 1 :: 0 :: spinePrefix us

theorem spinePrefix_append (us vs : List Nat) :
    spinePrefix (us ++ vs) = spinePrefix us ++ spinePrefix vs := by
  induction us with
  | nil => rfl
  | cons u rest ih => simp [spinePrefix, ih]

theorem validWord_lBlk {uPrev uCur vCur : Nat} (h1 : 1 ≤ uPrev) (h2 : 1 ≤ uCur) (h3 : 1 ≤ vCur) :
    ValidWord (lBlk uPrev uCur vCur) := by
  intro a ha
  simp only [lBlk, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SignedLetter.valid] <;> omega

theorem validWord_aBlk {uPrev pPrev qPrev uCur vCur : Nat}
    (h1 : 1 ≤ uPrev) (h2 : 1 ≤ pPrev) (h3 : 1 ≤ qPrev) (h4 : 1 ≤ uCur) (h5 : 1 ≤ vCur) :
    ValidWord (aBlk uPrev pPrev qPrev uCur vCur) := by
  intro a ha
  simp only [aBlk, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SignedLetter.valid] <;> omega

theorem isReduced_lBlk {uPrev uCur vCur : Nat} (h1 : uPrev < uCur) :
    IsReduced (lBlk uPrev uCur vCur) := by
  refine ⟨by decide, by simp [SignedLetter.inv], ?_, by simp [SignedLetter.inv], by simp [SignedLetter.inv], trivial⟩
  intro h; simp [SignedLetter.inv] at h; omega

theorem isReduced_aBlk {uPrev pPrev qPrev uCur vCur : Nat} (h1 : uPrev < uCur) (h2 : 1 < pPrev) :
    IsReduced (aBlk uPrev pPrev qPrev uCur vCur) := by
  refine ⟨by decide, by simp [SignedLetter.inv], ?_, by simp [SignedLetter.inv], by simp [SignedLetter.inv],
          by simp [SignedLetter.inv], ?_, by simp [SignedLetter.inv], trivial⟩
  · intro h; simp [SignedLetter.inv] at h; omega
  · intro h; simp [SignedLetter.inv] at h; omega

theorem eval_init_pair {q r : Nat} (hqr : q < r) :
    evalWord [.pos q, .neg r] [0] = [0, q, 0] := by
  have hnot : ¬ (r < q) := by omega
  simp [evalWord, stepLetter, atomPos, atomNeg, hnot, hqr]

theorem eval_lBlk_init {uPrev uCur vCur q : Nat}
    (hq : 1 < q) (h1 : 1 < uPrev) (h2 : uPrev < uCur) (h3 : uCur < vCur) :
    evalWord (lBlk uPrev uCur vCur) [0, q, 0] = [0, 0, uCur, 1, 1, 0, q, 0] := by
  have hq1 : ¬ (q < 1) := by omega
  have hq2 : q ≠ 1 := by omega
  have hu0 : uCur ≠ 0 := by omega
  have hnu : ¬ (vCur < uCur) := by omega
  simp [lBlk, evalWord, stepLetter, atomPos, atomNeg, hq1, hq2, hu0, h2, hnu, h3]

theorem eval_lBlk_step {uPrev uCur vCur x : Nat} {rest : Stack}
    (hx : 1 < x) (h1 : 1 < uPrev) (h2 : uPrev < uCur) (h3 : uCur < vCur) :
    evalWord (lBlk uPrev uCur vCur) (0 :: 0 :: x :: rest) = 0 :: 0 :: uCur :: 1 :: 0 :: x :: rest := by
  have hx1 : ¬ (x < 1) := by omega
  have hx2 : x ≠ 1 := by omega
  have hu0 : uCur ≠ 0 := by omega
  have hnu : ¬ (vCur < uCur) := by omega
  simp [lBlk, evalWord, stepLetter, atomPos, atomNeg, hx1, hx2, hu0, h2, hnu, h3]

theorem eval_aBlk_tau_step {uPrev pPrev qPrev uCur vCur tau x : Nat} {rest : Stack}
    (hx : 1 < x) (h1 : 1 < uPrev) (h2 : uPrev < uCur) (h3 : uCur < vCur)
    (hp : 1 ≤ pPrev) (hq : 1 ≤ qPrev) (ht : 1 ≤ tau) :
    evalWord (aBlk uPrev pPrev qPrev uCur vCur ++ [.neg tau]) (0 :: 0 :: x :: rest) =
      0 :: 0 :: uCur :: 1 :: 0 :: x :: rest := by
  have hx1 : ¬ (x < 1) := by omega
  have hx2 : x ≠ 1 := by omega
  have hu0 : uCur ≠ 0 := by omega
  have hnu : ¬ (vCur < uCur) := by omega
  have hp0 : 0 < pPrev := by omega
  have hq0 : 0 < qPrev := by omega
  have ht0 : 0 < tau := by omega
  simp [aBlk, evalWord, stepLetter, atomPos, atomNeg, hx1, hx2, hu0, h2, hnu, h3, hp0, hq0, ht0]

/-- In `P_d` stack order (`b < a`), `[0, q0, 0] < 0 :: 0 :: tail` whenever `0 < q0`! -/
theorem ptLt_spine_base {q0 : Nat} (hq0 : 0 < q0) (tail : Stack) :
    ptLt [0, q0, 0] (0 :: 0 :: tail) :=
  Or.inr ⟨rfl, Or.inl hq0⟩

/-- In `P_d` stack order (`b < a`), `... :: 1 :: t1 < ... :: 0 :: t2` (earlier stage `<` later stage)! -/
theorem ptLt_spine_step (us : List Nat) (u : Nat) (t1 t2 : Stack) :
    ptLt (0 :: 0 :: spinePrefix us ++ u :: 1 :: 1 :: t1)
         (0 :: 0 :: spinePrefix us ++ u :: 1 :: 0 :: t2) := by
  have h := ptLt_append_left (0 :: 0 :: spinePrefix us ++ [u, 1]) (s1 := 1 :: t1) (s2 := 0 :: t2) (Or.inl (by omega))
  simpa [List.append_assoc] using h

/-- Zero boundary cancellation between any reduced `P`-bead ending in `.neg 1` and any
    reduced `N`-bead ending in `.neg τ` (`τ ≥ 4 > 1`)! -/
theorem catWord_P_invN {wP wN : Word} {uP uN : Word} {tau : Nat}
    (hredP : IsReduced wP) (hredN : IsReduced wN)
    (heqP : wP = uP ++ [.neg 1]) (heqN : wN = uN ++ [.neg tau]) (htau : 4 ≤ tau) :
    catWord wP (invWord wN) = wP ++ invWord wN ∧
    invWord (catWord wP (invWord wN)) = wN ++ invWord wP := by
  have hinvRed : IsReduced (invWord wN) := isReduced_invWord hredN
  have hinvHead : invWord wN = .pos tau :: invWord uN := by
    rw [heqN, invWord_append]
    rfl
  have hcat := catWord_append_of_reduced hredP hinvRed (fun a b p' q' hp' hq' => by
    rw [heqP] at hp'
    have ha : a = .neg 1 := by
      have := List.append_inj_right' hp' rfl; cases this; rfl
    rw [hinvHead] at hq'
    have hb : b = .pos tau := by cases hq'; rfl
    subst ha; subst hb
    intro h; simp [SignedLetter.inv] at h; omega)
  refine ⟨hcat.1, ?_⟩
  rw [hcat.1, invWord_append, invWord_invWord]

/-- Word shape predicate for Target Rung `P`-beads and `N`-beads. -/
def IsTargetP (w : Word) (us : List Nat) (uCur qCur : Nat) : Prop :=
  ValidWord w ∧ IsReduced w ∧ (∃ p', w = p' ++ [.neg 1]) ∧
  evalWord w [0] = 0 :: 0 :: spinePrefix us ++ [uCur, 1, 1, 0, qCur, 0]

def IsTargetN (w : Word) (st : Option (List Nat × Nat × Nat)) (q0 : Nat) : Prop :=
  ValidWord w ∧ IsReduced w ∧ (∃ n' tau, 4 ≤ tau ∧ w = n' ++ [.neg tau]) ∧
  match st with
  | none => evalWord w [0] = [0, q0, 0]
  | some (us, uCur, qCur) => evalWord w [0] = 0 :: 0 :: spinePrefix us ++ [uCur, 1, 1, 0, qCur, 0]

-- ----------------------------------------------------------------------------
-- 4B. TARGET-RUNG ELASTIC CHAINS (`NChain`, `PChain`) & CROSSING THEOREMS
-- ----------------------------------------------------------------------------

def listDisj {α : Type} (xs ys : List α) : Prop := ∀ x, x ∈ xs → x ∉ ys

theorem listDisj_symm {α : Type} {xs ys : List α} (h : listDisj xs ys) : listDisj ys xs :=
  fun x hx hy => h x hy hx

/-- Chain of `N`-beads from `leftP` (left) to `rightP` (right), each facing LEFT (`p0` left, `p1` right). -/
inductive NChain : NetState → PortRef → PortRef → List Word → List Nat → Prop where
  | nil {st : NetState} {leftP rightP : PortRef} (hw : HasWire st leftP rightP []) :
      NChain st leftP rightP [] []
  | cons {st : NetState} {leftP midP rightP : PortRef} {b eb : Nat} {w : Word} {ws : List Word} {ids : List Nat}
      (hB : BeadN st b eb w midP leftP [])
      (hrest : NChain st (.cell b 1) rightP ws ids)
      (hLeftOut : leftP.notIn (b :: eb :: ids))
      (hRightOut : rightP.notIn [b, eb])
      (hbNot : b ∉ ids) (hebNot : eb ∉ ids) :
      NChain st leftP rightP (w :: ws) (b :: eb :: ids)

/-- Chain of `P`-beads from `leftP` (left) to `rightP` (right), each facing RIGHT (`p0` right, `p1` left),
    with words ordered RIGHT-TO-LEFT (`head` adjacent to `rightP`). -/
inductive PChain : NetState → PortRef → PortRef → List Word → List Nat → Prop where
  | nil {st : NetState} {leftP rightP : PortRef} (hw : HasWire st leftP rightP []) :
      PChain st leftP rightP [] []
  | cons {st : NetState} {leftP midP rightP : PortRef} {b eb : Nat} {w : Word} {ws : List Word} {ids : List Nat}
      (hB : BeadP st b eb w midP rightP [])
      (hrest : PChain st leftP (.cell b 1) ws ids)
      (hRightOut : rightP.notIn (b :: eb :: ids))
      (hLeftOut : leftP.notIn [b, eb])
      (hbNot : b ∉ ids) (hebNot : eb ∉ ids) :
      PChain st leftP rightP (w :: ws) (b :: eb :: ids)

theorem NChain.ids_lt {st : NetState} {l r : PortRef} {ws : List Word} {ids : List Nat}
    (h : NChain st l r ws ids) : ∀ id ∈ ids, id < st.nid := by
  induction h with
  | nil _ => intro id hm; cases hm
  | cons hB _ _ _ _ _ ih =>
    intro id hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | rfl | hrest
    · exact hB.hN.1
    · exact hB.hE.1
    · exact ih id hrest

theorem PChain.ids_lt {st : NetState} {l r : PortRef} {ws : List Word} {ids : List Nat}
    (h : PChain st l r ws ids) : ∀ id ∈ ids, id < st.nid := by
  induction h with
  | nil _ => intro id hm; cases hm
  | cons hB _ _ _ _ _ ih =>
    intro id hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | rfl | hrest
    · exact hB.hP.1
    · exact hB.hE.1
    · exact ih id hrest

theorem NChain.left_wire {st : NetState} {l r : PortRef} {ws : List Word} {ids : List Nat}
    (h : NChain st l r ws ids) : ∃ p, HasWire st l p [] := by
  cases h with
  | nil hw => exact ⟨r, hw⟩
  | cons hB _ _ _ _ _ => exact ⟨_, hB.h0.symm⟩

theorem PChain.right_wire {st : NetState} {l r : PortRef} {ws : List Word} {ids : List Nat}
    (h : PChain st l r ws ids) : ∃ p, HasWire st r p [] := by
  cases h with
  | nil hw => exact ⟨l, hw.symm⟩
  | cons hB _ _ _ _ _ => exact ⟨_, hB.h0.symm⟩

theorem NChain.right_ltBound {st : NetState} {l r : PortRef} {ws : List Word} {ids : List Nat}
    (h : NChain st l r ws ids) : r.ltBound st.nid := by
  induction h with
  | nil hw => exact hw.2.2.1
  | cons _ _ _ _ _ _ ih => exact ih

theorem PChain.left_ltBound {st : NetState} {l r : PortRef} {ws : List Word} {ids : List Nat}
    (h : PChain st l r ws ids) : l.ltBound st.nid := by
  induction h with
  | nil hw => exact hw.2.1
  | cons _ _ _ _ _ _ ih => exact ih

theorem NChain.right_out {st : NetState} {l r : PortRef} {ws : List Word} {ids : List Nat} :
    NChain st l r ws ids → r.notIn ids
  | .nil _ => by cases r <;> simp [PortRef.notIn]
  | .cons _ hrest _ hR _ _ => by
      have ih := hrest.right_out
      cases r with
      | root => trivial
      | cell id _ =>
        intro hm; simp only [List.mem_cons] at hm
        rcases hm with rfl | rfl | hr
        · exact hR (by simp)
        · exact hR (by simp)
        · exact ih hr

theorem PChain.left_out {st : NetState} {l r : PortRef} {ws : List Word} {ids : List Nat} :
    PChain st l r ws ids → l.notIn ids
  | .nil _ => by cases l <;> simp [PortRef.notIn]
  | .cons _ hrest _ hL _ _ => by
      have ih := hrest.left_out
      cases l with
      | root => trivial
      | cell id _ =>
        intro hm; simp only [List.mem_cons] at hm
        rcases hm with rfl | rfl | hl
        · exact hL (by simp)
        · exact hL (by simp)
        · exact ih hl

theorem NChain.frame {st st' : NetState} {l r : PortRef} {ws : List Word} {ids killed : List Nat} :
    NChain st l r ws ids → FramePres st st' killed →
    listDisj ids killed → l.notIn killed → r.notIn killed →
    NChain st' l r ws ids
  | .nil hw, hF, _, hl, hr => NChain.nil (hF.2.2 _ _ _ hl hr hw)
  | .cons (midP := mid) (b := b) (eb := eb) (ids := ids') hB hrest hLOut hROut hbN hebN, hF, hdisj, hl, hr => by
      have hbK : b ∉ killed := hdisj b (by simp)
      have hebK : eb ∉ killed := hdisj eb (by simp)
      have hdisj' : listDisj ids' killed := fun x hx => hdisj x (by simp [hx])
      have hrest' := hrest.frame hF hdisj' (by simp [PortRef.notIn, hbK]) hr
      have hmidK : mid.notIn killed :=
        match hrest with
        | .nil hw => by
          have hEq := (HasWire.det hB.h1 hw).1
          rwa [hEq]
        | .cons (b := b') hB' _ _ _ _ _ => by
          have hEq := (HasWire.det hB.h1 hB'.h0.symm).1
          rw [hEq]
          simp [PortRef.notIn, hdisj' b' (by simp)]
      exact NChain.cons ⟨hB.hne, hF.2.1 _ _ hbK hB.hN, hF.2.1 _ _ hebK hB.hE,
        hF.2.2 _ _ _ (by simp [PortRef.notIn, hbK]) (by simp [PortRef.notIn, hebK]) hB.h2,
        hF.2.2 _ _ _ (by simp [PortRef.notIn, hbK]) hmidK hB.h1,
        hF.2.2 _ _ _ (by simp [PortRef.notIn, hbK]) hl hB.h0⟩ hrest' hLOut hROut hbN hebN

theorem PChain.frame {st st' : NetState} {l r : PortRef} {ws : List Word} {ids killed : List Nat} :
    PChain st l r ws ids → FramePres st st' killed →
    listDisj ids killed → l.notIn killed → r.notIn killed →
    PChain st' l r ws ids
  | .nil hw, hF, _, hl, hr => PChain.nil (hF.2.2 _ _ _ hl hr hw)
  | .cons (midP := mid) (b := b) (eb := eb) (ids := ids') hB hrest hROut hLOut hbN hebN, hF, hdisj, hl, hr => by
      have hbK : b ∉ killed := hdisj b (by simp)
      have hebK : eb ∉ killed := hdisj eb (by simp)
      have hdisj' : listDisj ids' killed := fun x hx => hdisj x (by simp [hx])
      have hrest' := hrest.frame hF hdisj' hl (by simp [PortRef.notIn, hbK])
      have hmidK : mid.notIn killed :=
        match hrest with
        | .nil hw => by
          have hEq := (HasWire.det hB.h1 hw.symm).1
          rwa [hEq]
        | .cons (b := b') hB' _ _ _ _ _ => by
          have hEq := (HasWire.det hB.h1 hB'.h0.symm).1
          rw [hEq]
          simp [PortRef.notIn, hdisj' b' (by simp)]
      exact PChain.cons ⟨hB.hne, hF.2.1 _ _ hbK hB.hP, hF.2.1 _ _ hebK hB.hE,
        hF.2.2 _ _ _ (by simp [PortRef.notIn, hbK]) (by simp [PortRef.notIn, hebK]) hB.h2,
        hF.2.2 _ _ _ (by simp [PortRef.notIn, hbK]) hmidK hB.h1,
        hF.2.2 _ _ _ (by simp [PortRef.notIn, hbK]) hr hB.h0⟩ hrest' hROut hLOut hbN hebN

theorem NChain.relink_left {st st' : NetState} {oldL newL midP r : PortRef} {ws : List Word} {ids killed : List Nat}
    (h : NChain st oldL r ws ids) (hF : FramePres st st' killed)
    (hdisj : listDisj ids killed) (hr : r.notIn killed)
    (hOld : HasWire st oldL midP []) (hNew : HasWire st' newL midP [])
    (hNewOut : newL.notIn ids) :
    NChain st' newL r ws ids :=
  match h with
  | .nil hw => by
    have hEq := (HasWire.det hOld hw).1
    rw [hEq] at hNew
    exact NChain.nil hNew
  | .cons (midP := mid2) (b := b) (eb := eb) (ids := ids') hB hrest _ hROut hbN hebN => by
    have hEq := (HasWire.det hOld hB.h0.symm).1
    rw [hEq] at hNew
    have hbK : b ∉ killed := hdisj b (by simp)
    have hebK : eb ∉ killed := hdisj eb (by simp)
    have hdisj' : listDisj ids' killed := fun x hx => hdisj x (by simp [hx])
    have hrest' := hrest.frame hF hdisj' (by simp [PortRef.notIn, hbK]) hr
    have hmid2K : mid2.notIn killed :=
      match hrest with
      | .nil hw => by
        have hEq2 := (HasWire.det hB.h1 hw).1
        rwa [hEq2]
      | .cons (b := b') hB' _ _ _ _ _ => by
        have hEq2 := (HasWire.det hB.h1 hB'.h0.symm).1
        rw [hEq2]; simp [PortRef.notIn, hdisj' b' (by simp)]
    exact NChain.cons ⟨hB.hne, hF.2.1 _ _ hbK hB.hN, hF.2.1 _ _ hebK hB.hE,
      hF.2.2 _ _ _ (by simp [PortRef.notIn, hbK]) (by simp [PortRef.notIn, hebK]) hB.h2,
      hF.2.2 _ _ _ (by simp [PortRef.notIn, hbK]) hmid2K hB.h1,
      hNew.symm⟩ hrest' hNewOut hROut hbN hebN

theorem PChain.relink_right {st st' : NetState} {l oldR newR midP : PortRef} {ws : List Word} {ids killed : List Nat}
    (h : PChain st l oldR ws ids) (hF : FramePres st st' killed)
    (hdisj : listDisj ids killed) (hl : l.notIn killed)
    (hOld : HasWire st oldR midP []) (hNew : HasWire st' newR midP [])
    (hNewOut : newR.notIn ids) :
    PChain st' l newR ws ids :=
  match h with
  | .nil hw => by
    have hEq := (HasWire.det hOld hw.symm).1
    rw [hEq] at hNew
    exact PChain.nil hNew.symm
  | .cons (midP := mid2) (b := b) (eb := eb) (ids := ids') hB hrest _ hLOut hbN hebN => by
    have hEq := (HasWire.det hOld hB.h0.symm).1
    rw [hEq] at hNew
    have hbK : b ∉ killed := hdisj b (by simp)
    have hebK : eb ∉ killed := hdisj eb (by simp)
    have hdisj' : listDisj ids' killed := fun x hx => hdisj x (by simp [hx])
    have hrest' := hrest.frame hF hdisj' hl (by simp [PortRef.notIn, hbK])
    have hmid2K : mid2.notIn killed :=
      match hrest with
      | .nil hw => by
        have hEq2 := (HasWire.det hB.h1 hw.symm).1
        rwa [hEq2]
      | .cons (b := b') hB' _ _ _ _ _ => by
        have hEq2 := (HasWire.det hB.h1 hB'.h0.symm).1
        rw [hEq2]; simp [PortRef.notIn, hdisj' b' (by simp)]
    exact PChain.cons ⟨hB.hne, hF.2.1 _ _ hbK hB.hP, hF.2.1 _ _ hebK hB.hE,
      hF.2.2 _ _ _ (by simp [PortRef.notIn, hbK]) (by simp [PortRef.notIn, hebK]) hB.h2,
      hF.2.2 _ _ _ (by simp [PortRef.notIn, hbK]) hmid2K hB.h1,
      hNew.symm⟩ hrest' hNewOut hLOut hbN hebN

/-- Append a newly parked `BeadN` at the RIGHT end of an `NChain` (`ns → ns ++ [wNew]`). -/
theorem NChain.snoc {st : NetState} {l oldR newR : PortRef} {b eb : Nat} {wNew : Word}
    {ws : List Word} {ids : List Nat} :
    NChain st l (.cell b 0) ws ids →
    BeadN st b eb wNew newR oldR [] →
    (ws = [] → oldR = l) →
    l.notIn [b, eb] → newR.notIn (ids ++ [b, eb]) →
    b ∉ ids → eb ∉ ids →
    NChain st l newR (ws ++ [wNew]) (ids ++ [b, eb])
  | .nil _, hB, hOldWire, hLOut, hROut, _, _ => by
      have hlEq : oldR = l := hOldWire rfl
      subst hlEq
      exact NChain.cons hB (NChain.nil hB.h1) hLOut
        (portNotIn_sub hROut (fun z hz => by simp at hz ⊢; exact hz)) (by simp) (by simp)
  | .cons (b := b1) (eb := eb1) (ws := ws1) (ids := ids1) hB1 hrest hL1 _ hb1 heb1,
    hB, _, hLOut, hROut, hbNot, hebNot => by
      have hbNot1 : b ∉ ids1 := fun hm => hbNot (by simp [hm])
      have hebNot1 : eb ∉ ids1 := fun hm => hebNot (by simp [hm])
      have hLnew : l.notIn (b1 :: eb1 :: (ids1 ++ [b, eb])) := by
        cases l with
        | root => trivial
        | cell id _ =>
          intro hm; simp at hm
          rcases hm with rfl | rfl | hm' | rfl | rfl
          · exact hL1 (by simp)
          · exact hL1 (by simp)
          · exact hL1 (by simp [hm'])
          · exact hLOut (by simp)
          · exact hLOut (by simp)
      have hOld1 : ws1 = [] → oldR = .cell b1 1 := by
        intro hnil
        cases hrest with
        | nil hw => exact (HasWire.det hw.symm hB.h0).1.symm
        | cons _ _ _ _ _ _ => cases hnil
      have hsub := hrest.snoc hB hOld1
        (by simp [PortRef.notIn]; exact ⟨fun h => hbNot (by simp [h]), fun h => hebNot (by simp [h])⟩)
        (portNotIn_sub hROut (fun z hz => by
          simp at hz ⊢
          rcases hz with hz | rfl | rfl
          · exact Or.inr (Or.inr (Or.inl hz))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        hbNot1 hebNot1
      exact NChain.cons hB1 hsub hLnew
        (portNotIn_sub hROut (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl <;> simp))
        (by simp [hb1]; exact ⟨fun h => hbNot (by simp [h]), fun h => hebNot (by simp [h])⟩)
        (by simp [heb1]; exact ⟨fun h => hbNot (by simp [h]), fun h => hebNot (by simp [h])⟩)

/-- Append a newly parked `BeadP` at the LEFT end of a `PChain` (`ps → ps ++ [wNew]`). -/
theorem PChain.snoc {st : NetState} {oldL newL r : PortRef} {b eb : Nat} {wNew : Word}
    {ws : List Word} {ids : List Nat} :
    PChain st (.cell b 0) r ws ids →
    BeadP st b eb wNew newL oldL [] →
    (ws = [] → oldL = r) →
    r.notIn [b, eb] → newL.notIn (ids ++ [b, eb]) →
    b ∉ ids → eb ∉ ids →
    PChain st newL r (ws ++ [wNew]) (ids ++ [b, eb])
  | .nil _, hB, hOldWire, hROut, hLOut, _, _ => by
      have hrEq : oldL = r := hOldWire rfl
      subst hrEq
      exact PChain.cons hB (PChain.nil hB.h1.symm) hROut
        (portNotIn_sub hLOut (fun z hz => by simp at hz ⊢; exact hz)) (by simp) (by simp)
  | .cons (b := b1) (eb := eb1) (ws := ws1) (ids := ids1) hB1 hrest hR1 _ hb1 heb1,
    hB, _, hROut, hLOut, hbNot, hebNot => by
      have hbNot1 : b ∉ ids1 := fun hm => hbNot (by simp [hm])
      have hebNot1 : eb ∉ ids1 := fun hm => hebNot (by simp [hm])
      have hRnew : r.notIn (b1 :: eb1 :: (ids1 ++ [b, eb])) := by
        cases r with
        | root => trivial
        | cell id _ =>
          intro hm; simp at hm
          rcases hm with rfl | rfl | hm' | rfl | rfl
          · exact hR1 (by simp)
          · exact hR1 (by simp)
          · exact hR1 (by simp [hm'])
          · exact hROut (by simp)
          · exact hROut (by simp)
      have hOld1 : ws1 = [] → oldL = .cell b1 1 := by
        intro hnil
        cases hrest with
        | nil hw => exact (HasWire.det hw hB.h0).1.symm
        | cons _ _ _ _ _ _ => cases hnil
      have hsub := hrest.snoc hB hOld1
        (by simp [PortRef.notIn]; exact ⟨fun h => hbNot (by simp [h]), fun h => hebNot (by simp [h])⟩)
        (portNotIn_sub hLOut (fun z hz => by
          simp at hz ⊢
          rcases hz with hz | rfl | rfl
          · exact Or.inr (Or.inr (Or.inl hz))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        hbNot1 hebNot1
      exact PChain.cons hB1 hsub hRnew
        (portNotIn_sub hLOut (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl <;> simp))
        (by simp [hb1]; exact ⟨fun h => hbNot (by simp [h]), fun h => hebNot (by simp [h])⟩)
        (by simp [heb1]; exact ⟨fun h => hbNot (by simp [h]), fun h => hebNot (by simp [h])⟩)

/-- Elastic `NChain` crossing (ascending `P_d` order `eval(N_i) < eval(P_k)`):
    `BeadP(wa)` enters from `leftP` facing `NChain` (`ns`),
    crosses all `ns.length` beads in `4 * ns.length` steps (`nextTs` unchanged),
    emits `ns.map (fun wN => catWord wa (invWord wN))` (each positive since `eval wN < eval wa`!),
    and parks at the right facing `rightP`! -/
theorem soliton_pass_Nchain :
    ∀ {ns : List Word} {ids : List Nat} {st : NetState} {bP eP : Nat} {wa : Word}
      {leftP firstP rightP : PortRef},
      ValidWord wa →
      (∀ wN ∈ ns, ValidWord wN ∧ ptLt (evalWord wN [0]) (evalWord wa [0])) →
      BeadP st bP eP wa leftP firstP [] →
      NChain st (.cell bP 0) rightP ns ids →
      bP ∉ ids → eP ∉ ids →
      leftP.notIn (bP :: eP :: ids) →
      rightP.notIn (bP :: eP :: ids) →
      ∃ st' bOut eOut ids' midBack,
        NetSteps st (4 * ns.length) (ns.map (fun wN => catWord wa (invWord wN))) st' ∧
        st'.nextTs = st.nextTs ∧
        FramePres st st' (bP :: eP :: ids) ∧
        (bOut = bP ∨ st.nid ≤ bOut) ∧ (eOut = eP ∨ st.nid ≤ eOut) ∧
        (∀ x ∈ ids', st.nid ≤ x) ∧
        bOut ∉ ids' ∧ eOut ∉ ids' ∧
        NChain st' leftP (.cell bOut 1) ns ids' ∧
        BeadP st' bOut eOut wa midBack rightP [] ∧
        (match ns with | [] => midBack = leftP | _ => True)
  | [], _, st, bP, eP, wa, leftP, firstP, rightP, _, _, hP, NChain.nil hw, _, _, _, _ => by
      have hEq : firstP = rightP := (HasWire.det hP.h0 hw).1
      rw [hEq] at hP
      exact ⟨st, bP, eP, [], leftP, NetSteps.refl st, rfl, FramePres.refl st _,
        Or.inl rfl, Or.inl rfl, (fun _ h => nomatch h), by simp, by simp,
        NChain.nil hP.h1.symm, hP, rfl⟩
  | w :: ws, _, st, bP, eP, wa, leftP, firstP, rightP, hwa, hall, hP,
      NChain.cons (midP := midP) (b := b) (eb := eb) (ids := idsRest) hB hrest hLOut hROut hbNot hebNot,
      hbPNot, hePNot, hLeftOut, hRightOut => by
      have hEqFirst : firstP = .cell b 0 := (HasWire.det hP.h0 hB.h0.symm).1
      rw [hEqFirst] at hP
      have hdPN : bP ≠ b := fun h => hbPNot (by simp [h])
      have hdPeN : bP ≠ eb := fun h => hbPNot (by simp [h])
      have hdNeP : b ≠ eP := fun h => hePNot (by simp [h])
      have hdePeN : eP ≠ eb := fun h => hePNot (by simp [h])
      have hoLeft4 : leftP.notIn [bP, eP, b, eb] :=
        portNotIn_sub hLeftOut (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl | rfl <;> simp)
      have hoMid4 : midP.notIn [bP, eP, b, eb] :=
        match hrest with
        | .nil hw => by
          have hEq := (HasWire.det hB.h1 hw).1
          rw [hEq]
          exact portNotIn_sub hRightOut (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl | rfl <;> simp)
        | .cons (b := b') hB' _ _ _ _ _ => by
          have hEq := (HasWire.det hB.h1 hB'.h0.symm).1
          rw [hEq]
          simp only [PortRef.notIn, List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl)
          · exact hbPNot (by simp)
          · exact hePNot (by simp)
          · exact hbNot (by simp)
          · exact hebNot (by simp)
      have ⟨hwVal, hwLt⟩ := hall w (by simp)
      have hcmp : stackCmp3 (evalWord (catWord wa (invWord w)) [0]) [0] = .pos :=
        stackCmp3_eq_pos_of_ptLt ((evalWord_inv_lt_iff hwa hwVal).mp hwLt)
      obtain ⟨s1, c0, y1, f0, x1, htr1, hs1_ts, hF1, hc0, hy1, hf0, hx1,
              hcy, hcf, hcx, hyf, hyx, hfx, hN1, hP1⟩ :=
        soliton_dup_comm hdPN hdPeN hdNeP hdePeN hP hB hoLeft4 hoMid4 hcmp (by decide)
      have hrest_ids_lt := hrest.ids_lt
      have hdisjRest : listDisj idsRest [bP, eP, b, eb] := by
        intro z hz hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact hbPNot (by simp [hz])
        · exact hePNot (by simp [hz])
        · exact hbNot hz
        · exact hebNot hz
      have hRNot4 : rightP.notIn [bP, eP, b, eb] :=
        portNotIn_sub hRightOut (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl | rfl <;> simp)
      have hf0NotRest : f0 ∉ idsRest := fun hm => by have := hrest_ids_lt f0 hm; omega
      have hx1NotRest : x1 ∉ idsRest := fun hm => by have := hrest_ids_lt x1 hm; omega
      have hc0NotRest : c0 ∉ idsRest := fun hm => by have := hrest_ids_lt c0 hm; omega
      have hy1NotRest : y1 ∉ idsRest := fun hm => by have := hrest_ids_lt y1 hm; omega
      have hrest1 : NChain s1 (.cell f0 0) rightP ws idsRest :=
        hrest.relink_left hF1 hdisjRest hRNot4 hB.h1 hP1.h0 (by simp [PortRef.notIn, hf0NotRest])
      have hRlt : rightP.ltBound st.nid := hrest.right_ltBound
      have hRNotRec : rightP.notIn (f0 :: x1 :: idsRest) := by
        cases rightP with
        | root => trivial
        | cell id _ =>
          intro hm; simp only [List.mem_cons] at hm
          rcases hm with rfl | rfl | hm'
          · simp [PortRef.ltBound] at hRlt; omega
          · simp [PortRef.ltBound] at hRlt; omega
          · exact hRightOut (by simp [hm'])
      have hc0NotRec : (PortRef.cell c0 1).notIn (f0 :: x1 :: idsRest) := by
        simp [PortRef.notIn, hcf, hcx, hc0NotRest]
      obtain ⟨s2, bOut, eOut, ids', midBack, htr2, hs2_ts, hF2, hbOut, heOut, hids'Ge,
              hbOutNot, heOutNot, hChain2, hPOut, _⟩ :=
        soliton_pass_Nchain hwa (fun z hz => hall z (List.mem_cons_of_mem _ hz)) hP1 hrest1
          hf0NotRest hx1NotRest hc0NotRec hRNotRec
      have hFAll : FramePres st s2 (bP :: eP :: b :: eb :: idsRest) :=
        FramePres.of_fresh_kills (FramePres.weaken hF1 (fun x hx => by
          simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> simp)) hF2
          (fun x hx => by
            simp only [List.mem_cons] at hx
            rcases hx with rfl | rfl | hm
            · exact Or.inr hf0
            · exact Or.inr hx1
            · exact Or.inl (by simp [hm]))
      have hc0NotK2 : c0 ∉ f0 :: x1 :: idsRest := by simp [hcf, hcx, hc0NotRest]
      have hy1NotK2 : y1 ∉ f0 :: x1 :: idsRest := by simp [hyf, hyx, hy1NotRest]
      have hLeftLt : leftP.ltBound st.nid := hP.h1.2.2.1
      have hLeftNotK2 : leftP.notIn (f0 :: x1 :: idsRest) := by
        cases leftP with
        | root => trivial
        | cell id _ =>
          intro hm; simp only [List.mem_cons] at hm
          rcases hm with rfl | rfl | hm'
          · simp [PortRef.ltBound] at hLeftLt; omega
          · simp [PortRef.ltBound] at hLeftLt; omega
          · exact hLeftOut (by simp [hm'])
      have hN1_c0 : HasNode s2 c0 ⟨.dupNeg, w⟩ := hF2.2.1 _ _ hc0NotK2 hN1.hN
      have hN1_y1 : HasNode s2 y1 ⟨.eraNeg, []⟩ := hF2.2.1 _ _ hy1NotK2 hN1.hE
      have hN1_w2 : HasWire s2 (.cell c0 2) (.cell y1 0) [] :=
        hF2.2.2 _ _ _ (by simp [PortRef.notIn, hc0NotK2]) (by simp [PortRef.notIn, hy1NotK2]) hN1.h2
      have hN1_w0 : HasWire s2 (.cell c0 0) leftP [] :=
        hF2.2.2 _ _ _ (by simp [PortRef.notIn, hc0NotK2]) hLeftNotK2 hN1.h0
      obtain ⟨mid2, hmid2⟩ := hChain2.left_wire
      have hN1_s2 : BeadN s2 c0 y1 w mid2 leftP [] := ⟨hcy, hN1_c0, hN1_y1, hN1_w2, hmid2, hN1_w0⟩
      have hc0_lt_s1 : c0 < s1.nid := hN1.hN.1
      have hy1_lt_s1 : y1 < s1.nid := hN1.hE.1
      have hbOutGe : st.nid ≤ bOut := hbOut.elim (fun h => h ▸ hf0) (Nat.le_trans hF1.1)
      have heOutGe : st.nid ≤ eOut := heOut.elim (fun h => h ▸ hx1) (Nat.le_trans hF1.1)
      have hbOutNeC0 : bOut ≠ c0 := hbOut.elim (fun h => h ▸ hcf.symm) (fun h => by omega)
      have hbOutNeY1 : bOut ≠ y1 := hbOut.elim (fun h => h ▸ hyf.symm) (fun h => by omega)
      have heOutNeC0 : eOut ≠ c0 := heOut.elim (fun h => h ▸ hcx.symm) (fun h => by omega)
      have heOutNeY1 : eOut ≠ y1 := heOut.elim (fun h => h ▸ hyx.symm) (fun h => by omega)
      have hc0NotIds' : c0 ∉ ids' := fun hm => by have := hids'Ge c0 hm; omega
      have hy1NotIds' : y1 ∉ ids' := fun hm => by have := hids'Ge y1 hm; omega
      have hLeftOutFinal : leftP.notIn (c0 :: y1 :: ids') := by
        cases leftP with
        | root => trivial
        | cell id _ =>
          intro hm; simp only [List.mem_cons] at hm
          simp [PortRef.ltBound] at hLeftLt
          rcases hm with rfl | rfl | hm'
          · omega
          · omega
          · have := hids'Ge id hm'; have := hF1.1; omega
      have hStepsEq : 4 * (w :: ws).length = 4 + 4 * ws.length := by simp [Nat.mul_succ]; omega
      have htrAll : NetSteps st (4 * (w :: ws).length)
          ((w :: ws).map (fun wN => catWord wa (invWord wN))) s2 := by
        rw [hStepsEq]
        have hcomb := NetSteps.trans htr1 htr2
        simpa using hcomb
      refine ⟨s2, bOut, eOut, c0 :: y1 :: ids', midBack, htrAll, by rw [hs2_ts, hs1_ts], hFAll,
        Or.inr hbOutGe, Or.inr heOutGe,
        fun x hx => by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx'
          · exact hc0
          · exact hy1
          · exact Nat.le_trans hF1.1 (hids'Ge x hx'),
        by simp [hbOutNeC0, hbOutNeY1, hbOutNot],
        by simp [heOutNeC0, heOutNeY1, heOutNot],
        NChain.cons hN1_s2 hChain2 hLeftOutFinal (by simp [PortRef.notIn, hbOutNeC0, hbOutNeY1]) hc0NotIds' hy1NotIds',
        hPOut, trivial⟩

/-- Elastic `PChain` crossing (ascending `P_d` order `eval(P_i) < eval(N_k)`):
    `BeadN(wb)` enters from `rightP` facing `PChain` (`ps`),
    crosses all `ps.length` beads in `4 * ps.length` steps (`nextTs` unchanged),
    emits `ps.map (fun wP => invWord (catWord wP (invWord wb)))` (positive since `eval wP < eval wb`!),
    and parks at the left facing `leftP`! -/
theorem soliton_pass_Pchain :
    ∀ {ps : List Word} {ids : List Nat} {st : NetState} {bN eN : Nat} {wb : Word}
      {leftP firstP rightP : PortRef},
      ValidWord wb →
      (∀ wP ∈ ps, ValidWord wP ∧ ptLt (evalWord wP [0]) (evalWord wb [0])) →
      BeadN st bN eN wb rightP firstP [] →
      PChain st leftP (.cell bN 0) ps ids →
      bN ∉ ids → eN ∉ ids →
      leftP.notIn (bN :: eN :: ids) →
      rightP.notIn (bN :: eN :: ids) →
      ∃ st' bOut eOut ids' midBack,
        NetSteps st (4 * ps.length) (ps.map (fun wP => invWord (catWord wP (invWord wb)))) st' ∧
        st'.nextTs = st.nextTs ∧
        FramePres st st' (bN :: eN :: ids) ∧
        (bOut = bN ∨ st.nid ≤ bOut) ∧ (eOut = eN ∨ st.nid ≤ eOut) ∧
        (∀ x ∈ ids', st.nid ≤ x) ∧
        bOut ∉ ids' ∧ eOut ∉ ids' ∧
        PChain st' (.cell bOut 1) rightP ps ids' ∧
        BeadN st' bOut eOut wb midBack leftP [] ∧
        (match ps with | [] => midBack = rightP | _ => True)
  | [], _, st, bN, eN, wb, leftP, firstP, rightP, _, _, hN, PChain.nil hw, _, _, _, _ => by
      have hEq : firstP = leftP := (HasWire.det hN.h0 hw.symm).1
      rw [hEq] at hN
      exact ⟨st, bN, eN, [], rightP, NetSteps.refl st, rfl, FramePres.refl st _,
        Or.inl rfl, Or.inl rfl, (fun _ h => nomatch h), by simp, by simp,
        PChain.nil hN.h1, hN, rfl⟩
  | w :: ws, _, st, bN, eN, wb, leftP, firstP, rightP, hwb, hall, hN,
      PChain.cons (midP := midP) (b := b) (eb := eb) (ids := idsRest) hP hrest hROut hLOut hbNot hebNot,
      hbNNot, heNNot, hLeftOut, hRightOut => by
      have hEqFirst : firstP = .cell b 0 := (HasWire.det hN.h0 hP.h0.symm).1
      rw [hEqFirst] at hN
      have hdPN : b ≠ bN := fun h => hbNNot (by simp [h])
      have hdPeN : b ≠ eN := fun h => heNNot (by simp [h])
      have hdNeP : bN ≠ eb := fun h => hbNNot (by simp [h])
      have hdePeN : eb ≠ eN := fun h => heNNot (by simp [h])
      have hoRight4 : rightP.notIn [b, eb, bN, eN] :=
        portNotIn_sub hRightOut (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl | rfl <;> simp)
      have hoMid4 : midP.notIn [b, eb, bN, eN] :=
        match hrest with
        | .nil hw => by
          have hEq := (HasWire.det hP.h1 hw.symm).1
          rw [hEq]
          exact portNotIn_sub hLeftOut (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl | rfl <;> simp)
        | .cons (b := b') hP' _ _ _ _ _ => by
          have hEq := (HasWire.det hP.h1 hP'.h0.symm).1
          rw [hEq]
          simp only [PortRef.notIn, List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl)
          · exact hbNot (by simp)
          · exact hebNot (by simp)
          · exact hbNNot (by simp)
          · exact heNNot (by simp)
      have ⟨hwVal, hwLt⟩ := hall w (by simp)
      have hcmp : stackCmp3 (evalWord (catWord w (invWord wb)) [0]) [0] = .neg :=
        stackCmp3_eq_neg_of_ptLt ((evalWord_inv_gt_iff hwVal hwb).mp hwLt)
      obtain ⟨s1, c0, y1, f0, x1, htr1, hs1_ts, hF1, hc0, hy1, hf0, hx1,
              hcy, hcf, hcx, hyf, hyx, hfx, hN1, hP1⟩ :=
        soliton_dup_comm hdPN hdPeN hdNeP hdePeN hP hN hoMid4 hoRight4 hcmp (by decide)
      have hrest_ids_lt := hrest.ids_lt
      have hdisjRest : listDisj idsRest [b, eb, bN, eN] := by
        intro z hz hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact hbNot hz
        · exact hebNot hz
        · exact hbNNot (by simp [hz])
        · exact heNNot (by simp [hz])
      have hLNot4 : leftP.notIn [b, eb, bN, eN] :=
        portNotIn_sub hLeftOut (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl | rfl <;> simp)
      have hc0NotRest : c0 ∉ idsRest := fun hm => by have := hrest_ids_lt c0 hm; omega
      have hy1NotRest : y1 ∉ idsRest := fun hm => by have := hrest_ids_lt y1 hm; omega
      have hf0NotRest : f0 ∉ idsRest := fun hm => by have := hrest_ids_lt f0 hm; omega
      have hx1NotRest : x1 ∉ idsRest := fun hm => by have := hrest_ids_lt x1 hm; omega
      have hrest1 : PChain s1 leftP (.cell c0 0) ws idsRest :=
        hrest.relink_right hF1 hdisjRest hLNot4 hP.h1 hN1.h0 (by simp [PortRef.notIn, hc0NotRest])
      have hLlt : leftP.ltBound st.nid := hrest.left_ltBound
      have hLNotRec : leftP.notIn (c0 :: y1 :: idsRest) := by
        cases leftP with
        | root => trivial
        | cell id _ =>
          intro hm; simp only [List.mem_cons] at hm
          rcases hm with rfl | rfl | hm'
          · simp [PortRef.ltBound] at hLlt; omega
          · simp [PortRef.ltBound] at hLlt; omega
          · exact hLeftOut (by simp [hm'])
      have hf0NotRec : (PortRef.cell f0 1).notIn (c0 :: y1 :: idsRest) := by
        simp [PortRef.notIn, hcf.symm, hyf.symm, hf0NotRest]
      obtain ⟨s2, bOut, eOut, ids', midBack, htr2, hs2_ts, hF2, hbOut, heOut, hids'Ge,
              hbOutNot, heOutNot, hChain2, hNOut, _⟩ :=
        soliton_pass_Pchain hwb (fun z hz => hall z (List.mem_cons_of_mem _ hz)) hN1 hrest1
          hc0NotRest hy1NotRest hLNotRec hf0NotRec
      have hFAll : FramePres st s2 (bN :: eN :: b :: eb :: idsRest) :=
        FramePres.of_fresh_kills (FramePres.weaken hF1 (fun x hx => by
          simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> simp)) hF2
          (fun x hx => by
            simp only [List.mem_cons] at hx
            rcases hx with rfl | rfl | hm
            · exact Or.inr hc0
            · exact Or.inr hy1
            · exact Or.inl (by simp [hm]))
      have hf0NotK2 : f0 ∉ c0 :: y1 :: idsRest := by simp [hcf.symm, hyf.symm, hf0NotRest]
      have hx1NotK2 : x1 ∉ c0 :: y1 :: idsRest := by simp [hcx.symm, hyx.symm, hx1NotRest]
      have hRightLt : rightP.ltBound st.nid := hN.h1.2.2.1
      have hRightNotK2 : rightP.notIn (c0 :: y1 :: idsRest) := by
        cases rightP with
        | root => trivial
        | cell id _ =>
          intro hm; simp only [List.mem_cons] at hm
          rcases hm with rfl | rfl | hm'
          · simp [PortRef.ltBound] at hRightLt; omega
          · simp [PortRef.ltBound] at hRightLt; omega
          · exact hRightOut (by simp [hm'])
      have hP1_f0 : HasNode s2 f0 ⟨.dupPos, w⟩ := hF2.2.1 _ _ hf0NotK2 hP1.hP
      have hP1_x1 : HasNode s2 x1 ⟨.eraPos, []⟩ := hF2.2.1 _ _ hx1NotK2 hP1.hE
      have hP1_w2 : HasWire s2 (.cell f0 2) (.cell x1 0) [] :=
        hF2.2.2 _ _ _ (by simp [PortRef.notIn, hf0NotK2]) (by simp [PortRef.notIn, hx1NotK2]) hP1.h2
      have hP1_w0 : HasWire s2 (.cell f0 0) rightP [] :=
        hF2.2.2 _ _ _ (by simp [PortRef.notIn, hf0NotK2]) hRightNotK2 hP1.h0
      obtain ⟨mid2, hmid2⟩ := hChain2.right_wire
      have hP1_s2 : BeadP s2 f0 x1 w mid2 rightP [] := ⟨hfx, hP1_f0, hP1_x1, hP1_w2, hmid2, hP1_w0⟩
      have hf0_lt_s1 : f0 < s1.nid := hP1.hP.1
      have hx1_lt_s1 : x1 < s1.nid := hP1.hE.1
      have hbOutGe : st.nid ≤ bOut := hbOut.elim (fun h => h ▸ hc0) (Nat.le_trans hF1.1)
      have heOutGe : st.nid ≤ eOut := heOut.elim (fun h => h ▸ hy1) (Nat.le_trans hF1.1)
      have hbOutNeF0 : bOut ≠ f0 := hbOut.elim (fun h => h ▸ hcf) (fun h => by omega)
      have hbOutNeX1 : bOut ≠ x1 := hbOut.elim (fun h => h ▸ hcx) (fun h => by omega)
      have heOutNeF0 : eOut ≠ f0 := heOut.elim (fun h => h ▸ hyf) (fun h => by omega)
      have heOutNeX1 : eOut ≠ x1 := heOut.elim (fun h => h ▸ hyx) (fun h => by omega)
      have hf0NotIds' : f0 ∉ ids' := fun hm => by have := hids'Ge f0 hm; omega
      have hx1NotIds' : x1 ∉ ids' := fun hm => by have := hids'Ge x1 hm; omega
      have hRightOutFinal : rightP.notIn (f0 :: x1 :: ids') := by
        cases rightP with
        | root => trivial
        | cell id _ =>
          intro hm; simp only [List.mem_cons] at hm
          simp [PortRef.ltBound] at hRightLt
          rcases hm with rfl | rfl | hm'
          · omega
          · omega
          · have := hids'Ge id hm'; have := hF1.1; omega
      have hStepsEq : 4 * (w :: ws).length = 4 + 4 * ws.length := by simp [Nat.mul_succ]; omega
      have htrAll : NetSteps st (4 * (w :: ws).length)
          ((w :: ws).map (fun wP => invWord (catWord wP (invWord wb)))) s2 := by
        rw [hStepsEq]
        have hcomb := NetSteps.trans htr1 htr2
        simpa using hcomb
      refine ⟨s2, bOut, eOut, f0 :: x1 :: ids', midBack, htrAll, by rw [hs2_ts, hs1_ts], hFAll,
        Or.inr hbOutGe, Or.inr heOutGe,
        fun x hx => by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx'
          · exact hf0
          · exact hx1
          · exact Nat.le_trans hF1.1 (hids'Ge x hx'),
        by simp [hbOutNeF0, hbOutNeX1, hbOutNot],
        by simp [heOutNeF0, heOutNeX1, heOutNot],
        PChain.cons hP1_s2 hChain2 hRightOutFinal (by simp [PortRef.notIn, hbOutNeF0, hbOutNeX1]) hf0NotIds' hx1NotIds',
        hNOut, trivial⟩

-- ----------------------------------------------------------------------------
-- 4C. EXACT COMPILATION SPECS FOR `utB2Sol` & `utTowerB2Sol`, PLUS STAGE MACROS
-- ----------------------------------------------------------------------------

/-- Generic disjoint-arc list wire extractor (zero WHNF unfolding!). -/
def AllPortsDisj : List (PortRef × PortRef × Word) → Prop
  | [] => True
  | (a, b, _) :: rest => a ≠ b ∧ ¬ PortInArcs a rest ∧ ¬ PortInArcs b rest ∧ AllPortsDisj rest

theorem hasWire_linkList_of_disj {st : NetState} :
    ∀ {ls : List (PortRef × PortRef × Word)},
      AllPortsDisj ls →
      (∀ a b w, (a, b, w) ∈ ls → a.ltBound st.nid ∧ b.ltBound st.nid) →
      ∀ a b w, (a, b, w) ∈ ls → HasWire (linkList st ls) a b w
  | [], _, _, _, _, _, hm => nomatch hm
  | (u, v, wuv) :: rest, ⟨huv, hu, hv, hrest⟩, hlt, a, b, w, hm => by
      simp only [List.mem_cons] at hm
      rcases hm with hEq | hTail
      · cases hEq
        have ⟨hltA, hltB⟩ := hlt u v wuv (by simp)
        exact hasWire_linkList_head huv hltA hltB hu hv
      · exact hasWire_linkList_of_disj (st := linkState st u v wuv) hrest
          (fun x y z hxyz => hlt x y z (List.mem_cons_of_mem _ hxyz)) a b w hTail

def offsetPairInList (p : Nat × Nat) : List ((Nat × Nat) × (Nat × Nat) × Word) → Bool
  | [] => false
  | (a, b, _) :: rest => (p == a) || (p == b) || offsetPairInList p rest

def offsetArcsDisj : List ((Nat × Nat) × (Nat × Nat) × Word) → Bool
  | [] => true
  | (a, b, _) :: rest => !(a == b) && !offsetPairInList a rest && !offsetPairInList b rest && offsetArcsDisj rest

def mapOffsetArcs (base : Nat) (os : List ((Nat × Nat) × (Nat × Nat) × Word)) :
    List (PortRef × PortRef × Word) :=
  os.map (fun ((k1, p1), (k2, p2), w) => (.cell (base + k1) p1, .cell (base + k2) p2, w))

theorem not_portInArcs_of_offset (base : Nat) (k p : Nat) :
    ∀ (os : List ((Nat × Nat) × (Nat × Nat) × Word)),
      offsetPairInList (k, p) os = false →
      ¬ PortInArcs (.cell (base + k) p) (mapOffsetArcs base os)
  | [], _ => id
  | ((k1, p1), (k2, p2), w) :: rest, h => by
      simp only [offsetPairInList, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
      simp only [mapOffsetArcs, List.map_cons, PortInArcs]
      rintro (heq1 | heq2 | hrest)
      · have ⟨hid, hp⟩ := PortRef.cell.inj heq1
        exact h.1.1 (by congr 1 <;> omega)
      · have ⟨hid, hp⟩ := PortRef.cell.inj heq2
        exact h.1.2 (by congr 1 <;> omega)
      · exact not_portInArcs_of_offset base k p rest h.2 hrest

theorem allPortsDisj_mapOffsetArcs (base : Nat) :
    ∀ (os : List ((Nat × Nat) × (Nat × Nat) × Word)),
      offsetArcsDisj os = true →
      AllPortsDisj (mapOffsetArcs base os)
  | [], _ => trivial
  | ((k1, p1), (k2, p2), w) :: rest, h => by
      simp only [offsetArcsDisj, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
      refine ⟨?_, not_portInArcs_of_offset base k1 p1 rest h.1.1.2,
                  not_portInArcs_of_offset base k2 p2 rest h.1.2,
                  allPortsDisj_mapOffsetArcs base rest h.2⟩
      intro heq
      have ⟨hid, hp⟩ := PortRef.cell.inj heq
      exact h.1.1.1 (by congr 1 <;> omega)

def b2SolOffsets : List ((Nat × Nat) × (Nat × Nat) × Word) :=
  [ ((0, 1), (1, 0), []),
    ((2, 0), (0, 0), []),
    ((3, 1), (0, 2), [.neg 1]),
    ((3, 2), (2, 1), []),
    ((4, 2), (2, 2), []),
    ((4, 1), (3, 0), []),
    ((6, 1), (5, 2), []),
    ((7, 2), (6, 2), []),
    ((7, 1), (5, 1), []),
    ((8, 0), (4, 0), []),
    ((8, 1), (7, 0), []),
    ((9, 2), (8, 2), []),
    ((9, 1), (6, 0), [.neg 1]),
    ((10, 2), (9, 0), []),
    ((10, 1), (5, 0), [.neg 1, .neg 1]) ]

private theorem b2SolOffsets_disj : offsetArcsDisj b2SolOffsets = true := rfl

def b2SolKinds : List CellKind :=
  [.lam, .eraNeg, .app, .dupNeg, .lam, .app, .app, .lam, .app, .lam, .lam]

def allocKindList (st : NetState) : List CellKind → NetState
  | [] => st
  | k :: rest => allocKindList (allocCell st k []).2 rest

def b2SolIds (b : Nat) : List Nat :=
  [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 6, b + 7, b + 8, b + 9, b + 10]

/-- Exact 11-cell, 15-wire compiled block of `utB2Sol` rooted at base cell `b`. -/
structure B2SolCopy (st : NetState) (b : Nat) : Prop where
  n0 : HasNode st b ⟨.lam, []⟩
  n1 : HasNode st (b + 1) ⟨.eraNeg, []⟩
  n2 : HasNode st (b + 2) ⟨.app, []⟩
  n3 : HasNode st (b + 3) ⟨.dupNeg, []⟩
  n4 : HasNode st (b + 4) ⟨.lam, []⟩
  n5 : HasNode st (b + 5) ⟨.app, []⟩
  n6 : HasNode st (b + 6) ⟨.app, []⟩
  n7 : HasNode st (b + 7) ⟨.lam, []⟩
  n8 : HasNode st (b + 8) ⟨.app, []⟩
  n9 : HasNode st (b + 9) ⟨.lam, []⟩
  n10 : HasNode st (b + 10) ⟨.lam, []⟩
  w01 : HasWire st (.cell b 1) (.cell (b + 1) 0) []
  w20 : HasWire st (.cell (b + 2) 0) (.cell b 0) []
  w31 : HasWire st (.cell (b + 3) 1) (.cell b 2) [.neg 1]
  w32 : HasWire st (.cell (b + 3) 2) (.cell (b + 2) 1) []
  w42 : HasWire st (.cell (b + 4) 2) (.cell (b + 2) 2) []
  w41 : HasWire st (.cell (b + 4) 1) (.cell (b + 3) 0) []
  w61 : HasWire st (.cell (b + 6) 1) (.cell (b + 5) 2) []
  w72 : HasWire st (.cell (b + 7) 2) (.cell (b + 6) 2) []
  w71 : HasWire st (.cell (b + 7) 1) (.cell (b + 5) 1) []
  w80 : HasWire st (.cell (b + 8) 0) (.cell (b + 4) 0) []
  w81 : HasWire st (.cell (b + 8) 1) (.cell (b + 7) 0) []
  w92 : HasWire st (.cell (b + 9) 2) (.cell (b + 8) 2) []
  w91 : HasWire st (.cell (b + 9) 1) (.cell (b + 6) 0) [.neg 1]
  w102 : HasWire st (.cell (b + 10) 2) (.cell (b + 9) 0) []
  w101 : HasWire st (.cell (b + 10) 1) (.cell (b + 5) 0) [.neg 1, .neg 1]

theorem B2SolCopy.frame {st st' : NetState} {b : Nat} {killed : List Nat}
    (h : B2SolCopy st b) (hF : FramePres st st' killed) (hdisj : listDisj (b2SolIds b) killed) :
    B2SolCopy st' b := by
  have hk : ∀ k, k ≤ 10 → b + k ∉ killed := fun k hk => hdisj (b + k) (by
    have h11 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
    rcases h11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [b2SolIds])
  have hp : ∀ k p, k ≤ 10 → (PortRef.cell (b + k) p).notIn killed := fun k p hle => hk k hle
  exact ⟨hF.2.1 _ _ (hk 0 (by omega)) h.n0, hF.2.1 _ _ (hk 1 (by omega)) h.n1,
         hF.2.1 _ _ (hk 2 (by omega)) h.n2, hF.2.1 _ _ (hk 3 (by omega)) h.n3,
         hF.2.1 _ _ (hk 4 (by omega)) h.n4, hF.2.1 _ _ (hk 5 (by omega)) h.n5,
         hF.2.1 _ _ (hk 6 (by omega)) h.n6, hF.2.1 _ _ (hk 7 (by omega)) h.n7,
         hF.2.1 _ _ (hk 8 (by omega)) h.n8, hF.2.1 _ _ (hk 9 (by omega)) h.n9,
         hF.2.1 _ _ (hk 10 (by omega)) h.n10,
         hF.2.2 _ _ _ (hp 0 1 (by omega)) (hp 1 0 (by omega)) h.w01,
         hF.2.2 _ _ _ (hp 2 0 (by omega)) (hp 0 0 (by omega)) h.w20,
         hF.2.2 _ _ _ (hp 3 1 (by omega)) (hp 0 2 (by omega)) h.w31,
         hF.2.2 _ _ _ (hp 3 2 (by omega)) (hp 2 1 (by omega)) h.w32,
         hF.2.2 _ _ _ (hp 4 2 (by omega)) (hp 2 2 (by omega)) h.w42,
         hF.2.2 _ _ _ (hp 4 1 (by omega)) (hp 3 0 (by omega)) h.w41,
         hF.2.2 _ _ _ (hp 6 1 (by omega)) (hp 5 2 (by omega)) h.w61,
         hF.2.2 _ _ _ (hp 7 2 (by omega)) (hp 6 2 (by omega)) h.w72,
         hF.2.2 _ _ _ (hp 7 1 (by omega)) (hp 5 1 (by omega)) h.w71,
         hF.2.2 _ _ _ (hp 8 0 (by omega)) (hp 4 0 (by omega)) h.w80,
         hF.2.2 _ _ _ (hp 8 1 (by omega)) (hp 7 0 (by omega)) h.w81,
         hF.2.2 _ _ _ (hp 9 2 (by omega)) (hp 8 2 (by omega)) h.w92,
         hF.2.2 _ _ _ (hp 9 1 (by omega)) (hp 6 0 (by omega)) h.w91,
         hF.2.2 _ _ _ (hp 10 2 (by omega)) (hp 9 0 (by omega)) h.w102,
         hF.2.2 _ _ _ (hp 10 1 (by omega)) (hp 5 0 (by omega)) h.w101⟩

theorem allocKindList_spec (st : NetState) : ∀ (ks : List CellKind),
    let s' := allocKindList st ks
    s'.nid = st.nid + ks.length ∧
    s'.nextTs = st.nextTs ∧
    (∀ (i : Nat) (hi : i < ks.length), HasNode s' (st.nid + i) ⟨ks[i], []⟩) ∧
    (∀ id c, HasNode st id c → HasNode s' id c) ∧
    (∀ a b w, HasWire st a b w → HasWire s' a b w)
  | [] => ⟨by simp [allocKindList], rfl, (fun i hi => nomatch hi), (fun _ _ h => h), (fun _ _ _ h => h)⟩
  | k :: rest => by
      have hsub := allocKindList_spec (allocCell st k []).2 rest
      refine ⟨by dsimp only [allocKindList] at hsub ⊢; rw [hsub.1]; simp [allocCell]; omega,
              by exact hsub.2.1,
              ?_,
              fun id c hnd => hsub.2.2.2.1 id c (hasNode_allocCell_other hnd),
              fun a b w hw => hsub.2.2.2.2 a b w (hasWire_allocCell hw)⟩
      intro i hi
      cases i with
      | zero =>
        simpa [allocKindList] using hsub.2.2.2.1 st.nid ⟨k, []⟩ (hasNode_allocCell_self st k [])
      | succ j =>
        have hj : j < rest.length := by simp at hi; omega
        have h1 := hsub.2.2.1 j hj
        have heq : (allocCell st k []).2.nid + j = st.nid + (j + 1) := by simp [allocCell]; omega
        simpa [allocKindList, heq] using h1

/-- Exact definitional reduction of `compileDirect utB2Sol st` to `linkList (allocKindList st b2SolKinds) (mapOffsetArcs st.nid b2SolOffsets)`! -/
theorem compileDirect_utB2Sol_eq (st : NetState) :
    compileDirect utB2Sol st =
      (.port (.cell (st.nid + 10) 0), [], linkList (allocKindList st b2SolKinds) (mapOffsetArcs st.nid b2SolOffsets)) :=
  rfl

/-- Complete specification of `compileDirect utB2Sol st`:
    allocates 11 cells `st.nid .. st.nid + 10`, builds `B2SolCopy`, and frames all prior nodes & wires! -/
theorem compileDirect_utB2Sol_spec (st : NetState) :
    let (r, vs, st') := compileDirect utB2Sol st
    r = .port (.cell (st.nid + 10) 0) ∧ vs = [] ∧
    st'.nid = st.nid + 11 ∧ st'.nextTs = st.nextTs ∧
    FramePres st st' [] ∧ B2SolCopy st' st.nid := by
  rw [compileDirect_utB2Sol_eq]
  let sA := allocKindList st b2SolKinds
  have hA := allocKindList_spec st b2SolKinds
  have hnidA : sA.nid = st.nid + 11 := hA.1
  have hltArcs : ∀ a b w, (a, b, w) ∈ mapOffsetArcs st.nid b2SolOffsets → a.ltBound sA.nid ∧ b.ltBound sA.nid := by
    intro a b w hm
    simp only [mapOffsetArcs, b2SolOffsets, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h <;>
      exact ⟨by rw [hnidA]; change _ < _; omega, by rw [hnidA]; change _ < _; omega⟩
  have hWAll := hasWire_linkList_of_disj (st := sA) (allPortsDisj_mapOffsetArcs st.nid b2SolOffsets b2SolOffsets_disj) hltArcs
  have hNode : ∀ (i : Nat) (hi : i < 11), HasNode (linkList sA (mapOffsetArcs st.nid b2SolOffsets)) (st.nid + i) ⟨b2SolKinds[i], []⟩ :=
    fun i hi => (hasNode_linkList _ _ sA _).mpr (hA.2.2.1 i hi)
  have hFrame : FramePres st (linkList sA (mapOffsetArcs st.nid b2SolOffsets)) [] := by
    refine ⟨by rw [nid_linkList, hnidA]; omega,
            fun id c _ hnd => (hasNode_linkList _ _ sA _).mpr (hA.2.2.2.1 id c hnd),
            fun a b w _ _ hw => ?_⟩
    have hnot : ∀ q : PortRef, q.ltBound st.nid → ¬ PortInArcs q (mapOffsetArcs st.nid b2SolOffsets) := by
      intro q hq
      refine not_portInArcs_of_forall (fun a1 b1 w1 hm => ?_)
      simp only [mapOffsetArcs, b2SolOffsets, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h <;>
        exact ⟨portRef_ne_cell_of_lt hq (by omega) _, portRef_ne_cell_of_lt hq (by omega) _⟩
    exact hasWire_linkList_other (hA.2.2.2.2 a b w hw) (hnot a hw.2.1) (hnot b hw.2.2.1)
  refine ⟨rfl, rfl, by rw [nid_linkList]; exact hnidA, by rw [nextTs_linkList]; exact hA.2.1, hFrame,
    ⟨hNode 0 (by decide), hNode 1 (by decide), hNode 2 (by decide), hNode 3 (by decide),
     hNode 4 (by decide), hNode 5 (by decide), hNode 6 (by decide), hNode 7 (by decide),
     hNode 8 (by decide), hNode 9 (by decide), hNode 10 (by decide),
     hWAll _ _ _ (by simp [mapOffsetArcs, b2SolOffsets]),
     hWAll _ _ _ (by simp [mapOffsetArcs, b2SolOffsets]),
     hWAll _ _ _ (by simp [mapOffsetArcs, b2SolOffsets]),
     hWAll _ _ _ (by simp [mapOffsetArcs, b2SolOffsets]),
     hWAll _ _ _ (by simp [mapOffsetArcs, b2SolOffsets]),
     hWAll _ _ _ (by simp [mapOffsetArcs, b2SolOffsets]),
     hWAll _ _ _ (by simp [mapOffsetArcs, b2SolOffsets]),
     hWAll _ _ _ (by simp [mapOffsetArcs, b2SolOffsets]),
     hWAll _ _ _ (by simp [mapOffsetArcs, b2SolOffsets]),
     hWAll _ _ _ (by simp [mapOffsetArcs, b2SolOffsets]),
     hWAll _ _ _ (by simp [mapOffsetArcs, b2SolOffsets]),
     hWAll _ _ _ (by simp [mapOffsetArcs, b2SolOffsets]),
     hWAll _ _ _ (by simp [mapOffsetArcs, b2SolOffsets]),
     hWAll _ _ _ (by simp [mapOffsetArcs, b2SolOffsets]),
     hWAll _ _ _ (by simp [mapOffsetArcs, b2SolOffsets])⟩⟩

/-- Stack of `k` untouched `(B2SolCopy, aConn)` stages sitting above `botP` (connected to the
    lowest `aConn.p1` via wire `botW`), ending at `topP` (connected to the root or next stage).
    Consumed BOTTOM-TO-TOP during Stages `2 .. d`! -/
inductive TowerStack : NetState → Nat → PortRef → Word → PortRef → List Nat → Prop where
  | nil {st : NetState} {p : PortRef} {w : Word} :
      TowerStack st 0 p w p []
  | cons {st : NetState} {k b aConn : Nat} {botP topP : PortRef} {botW : Word} {ids : List Nat}
      (hCopy : B2SolCopy st b)
      (hApp : HasNode st aConn ⟨.app, []⟩)
      (hw0 : HasWire st (.cell aConn 0) (.cell (b + 10) 0) [])
      (hw1 : HasWire st (.cell aConn 1) botP botW)
      (hrest : TowerStack st k (.cell aConn 2) [] topP ids)
      (hDisjCopyApp : aConn ∉ b2SolIds b)
      (hDisjCopyRest : listDisj (b2SolIds b) ids)
      (hAppNotRest : aConn ∉ ids)
      (hBotOut : botP.notIn (aConn :: b2SolIds b ++ ids))
      (hTopOut : topP ≠ .cell aConn 0 ∧ topP ≠ .cell aConn 1 ∧ topP.notIn (b2SolIds b)) :
      TowerStack st (k + 1) botP botW topP (aConn :: b2SolIds b ++ ids)

theorem TowerStack.ids_lt {st : NetState} {k : Nat} {botP topP : PortRef} {botW : Word} {ids : List Nat} :
    TowerStack st k botP botW topP ids → ∀ x ∈ ids, x < st.nid
  | .nil => fun _ h => nomatch h
  | .cons hCopy hApp _ _ hrest _ _ _ _ _ => by
      intro x hx
      simp only [List.mem_cons, List.mem_append] at hx
      rcases hx with (rfl | hc) | hr
      · exact hApp.1
      · simp only [b2SolIds, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hCopy.n0.1
        · exact hCopy.n1.1
        · exact hCopy.n2.1
        · exact hCopy.n3.1
        · exact hCopy.n4.1
        · exact hCopy.n5.1
        · exact hCopy.n6.1
        · exact hCopy.n7.1
        · exact hCopy.n8.1
        · exact hCopy.n9.1
        · exact hCopy.n10.1
      · exact hrest.ids_lt x hr

theorem TowerStack.frame {st st' : NetState} {k : Nat} {botP topP : PortRef} {botW : Word} {ids killed : List Nat} :
    TowerStack st k botP botW topP ids → FramePres st st' killed →
    listDisj ids killed → botP.notIn killed →
    TowerStack st' k botP botW topP ids
  | .nil, _, _, _ => TowerStack.nil
  | .cons (b := b) (aConn := aConn) (ids := idsRest) hCopy hApp hw0 hw1 hrest hDA hDR hAR hBot hTop,
    hF, hdisj, hBotK => by
      have haK : aConn ∉ killed := hdisj aConn (by simp)
      have hcK : listDisj (b2SolIds b) killed := fun z hz => hdisj z (by simp [hz])
      have hrK : listDisj idsRest killed := fun z hz => hdisj z (by simp [hz])
      exact TowerStack.cons (hCopy.frame hF hcK) (hF.2.1 _ _ haK hApp)
        (hF.2.2 _ _ _ (by simp [PortRef.notIn, haK]) (by simp [PortRef.notIn, hcK (b + 10) (by simp [b2SolIds])]) hw0)
        (hF.2.2 _ _ _ (by simp [PortRef.notIn, haK]) hBotK hw1)
        (hrest.frame hF hrK (by simp [PortRef.notIn, haK]))
        hDA hDR hAR hBot hTop

theorem eq_of_singleton_append {α : Type} {x a : α} {u' : List α} (h : [x] = u' ++ [a]) : a = x := by
  have h1 := congrArg List.getLast? h
  simp at h1
  exact h1.symm

theorem eq_of_append_last {α : Type} {xs u' : List α} {x a : α} (h : xs ++ [x] = u' ++ [a]) : a = x := by
  have h1 := congrArg List.getLast? h
  simp at h1
  exact h1.symm

theorem TowerStack.relink_bot {st st' : NetState} {k : Nat} {oldBot newBot topP : PortRef}
    {oldW newW : Word} {ids killed : List Nat} :
    TowerStack st (k + 1) oldBot oldW topP ids → FramePres st st' killed →
    listDisj ids killed →
    (∀ aConn, HasWire st (.cell aConn 1) oldBot oldW → HasWire st' (.cell aConn 1) newBot newW) →
    newBot.notIn ids →
    TowerStack st' (k + 1) newBot newW topP ids
  | .cons (b := b) (aConn := aConn) (ids := idsRest) hCopy hApp hw0 hw1 hrest hDA hDR hAR _ hTop,
    hF, hdisj, hRelink, hNewOut => by
      have haK : aConn ∉ killed := hdisj aConn (by simp)
      have hcK : listDisj (b2SolIds b) killed := fun z hz => hdisj z (by simp [hz])
      have hrK : listDisj idsRest killed := fun z hz => hdisj z (by simp [hz])
      exact TowerStack.cons (hCopy.frame hF hcK) (hF.2.1 _ _ haK hApp)
        (hF.2.2 _ _ _ (by simp [PortRef.notIn, haK]) (by simp [PortRef.notIn, hcK (b + 10) (by simp [b2SolIds])]) hw0)
        (hRelink aConn hw1) (hrest.frame hF hrK (by simp [PortRef.notIn, haK])) hDA hDR hAR hNewOut hTop

/-- Append one `(B2SolCopy, aConn)` stage at the TOP of a `TowerStack` (mirrors `utTowerB2Sol (n + 1)`!). -/
theorem TowerStack.snoc {st : NetState} {k b aConn : Nat} {botP midP : PortRef} {botW : Word} {ids : List Nat} :
    TowerStack st k botP botW midP ids →
    B2SolCopy st b → HasNode st aConn ⟨.app, []⟩ →
    HasWire st (.cell aConn 0) (.cell (b + 10) 0) [] →
    HasWire st (.cell aConn 1) midP (if k = 0 then botW else []) →
    aConn ∉ b2SolIds b → listDisj (b2SolIds b) ids → aConn ∉ ids →
    botP.notIn (aConn :: b2SolIds b) →
    (PortRef.cell aConn 2).notIn ids →
    TowerStack st (k + 1) botP botW (.cell aConn 2) (ids ++ aConn :: b2SolIds b)
  | .nil, hCopy, hApp, hw0, hw1, hDA, _, _, hBotOut, _ => by
      simp only [ite_true] at hw1
      exact TowerStack.cons hCopy hApp hw0 hw1 TowerStack.nil hDA (fun _ _ h => nomatch h) (by simp)
        (by simpa using hBotOut) ⟨cell_ne_port (by decide), cell_ne_port (by decide), by simp [PortRef.notIn, hDA]⟩
  | .cons (k := k') (b := b0) (aConn := a0) (ids := ids0) hCopy0 hApp0 hw0_0 hw1_0 hrest0 hDA0 hDR0 hAR0 hBot0 hTop0,
    hCopy, hApp, hw0, hw1, hDA, hDR, hAR, hBotOut, ha2Out => by
      simp only [Nat.succ_ne_zero, ite_false] at hw1
      have hDRsub : listDisj (b2SolIds b) ids0 := fun z hz hm => hDR z hz (by simp [hm])
      have hARsub : aConn ∉ ids0 := fun hm => hAR (by simp [hm])
      have ha0NotNew : a0 ∉ aConn :: b2SolIds b := by
        intro hm; simp only [List.mem_cons] at hm
        rcases hm with rfl | hc
        · exact hAR (by simp)
        · exact hDR a0 hc (by simp)
      have ha2NotSub : (PortRef.cell aConn 2).notIn ids0 := by
        simp [PortRef.notIn, hARsub]
      have hsub := hrest0.snoc hCopy hApp hw0 (by cases k' <;> simpa using hw1)
        hDA hDRsub hARsub (by simp [PortRef.notIn, ha0NotNew]) ha2NotSub
      have hDisj0New : listDisj (b2SolIds b0) (ids0 ++ aConn :: b2SolIds b) := by
        intro z hz hm
        simp only [List.mem_append, List.mem_cons] at hm
        rcases hm with h1 | rfl | h2
        · exact hDR0 z hz h1
        · exact hAR (by simp [hz])
        · exact hDR z h2 (by simp [hz])
      have ha0NotRest : a0 ∉ ids0 ++ aConn :: b2SolIds b := by
        simp only [List.mem_append, List.mem_cons]
        rintro (h1 | rfl | h2)
        · exact hAR0 h1
        · exact hAR (by simp)
        · exact hDR a0 h2 (by simp)
      have hBotAll : botP.notIn (a0 :: b2SolIds b0 ++ (ids0 ++ aConn :: b2SolIds b)) := by
        cases botP with
        | root => trivial
        | cell id _ =>
          intro hm; simp only [List.mem_cons, List.mem_append] at hm
          rcases hm with (rfl | h1) | (h2 | rfl | h3)
          · exact hBot0 (by simp)
          · exact hBot0 (by simp [h1])
          · exact hBot0 (by simp [h2])
          · exact hBotOut (by simp)
          · exact hBotOut (by simp [h3])
      have ha2Not0 : (PortRef.cell aConn 2) ≠ .cell a0 0 ∧ (PortRef.cell aConn 2) ≠ .cell a0 1 ∧
          (PortRef.cell aConn 2).notIn (b2SolIds b0) :=
        ⟨cell_ne_id (fun h => hAR (by simp [h])), cell_ne_id (fun h => hAR (by simp [h])),
         by simp [PortRef.notIn]; exact fun hm => hAR (by simp [hm])⟩
      simpa [List.append_assoc] using
        TowerStack.cons hCopy0 hApp0 hw0_0 hw1_0 hsub hDA0 hDisj0New ha0NotRest hBotAll ha2Not0

theorem B2SolCopy.link_other {st : NetState} {b : Nat} {x y : PortRef} {w : Word}
    (h : B2SolCopy st b)
    (hx : x.notIn (b2SolIds b) ∨ x = .cell (b + 10) 0)
    (hy : y.notIn (b2SolIds b) ∨ y = .cell (b + 10) 0) :
    B2SolCopy (linkState st x y w) b := by
  have hne : ∀ (k p : Nat), k ≤ 10 → ¬ (k = 10 ∧ p = 0) →
      PortRef.cell (b + k) p ≠ x ∧ PortRef.cell (b + k) p ≠ y := by
    intro k p hk hnot
    have hmem : b + k ∈ b2SolIds b := by
      have h11 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
      rcases h11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [b2SolIds]
    constructor
    · rcases hx with hx | rfl
      · exact (portRef_ne_of_notIn hx hmem p).symm
      · intro heq; have ⟨hid, hp⟩ := PortRef.cell.inj heq; exact hnot ⟨by omega, hp⟩
    · rcases hy with hy | rfl
      · exact (portRef_ne_of_notIn hy hmem p).symm
      · intro heq; have ⟨hid, hp⟩ := PortRef.cell.inj heq; exact hnot ⟨by omega, hp⟩
  have hL : ∀ (k1 p1 k2 p2 : Nat) (ww : Word), k1 ≤ 10 → ¬ (k1 = 10 ∧ p1 = 0) → k2 ≤ 10 → ¬ (k2 = 10 ∧ p2 = 0) →
      HasWire st (.cell (b + k1) p1) (.cell (b + k2) p2) ww →
      HasWire (linkState st x y w) (.cell (b + k1) p1) (.cell (b + k2) p2) ww := fun k1 p1 k2 p2 ww h1 hn1 h2 hn2 hw =>
    hasWire_linkState_other hw (hne k1 p1 h1 hn1).1 (hne k1 p1 h1 hn1).2 (hne k2 p2 h2 hn2).1 (hne k2 p2 h2 hn2).2
  exact ⟨h.n0, h.n1, h.n2, h.n3, h.n4, h.n5, h.n6, h.n7, h.n8, h.n9, h.n10,
         hL 0 1 1 0 _ (by omega) (by omega) (by omega) (by omega) h.w01,
         hL 2 0 0 0 _ (by omega) (by omega) (by omega) (by omega) h.w20,
         hL 3 1 0 2 _ (by omega) (by omega) (by omega) (by omega) h.w31,
         hL 3 2 2 1 _ (by omega) (by omega) (by omega) (by omega) h.w32,
         hL 4 2 2 2 _ (by omega) (by omega) (by omega) (by omega) h.w42,
         hL 4 1 3 0 _ (by omega) (by omega) (by omega) (by omega) h.w41,
         hL 6 1 5 2 _ (by omega) (by omega) (by omega) (by omega) h.w61,
         hL 7 2 6 2 _ (by omega) (by omega) (by omega) (by omega) h.w72,
         hL 7 1 5 1 _ (by omega) (by omega) (by omega) (by omega) h.w71,
         hL 8 0 4 0 _ (by omega) (by omega) (by omega) (by omega) h.w80,
         hL 8 1 7 0 _ (by omega) (by omega) (by omega) (by omega) h.w81,
         hL 9 2 8 2 _ (by omega) (by omega) (by omega) (by omega) h.w92,
         hL 9 1 6 0 _ (by omega) (by omega) (by omega) (by omega) h.w91,
         hL 10 2 9 0 _ (by omega) (by omega) (by omega) (by omega) h.w102,
         hL 10 1 5 0 _ (by omega) (by omega) (by omega) (by omega) h.w101⟩

theorem TowerStack.top_mem_ids {st : NetState} :
    ∀ {k : Nat} {botP topP : PortRef} {botW : Word} {ids : List Nat},
      TowerStack st (k + 1) botP botW topP ids →
      ∃ tid tp, topP = .cell tid tp ∧ tid ∈ ids
  | 0, _, _, _, _, .cons (aConn := aConn) _ _ _ _ .nil _ _ _ _ _ => ⟨aConn, 2, rfl, by simp⟩
  | k' + 1, _, _, _, _, .cons _ _ _ _ hrest _ _ _ _ _ => by
      obtain ⟨tid, tp, hEq, hmem⟩ := hrest.top_mem_ids
      exact ⟨tid, tp, hEq, by simp [hmem]⟩

theorem TowerStack.link_other {st : NetState} {k : Nat} {botP topP x y : PortRef} {botW w : Word} {ids : List Nat} :
    TowerStack st k botP botW topP ids →
    x.notIn ids → x ≠ botP →
    (y.notIn ids ∨ y = topP) → y ≠ botP →
    TowerStack (linkState st x y w) k botP botW topP ids
  | .nil, _, _, _, _ => TowerStack.nil
  | .cons (k := k') (b := b) (aConn := aConn) (ids := idsRest) hCopy hApp hw0 hw1 hrest hDA hDR hAR hBotOut hTopOut,
    hx, hxb, hy, hyb => by
      have hxA : x ≠ .cell aConn 0 ∧ x ≠ .cell aConn 1 :=
        ⟨portRef_ne_of_notIn hx (by simp) 0, portRef_ne_of_notIn hx (by simp) 1⟩
      have hxB : x.notIn (b2SolIds b) := portNotIn_sub hx (fun z hz => by simp [hz])
      have hyA : y ≠ .cell aConn 0 ∧ y ≠ .cell aConn 1 := by
        rcases hy with hy | rfl
        · exact ⟨portRef_ne_of_notIn hy (by simp) 0, portRef_ne_of_notIn hy (by simp) 1⟩
        · exact ⟨hTopOut.1, hTopOut.2.1⟩
      have hyB : y.notIn (b2SolIds b) := by
        rcases hy with hy | rfl
        · exact portNotIn_sub hy (fun z hz => by simp [hz])
        · exact hTopOut.2.2
      have hCopy' : B2SolCopy (linkState st x y w) b :=
        hCopy.link_other (Or.inl hxB) (Or.inl hyB)
      have hw0' : HasWire (linkState st x y w) (.cell aConn 0) (.cell (b + 10) 0) [] :=
        hasWire_linkState_other hw0 hxA.1.symm hyA.1.symm
          (portRef_ne_of_notIn hxB (id := b + 10) (by simp [b2SolIds]) 0).symm
          (portRef_ne_of_notIn hyB (id := b + 10) (by simp [b2SolIds]) 0).symm
      have hw1' : HasWire (linkState st x y w) (.cell aConn 1) botP botW :=
        hasWire_linkState_other hw1 hxA.2.symm hyA.2.symm hxb.symm hyb.symm
      have hxRest : x.notIn idsRest := portNotIn_sub hx (fun z hz => by simp [hz])
      have hxA2 : x ≠ .cell aConn 2 := portRef_ne_of_notIn hx (by simp) 2
      have hrest' : TowerStack (linkState st x y w) k' (.cell aConn 2) [] topP idsRest := by
        cases hrest with
        | nil => exact TowerStack.nil
        | cons hC2 hA2 hw0_2 hw1_2 hR2 hDA2 hDR2 hAR2 hB2 hT2 =>
          have hcons := TowerStack.cons hC2 hA2 hw0_2 hw1_2 hR2 hDA2 hDR2 hAR2 hB2 hT2
          have hTopNeA2 : topP ≠ .cell aConn 2 := by
            obtain ⟨tid, tp, hEq, hmem⟩ := hcons.top_mem_ids
            rw [hEq]
            exact cell_ne_id (fun h => hAR (h ▸ hmem))
          have hyNeA2 : y ≠ .cell aConn 2 :=
            hy.elim (fun h => portRef_ne_of_notIn h (by simp) 2) (fun h => h ▸ hTopNeA2)
          exact hcons.link_other hxRest hxA2
            (hy.elim (fun h => Or.inl (portNotIn_sub h (fun z hz => List.mem_cons_of_mem _ (List.mem_append_right _ hz)))) Or.inr)
            hyNeA2
      exact TowerStack.cons hCopy' hApp hw0' hw1' hrest' hDA hDR hAR hBotOut hTopOut

def PortInRange (p : PortRef) (lo hi : Nat) : Prop :=
  match p with
  | .root => False
  | .cell id _ => lo ≤ id ∧ id < hi

theorem compileDirect_utTowerB2Sol_spec :
    ∀ (n : Nat) (st : NetState),
      ∃ bBot topP st' ids,
        compileDirect (utTowerB2Sol n) st = (.port topP, [], st') ∧
        st'.nid = st.nid + 12 * n + 11 ∧ st'.nextTs = st.nextTs ∧
        FramePres st st' [] ∧
        st.nid ≤ bBot ∧ (∀ x ∈ ids, st.nid ≤ x) ∧
        B2SolCopy st' bBot ∧
        listDisj (b2SolIds bBot) ids ∧
        PortInRange topP st.nid st'.nid ∧
        (topP.notIn (b2SolIds bBot) ∨ topP = .cell (bBot + 10) 0) ∧
        TowerStack st' n (.cell (bBot + 10) 0) [] topP ids
  | 0, st => by
      have h := compileDirect_utB2Sol_spec st
      rcases h1 : compileDirect utB2Sol st with ⟨r, vs, st'⟩
      rw [h1] at h
      rcases h with ⟨rfl, rfl, hnid, hts, hF, hCopy⟩
      exact ⟨st.nid, .cell (st.nid + 10) 0, st', [], h1, by omega, hts, hF,
        Nat.le_refl _, (fun _ h => nomatch h), hCopy, (fun _ _ h => nomatch h),
        ⟨by omega, by omega⟩, Or.inr rfl, TowerStack.nil⟩
  | n + 1, st => by
      have hFn := compileDirect_utB2Sol_spec st
      rcases h1 : compileDirect utB2Sol st with ⟨rF, vf0, st1⟩
      rw [h1] at hFn
      rcases hFn with ⟨rfl, rfl, hnid1, hts1, hF1, hCopyFn⟩
      obtain ⟨bBot, topArg, st2, idsArg, h2, hnid2, hts2, hF2, hbBotGe, hIdsGe,
              hCopyBot2, hDisjBotArg, hTopArgRng, hTopArgBot, hStack2⟩ :=
        compileDirect_utTowerB2Sol_spec n st1
      let aConn := st2.nid
      let st3 := (allocCell st2 .app []).2
      let st4 := linkState st3 (.cell aConn 0) (.cell (st.nid + 10) 0) []
      let st5 := linkState st4 (.cell aConn 1) topArg []
      have hComp : compileDirect (utTowerB2Sol (n + 1)) st = (.port (.cell aConn 2), [], st5) := by
        simp [utTowerB2Sol, compileDirect, h1, h2, filterNotIn, mergeAppVars, st3, st4, st5, aConn, allocCell]
      have hCopyFn2 : B2SolCopy st2 st.nid := hCopyFn.frame hF2 (fun _ _ h => nomatch h)
      have hF3 : FramePres st2 st3 [] :=
        ⟨by simp [st3, allocCell], fun _ _ _ hnd => hasNode_allocCell_other hnd,
         fun _ _ _ _ _ hw => hasWire_allocCell hw⟩
      have hApp3 : HasNode st3 aConn ⟨.app, []⟩ := hasNode_allocCell_self st2 .app []
      have hCopyFn3 : B2SolCopy st3 st.nid := hCopyFn2.frame hF3 (fun _ _ h => nomatch h)
      have hCopyBot3 : B2SolCopy st3 bBot := hCopyBot2.frame hF3 (fun _ _ h => nomatch h)
      have hStack3 : TowerStack st3 n (.cell (bBot + 10) 0) [] topArg idsArg :=
        hStack2.frame hF3 (fun _ _ h => nomatch h) (by simp [PortRef.notIn])
      have haNotFn : aConn ∉ b2SolIds st.nid := by
        intro hm; simp only [b2SolIds, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h | h | h | h | h | h | h <;> omega
      have haNotBot : aConn ∉ b2SolIds bBot := by
        intro hm; have hlt := hCopyBot2.n10.1
        simp only [b2SolIds, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h | h | h | h | h | h | h <;> omega
      have haNotArg : aConn ∉ idsArg := fun hm => by have := hStack2.ids_lt aConn hm; omega
      have hFnDisjBot : listDisj (b2SolIds st.nid) (b2SolIds bBot) := by
        intro z hz hm
        simp only [b2SolIds, List.mem_cons, List.not_mem_nil, or_false] at hz hm
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hm with h | h | h | h | h | h | h | h | h | h | h <;> omega
      have hFnDisjArg : listDisj (b2SolIds st.nid) idsArg := by
        intro z hz hm; have := hIdsGe z hm
        simp only [b2SolIds, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hTopArgNotFn : topArg.notIn (b2SolIds st.nid) := by
        cases topArg with
        | root => exact False.elim hTopArgRng
        | cell tid _ =>
          intro hm; rcases hTopArgRng with ⟨hlo, _⟩
          simp only [b2SolIds, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h | h | h | h | h | h | h | h | h | h <;> omega
      have hTopArgNeA : topArg ≠ .cell aConn 0 ∧ topArg ≠ .cell aConn 1 := by
        cases topArg with
        | root => exact False.elim hTopArgRng
        | cell tid _ =>
          rcases hTopArgRng with ⟨_, hhi⟩
          exact ⟨cell_ne_id (by omega), cell_ne_id (by omega)⟩
      have hFn10NotArg : (PortRef.cell (st.nid + 10) 0).notIn idsArg := by
        simp [PortRef.notIn]; exact hFnDisjArg (st.nid + 10) (by simp [b2SolIds])
      have hFn10NeBot10 : PortRef.cell (st.nid + 10) 0 ≠ .cell (bBot + 10) 0 :=
        cell_ne_id (by omega)
      -- Transfer through st4 and st5:
      have hCopyFn4 : B2SolCopy st4 st.nid :=
        hCopyFn3.link_other (Or.inl (by simp [PortRef.notIn, haNotFn])) (Or.inr rfl)
      have hCopyFn5 : B2SolCopy st5 st.nid :=
        hCopyFn4.link_other (Or.inl (by simp [PortRef.notIn, haNotFn])) (Or.inl hTopArgNotFn)
      have hCopyBot4 : B2SolCopy st4 bBot :=
        hCopyBot3.link_other (Or.inl (by simp [PortRef.notIn, haNotBot]))
          (Or.inl (by simp [PortRef.notIn]; exact hFnDisjBot (st.nid + 10) (by simp [b2SolIds])))
      have hCopyBot5 : B2SolCopy st5 bBot :=
        hCopyBot4.link_other (Or.inl (by simp [PortRef.notIn, haNotBot])) hTopArgBot
      have hStack4 : TowerStack st4 n (.cell (bBot + 10) 0) [] topArg idsArg :=
        hStack3.link_other (by simp [PortRef.notIn, haNotArg])
          (cell_ne_id (by have := hCopyBot2.n10.1; omega))
          (Or.inl hFn10NotArg) hFn10NeBot10
      have hStack5 : TowerStack st5 n (.cell (bBot + 10) 0) [] topArg idsArg := by
        cases hStack4 with
        | nil => exact TowerStack.nil
        | cons hC hA h0 h1 hR hDA hDR hAR hB hT =>
          have hcons := TowerStack.cons hC hA h0 h1 hR hDA hDR hAR hB hT
          have hTopNeBot : topArg ≠ .cell (bBot + 10) 0 := by
            obtain ⟨tid, tp, hEq, hmem⟩ := hcons.top_mem_ids
            rw [hEq]
            exact cell_ne_id (fun h => hDisjBotArg (bBot + 10) (by simp [b2SolIds]) (h ▸ hmem))
          exact hcons.link_other (by simpa [PortRef.notIn] using haNotArg)
            (cell_ne_id (by have := hCopyBot2.n10.1; omega)) (Or.inr rfl) hTopNeBot
      have hApp5 : HasNode st5 aConn ⟨.app, []⟩ := hApp3
      have hw0_4 : HasWire st4 (.cell aConn 0) (.cell (st.nid + 10) 0) [] :=
        hasWire_linkState_self (cell_ne_id (by omega))
          (by change aConn < st2.nid + 1; omega) (by change st.nid + 10 < st2.nid + 1; omega)
      have hw0_5 : HasWire st5 (.cell aConn 0) (.cell (st.nid + 10) 0) [] :=
        hasWire_linkState_other hw0_4 (cell_ne_port (by decide)) hTopArgNeA.1.symm
          (cell_ne_id (by omega)) (portRef_ne_of_notIn hTopArgNotFn (id := st.nid + 10) (by simp [b2SolIds]) 0).symm
      have hw1_5 : HasWire st5 (.cell aConn 1) topArg [] :=
        hasWire_linkState_self hTopArgNeA.2.symm
          (by change aConn < st2.nid + 1; omega)
          (by cases topArg with
              | root => exact False.elim hTopArgRng
              | cell tid _ => change tid < st2.nid + 1; rcases hTopArgRng with ⟨_, hhi⟩; omega)
      have hBotOutNew : (PortRef.cell (bBot + 10) 0).notIn (aConn :: b2SolIds st.nid) := by
        simp only [PortRef.notIn, List.mem_cons]
        rintro (h | h)
        · exact haNotBot (by simp [b2SolIds, h])
        · exact hFnDisjBot (bBot + 10) h (by simp [b2SolIds])
      have hStackFinal : TowerStack st5 (n + 1) (.cell (bBot + 10) 0) [] (.cell aConn 2) (idsArg ++ aConn :: b2SolIds st.nid) :=
        hStack5.snoc hCopyFn5 hApp5 hw0_5 (by cases n <;> exact hw1_5)
          haNotFn hFnDisjArg haNotArg hBotOutNew (by simp [PortRef.notIn, haNotArg])
      have hF123 : FramePres st st3 [] := FramePres.trans (FramePres.trans hF1 hF2) hF3
      have hFAll : FramePres st st5 [] := by
        refine ⟨by change st.nid ≤ st2.nid + 1; omega,
                fun id c _ hnd => hF123.2.1 id c (by simp) hnd,
                fun x y ww hx hy hw => ?_⟩
        have hw3 := hF123.2.2 x y ww hx hy hw
        have hxlt := hw.2.1; have hylt := hw.2.2.1
        have hNotTop : ∀ q : PortRef, q.ltBound st.nid → q ≠ topArg := by
          intro q hq heq
          cases q with
          | root => rw [← heq] at hTopArgRng; exact hTopArgRng
          | cell qid _ =>
            rw [← heq] at hTopArgRng
            simp [PortRef.ltBound] at hq
            simp [PortInRange] at hTopArgRng
            omega
        have hstLeA : st.nid ≤ aConn := by change st.nid ≤ st2.nid; omega
        have hw4 : HasWire st4 x y ww := hasWire_linkState_other hw3
          (portRef_ne_cell_of_lt hxlt hstLeA 0) (portRef_ne_cell_of_lt hxlt (by omega) 0)
          (portRef_ne_cell_of_lt hylt hstLeA 0) (portRef_ne_cell_of_lt hylt (by omega) 0)
        exact hasWire_linkState_other hw4
          (portRef_ne_cell_of_lt hxlt hstLeA 1) (hNotTop x hxlt)
          (portRef_ne_cell_of_lt hylt hstLeA 1) (hNotTop y hylt)
      refine ⟨bBot, .cell aConn 2, st5, idsArg ++ aConn :: b2SolIds st.nid, hComp,
        by change st2.nid + 1 = _; omega, by change st2.nextTs = st.nextTs; rw [hts2, hts1],
        hFAll, by omega,
        fun z hz => by
          simp only [List.mem_append, List.mem_cons] at hz
          rcases hz with h | rfl | h
          · have := hIdsGe z h; omega
          · omega
          · simp only [b2SolIds, List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega,
        hCopyBot5,
        fun z hz hm => by
          simp only [List.mem_append, List.mem_cons] at hm
          rcases hm with h | rfl | h
          · exact hDisjBotArg z hz h
          · exact haNotBot hz
          · exact hFnDisjBot z h hz,
        ⟨by omega, by change aConn < st2.nid + 1; omega⟩,
        Or.inl (by simp [PortRef.notIn, haNotBot]), hStackFinal⟩

/-- Complete initial-state specification of `compileUTerm (utTowerB2Sol n)`:
    `nextTs = 2`, bottom `B2SolCopy`, `TowerStack` of height `n`, and root wire `kRoot.p0 --[]-- topP`! -/
theorem compileUTerm_utTowerB2Sol_spec (n : Nat) :
    let st := compileUTerm (utTowerB2Sol n)
    ∃ bBot topP kRoot ids,
      st.nextTs = 2 ∧
      B2SolCopy st bBot ∧
      TowerStack st n (.cell (bBot + 10) 0) [] topP ids ∧
      HasWire st topP (.cell kRoot 0) [] ∧
      listDisj (b2SolIds bBot) ids ∧
      kRoot ∉ b2SolIds bBot ∧ kRoot ∉ ids := by
  obtain ⟨bBot, topP, st1, ids, hComp, hnid1, hts1, _, _, _, hCopy1, hDisj, hTopRng, hTopBot, hStack1⟩ :=
    compileDirect_utTowerB2Sol_spec n NetState.empty
  let kRoot := st1.nid
  let st2 := (allocCell st1 .nfrcNeg []).2
  let st3 := linkState st2 .root (.cell kRoot 1) []
  let st4 := linkState st3 (.cell kRoot 0) topP []
  have hStEq : compileUTerm (utTowerB2Sol n) = st4 := by
    simp [compileUTerm, hComp, st2, st3, st4, kRoot, allocCell]
  rw [hStEq]
  have hF2 : FramePres st1 st2 [] :=
    ⟨by simp [st2, allocCell], fun _ _ _ h => hasNode_allocCell_other h, fun _ _ _ _ _ h => hasWire_allocCell h⟩
  have hkNotBot : kRoot ∉ b2SolIds bBot := by
    intro hm; have := hCopy1.n10.1
    simp only [b2SolIds, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h | h | h | h | h | h <;> omega
  have hkNotIds : kRoot ∉ ids := fun hm => by have := hStack1.ids_lt kRoot hm; omega
  have hCopy2 : B2SolCopy st2 bBot := hCopy1.frame hF2 (fun _ _ h => nomatch h)
  have hCopy3 : B2SolCopy st3 bBot :=
    hCopy2.link_other (Or.inl trivial) (Or.inl (by simp [PortRef.notIn, hkNotBot]))
  have hCopy4 : B2SolCopy st4 bBot :=
    hCopy3.link_other (Or.inl (by simp [PortRef.notIn, hkNotBot])) hTopBot
  have hStack2 : TowerStack st2 n (.cell (bBot + 10) 0) [] topP ids :=
    hStack1.frame hF2 (fun _ _ h => nomatch h) (by simp [PortRef.notIn])
  have hStack3 : TowerStack st3 n (.cell (bBot + 10) 0) [] topP ids :=
    hStack2.link_other trivial (by intro h; cases h)
      (Or.inl (by simp [PortRef.notIn, hkNotIds])) (cell_ne_id (by have := hCopy1.n10.1; omega))
  have hStack4 : TowerStack st4 n (.cell (bBot + 10) 0) [] topP ids := by
    cases hStack3 with
    | nil => exact TowerStack.nil
    | cons hC hA h0 h1 hR hDA hDR hAR hB hT =>
      have hcons := TowerStack.cons hC hA h0 h1 hR hDA hDR hAR hB hT
      have hTopNeBot : topP ≠ .cell (bBot + 10) 0 := by
        obtain ⟨tid, tp, hEq, hmem⟩ := hcons.top_mem_ids
        rw [hEq]
        exact cell_ne_id (fun h => hDisj (bBot + 10) (by simp [b2SolIds]) (h ▸ hmem))
      exact hcons.link_other (by simpa [PortRef.notIn] using hkNotIds)
        (cell_ne_id (by have := hCopy1.n10.1; omega)) (Or.inr rfl) hTopNeBot
  have hTopNeK : topP ≠ .cell kRoot 0 := by
    cases topP with
    | root => exact False.elim hTopRng
    | cell tid _ => exact cell_ne_id (by rcases hTopRng with ⟨_, hhi⟩; omega)
  have hwTopK : HasWire st4 topP (.cell kRoot 0) [] :=
    (hasWire_linkState_self hTopNeK.symm
      (by change kRoot < st1.nid + 1; omega)
      (by cases topP with
          | root => exact False.elim hTopRng
          | cell tid _ => change tid < st1.nid + 1; rcases hTopRng with ⟨_, hhi⟩; omega)).symm
  exact ⟨bBot, topP, kRoot, ids, by change st1.nextTs = 2; exact hts1,
    hCopy4, hStack4, hwTopK, hDisj, hkNotBot, hkNotIds⟩

-- ----------------------------------------------------------------------------
-- 4D. INTERNAL 4-STEP `B2_sol` REDUCTION & 6-STEP STAGE ATTACHMENT MACROS
-- ----------------------------------------------------------------------------

/-- 4-step internal reduction of one `B2SolCopy st b` (`2 beta` + `1 soliton_dup_lam_weighted`),
    advancing `nextTs: p → p + 3` (`q = p + 1, r = p + 2`) with 0 COMM words! -/
theorem reduce_B2Sol_internal {st : NetState} {b : Nat}
    (hp : 2 ≤ st.nextTs) (hCopy : B2SolCopy st b) :
    let p := st.nextTs
    let q := p + 1
    let r := p + 2
    ∃ st' l7 f0 e0 f1 e1,
      NetSteps st 4 [] st' ∧ st'.nextTs = p + 3 ∧
      FramePres st st' [b, b + 1, b + 2, b + 3, b + 4, b + 7, b + 8] ∧
      st.nid ≤ l7 ∧ st.nid ≤ f0 ∧ st.nid ≤ e0 ∧ st.nid ≤ f1 ∧ st.nid ≤ e1 ∧
      l7 ≠ f0 ∧ l7 ≠ e0 ∧ l7 ≠ f1 ∧ l7 ≠ e1 ∧ f0 ≠ e0 ∧ f0 ≠ f1 ∧ f0 ≠ e1 ∧ e0 ≠ f1 ∧ e0 ≠ e1 ∧ f1 ≠ e1 ∧
      HasNode st' (b + 5) ⟨.app, []⟩ ∧
      HasNode st' (b + 6) ⟨.app, []⟩ ∧
      HasNode st' (b + 9) ⟨.lam, []⟩ ∧
      HasNode st' (b + 10) ⟨.lam, []⟩ ∧
      HasNode st' l7 ⟨.lam, []⟩ ∧
      HasWire st' (.cell (b + 10) 1) (.cell (b + 5) 0) [.neg 1, .neg 1] ∧
      HasWire st' (.cell (b + 10) 2) (.cell (b + 9) 0) [] ∧
      HasWire st' (.cell (b + 9) 1) (.cell (b + 6) 0) [.neg 1] ∧
      HasWire st' (.cell (b + 9) 2) (.cell l7 0) [.neg q, .neg p, .pos 1, .pos q] ∧
      HasWire st' (.cell (b + 6) 1) (.cell (b + 5) 2) [] ∧
      BeadP st' f0 e0 [.pos q, .neg r] (.cell l7 1) (.cell (b + 5) 1) [] ∧
      BeadN st' f1 e1 [.pos q, .neg r] (.cell l7 2) (.cell (b + 6) 2) [] := by
  let p := st.nextTs
  let q := p + 1
  let r := p + 2
  -- Step 1: beta (b + 0) (b + 2), ts = p:
  obtain ⟨s1, hstep1, hs1_ts, hF1, hw1_1, hw1_2⟩ :=
    beta_macro (by omega : b ≠ b + 2) hCopy.n0 hCopy.n2 hCopy.w20.symm
      hCopy.w01 hCopy.w31.symm hCopy.w32.symm hCopy.w42.symm
      (by simp [PortRef.notIn]) (by simp [PortRef.notIn])
      (by simp [PortRef.notIn]) (by simp [PortRef.notIn])
  have hw1_1' : HasWire s1 (.cell (b + 3) 2) (.cell (b + 1) 0) [.neg p] := by
    simpa [invWord, SignedLetter.inv, catWord_nil_left, catWord_nil_right] using hw1_1.symm
  have hw1_2' : HasWire s1 (.cell (b + 4) 2) (.cell (b + 3) 1) [.neg p, .pos 1] := by
    have hcat : catWord [.neg 1] [.pos p] = [.neg 1, .pos p] :=
      (catWord_append_of_reduced (u := [.neg 1]) (v := [.pos p]) trivial trivial
        (fun a b' u' v' hu hv => by
          have ha : a = .neg 1 := eq_of_singleton_append hu
          have hb : b' = .pos p := by cases hv; rfl
          subst ha; subst hb; intro heq; simp [SignedLetter.inv] at heq; omega)).1
    have hw1_2s : HasWire s1 (.cell (b + 3) 1) (.cell (b + 4) 2) (catWord [.neg 1] [.pos p]) := by
      simpa [invWord, SignedLetter.inv, catWord_nil_right] using hw1_2
    rw [hcat] at hw1_2s
    simpa [invWord, SignedLetter.inv] using hw1_2s.symm
  -- Step 2: beta (b + 4) (b + 8), ts = q (= p + 1):
  have hn4_1 : HasNode s1 (b + 4) ⟨.lam, []⟩ := hF1.2.1 _ _ (by simp) hCopy.n4
  have hn8_1 : HasNode s1 (b + 8) ⟨.app, []⟩ := hF1.2.1 _ _ (by simp) hCopy.n8
  have hw80_1 : HasWire s1 (.cell (b + 4) 0) (.cell (b + 8) 0) [] :=
    (hF1.2.2 _ _ _ (by simp [PortRef.notIn]) (by simp [PortRef.notIn]) hCopy.w80).symm
  have hw41_1 : HasWire s1 (.cell (b + 4) 1) (.cell (b + 3) 0) [] :=
    hF1.2.2 _ _ _ (by simp [PortRef.notIn]) (by simp [PortRef.notIn]) hCopy.w41
  have hw81_1 : HasWire s1 (.cell (b + 8) 1) (.cell (b + 7) 0) [] :=
    hF1.2.2 _ _ _ (by simp [PortRef.notIn]) (by simp [PortRef.notIn]) hCopy.w81
  have hw92_1 : HasWire s1 (.cell (b + 8) 2) (.cell (b + 9) 2) [] :=
    (hF1.2.2 _ _ _ (by simp [PortRef.notIn]) (by simp [PortRef.notIn]) hCopy.w92).symm
  obtain ⟨s2, hstep2, hs2_ts, hF2, hw2_1, hw2_2⟩ :=
    beta_macro (by omega : b + 4 ≠ b + 8) hn4_1 hn8_1 hw80_1 hw41_1 hw1_2' hw81_1 hw92_1
      (by simp [PortRef.notIn]) (by simp [PortRef.notIn])
      (by simp [PortRef.notIn]) (by simp [PortRef.notIn])
  have hw2_1' : HasWire s2 (.cell (b + 7) 0) (.cell (b + 3) 0) [.neg q] := by
    rw [hs1_ts] at hw2_1
    simpa [invWord, SignedLetter.inv, catWord_nil_left, catWord_nil_right] using hw2_1.symm
  have hw2_2' : HasWire s2 (.cell (b + 3) 1) (.cell (b + 9) 2) [.neg 1, .pos p, .pos q] := by
    have hcat : catWord (invWord [.neg p, .pos 1]) (catWord (catWord [.pos s1.nextTs] []) []) = [.neg 1, .pos p, .pos q] := by
      rw [hs1_ts]
      have hr1 : IsReduced [.neg 1, .pos p] := by simp [IsReduced, SignedLetter.inv]; omega
      have h1 := catWord_append_of_reduced (u := [.neg 1, .pos p]) (v := [.pos q]) hr1 trivial
        (fun a b' u' v' hu hv => by
          have ha : a = .pos p := eq_of_append_last (show [.neg 1] ++ [.pos p] = u' ++ [a] from hu)
          have hb : b' = .pos q := by cases hv; rfl
          subst ha; subst hb; intro heq; cases heq)
      simpa [invWord, SignedLetter.inv, catWord_nil_right] using h1.1
    rwa [hcat] at hw2_2
  -- Step 3: soliton_dup_lam_weighted (b + 7) (b + 3) (b + 1), ts = r (= p + 2):
  have hF12 : FramePres st s2 [b, b + 2, b + 4, b + 8] := FramePres.trans hF1 hF2
  have hn7_2 : HasNode s2 (b + 7) ⟨.lam, []⟩ := hF12.2.1 _ _ (by simp) hCopy.n7
  have hn3_2 : HasNode s2 (b + 3) ⟨.dupNeg, []⟩ := hF12.2.1 _ _ (by simp) hCopy.n3
  have hn1_2 : HasNode s2 (b + 1) ⟨.eraNeg, []⟩ := hF12.2.1 _ _ (by simp) hCopy.n1
  have hw71_2 : HasWire s2 (.cell (b + 7) 1) (.cell (b + 5) 1) [] :=
    hF12.2.2 _ _ _ (by simp [PortRef.notIn]) (by simp [PortRef.notIn]) hCopy.w71
  have hw72_2 : HasWire s2 (.cell (b + 7) 2) (.cell (b + 6) 2) [] :=
    hF12.2.2 _ _ _ (by simp [PortRef.notIn]) (by simp [PortRef.notIn]) hCopy.w72
  have hw32_2 : HasWire s2 (.cell (b + 3) 2) (.cell (b + 1) 0) [.neg p] :=
    hF2.2.2 _ _ _ (by simp [PortRef.notIn]) (by simp [PortRef.notIn]) hw1_1'
  obtain ⟨s3, l7, f0, e0, f1, e1, htr3, hs3_ts, hF3, hl7, hf0, he0, hf1, he1,
          h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hnl7, hwl7_9, hBP, hBN⟩ :=
    soliton_dup_lam_weighted (by omega : b + 7 ≠ b + 3) (by omega : b + 7 ≠ b + 1) (by omega : b + 3 ≠ b + 1)
      hn7_2 hn3_2 hn1_2 hw2_1' hw71_2 hw72_2 hw2_2' hw32_2
      (by simp [PortRef.notIn]) (by simp [PortRef.notIn]) (by simp [PortRef.notIn])
  have hvW : catWord (catWord [] (invWord [.neg q])) [.neg s2.nextTs] = [.pos q, .neg r] := by
    rw [hs2_ts, hs1_ts]
    have hcat := catWord_append_of_reduced (u := [.pos q]) (v := [.neg r]) trivial trivial
      (fun a b' u' v' hu hv => by
        have ha : a = .pos q := eq_of_singleton_append hu
        have hb : b' = .neg r := by cases hv; rfl
        subst ha; subst hb; intro heq; simp [SignedLetter.inv] at heq; omega)
    simpa [invWord, SignedLetter.inv, catWord_nil_left] using hcat.1
  have hwl7_9' : HasWire s3 (.cell (b + 9) 2) (.cell l7 0) [.neg q, .neg p, .pos 1, .pos q] := by
    have hcat : catWord [.neg q] [.neg 1, .pos p, .pos q] = [.neg q, .neg 1, .pos p, .pos q] := by
      have hr2 : IsReduced [.neg 1, .pos p, .pos q] := by simp [IsReduced, SignedLetter.inv]; omega
      exact (catWord_append_of_reduced (u := [.neg q]) (v := [.neg 1, .pos p, .pos q]) trivial hr2
        (fun a b' u' v' hu hv => by
          have ha : a = .neg q := eq_of_singleton_append hu
          have hb : b' = .neg 1 := by cases hv; rfl
          subst ha; subst hb; intro heq; cases heq)).1
    rw [hcat] at hwl7_9
    simpa [invWord, SignedLetter.inv] using hwl7_9.symm
  have hFAll : FramePres st s3 [b, b + 1, b + 2, b + 3, b + 4, b + 7, b + 8] :=
    FramePres.weaken (FramePres.trans hF12 hF3) (fun x hx => by
      simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  rw [hvW] at hBP hBN
  have hs2_ge_st : st.nid ≤ s2.nid := hF12.1
  refine ⟨s3, l7, f0, e0, f1, e1,
    by simpa using NetSteps.trans hstep1 (NetSteps.trans hstep2 htr3), by rw [hs3_ts, hs2_ts, hs1_ts],
    hFAll, by omega, by omega, by omega, by omega, by omega,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    hFAll.2.1 _ _ (by simp) hCopy.n5,
    hFAll.2.1 _ _ (by simp) hCopy.n6,
    hFAll.2.1 _ _ (by simp) hCopy.n9,
    hFAll.2.1 _ _ (by simp) hCopy.n10,
    hnl7,
    hFAll.2.2 _ _ _ (by simp [PortRef.notIn]) (by simp [PortRef.notIn]) hCopy.w101,
    hFAll.2.2 _ _ _ (by simp [PortRef.notIn]) (by simp [PortRef.notIn]) hCopy.w102,
    hFAll.2.2 _ _ _ (by simp [PortRef.notIn]) (by simp [PortRef.notIn]) hCopy.w91,
    hwl7_9',
    hFAll.2.2 _ _ _ (by simp [PortRef.notIn]) (by simp [PortRef.notIn]) hCopy.w61,
    hBP, hBN⟩

/-- Stage 2 attachment (`6 NetStep`s, `nextTs: 2 → 7`, 0 COMM words):
    attaches the bottom-most stage `(copy_2, aConn_2)` to `copy_1.L10`, creating the initial
    Target Rung `A6_2.p2 --[ BeadN([3,-4]) ]-- L7_2.p2`, `topL = copy_2.L9`, and spines `[A6_2], [L7_2]`! -/
theorem attach_B2Sol_base {st : NetState} {bBot b aConn : Nat} {nextOut : PortRef}
    (hts : st.nextTs = 2)
    (hBot : B2SolCopy st bBot) (hCopy : B2SolCopy st b)
    (hApp : HasNode st aConn ⟨.app, []⟩)
    (hw0 : HasWire st (.cell aConn 0) (.cell (b + 10) 0) [])
    (hw1 : HasWire st (.cell aConn 1) (.cell (bBot + 10) 0) [])
    (hw2 : HasWire st (.cell aConn 2) nextOut [])
    (hDisjBotCopy : listDisj (b2SolIds bBot) (b2SolIds b))
    (haNotBot : aConn ∉ b2SolIds bBot) (haNotCopy : aConn ∉ b2SolIds b)
    (hNextOut : nextOut.notIn (aConn :: b2SolIds b ++ b2SolIds bBot)) :
    ∃ st' l7 f0 e0 f1 e1 wA6Below,
      NetSteps st 6 [] st' ∧ st'.nextTs = 7 ∧
      FramePres st st' (aConn :: (bBot + 10) :: [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 7, b + 8, b + 10]) ∧
      st.nid ≤ l7 ∧ st.nid ≤ f0 ∧ st.nid ≤ e0 ∧ st.nid ≤ f1 ∧ st.nid ≤ e1 ∧
      l7 ≠ f0 ∧ l7 ≠ e0 ∧ l7 ≠ f1 ∧ l7 ≠ e1 ∧ f0 ≠ e0 ∧ f0 ≠ f1 ∧ f0 ≠ e1 ∧ e0 ≠ f1 ∧ e0 ≠ e1 ∧ f1 ≠ e1 ∧
      HasNode st' (b + 9) ⟨.lam, []⟩ ∧
      HasWire st' (.cell (b + 9) 0) nextOut [.pos 5] ∧
      HasWire st' (.cell (b + 9) 1) (.cell (b + 6) 0) [.neg 1] ∧
      HasWire st' (.cell (b + 9) 2) (.cell l7 0) [.neg 3, .neg 2, .pos 1, .pos 3] ∧
      HasNode st' (b + 6) ⟨.app, []⟩ ∧
      HasWire st' (.cell (b + 6) 1) (.cell (bBot + 9) 0) wA6Below ∧
      HasNode st' l7 ⟨.lam, []⟩ ∧
      HasWire st' (.cell l7 1) (.cell f0 1) [] ∧
      BeadN st' f1 e1 [.pos 3, .neg 4] (.cell l7 2) (.cell (b + 6) 2) [] := by
  have hk_ne : ∀ (k1 k2 : Nat), k1 ≤ 10 → k2 ≤ 10 → bBot + k1 ≠ b + k2 := fun k1 k2 h1 h2 heq => by
    have hm1 : bBot + k1 ∈ b2SolIds bBot := by
      have : k1 = 0 ∨ k1 = 1 ∨ k1 = 2 ∨ k1 = 3 ∨ k1 = 4 ∨ k1 = 5 ∨ k1 = 6 ∨ k1 = 7 ∨ k1 = 8 ∨ k1 = 9 ∨ k1 = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [b2SolIds]
    have hm2 : b + k2 ∈ b2SolIds b := by
      have : k2 = 0 ∨ k2 = 1 ∨ k2 = 2 ∨ k2 = 3 ∨ k2 = 4 ∨ k2 = 5 ∨ k2 = 6 ∨ k2 = 7 ∨ k2 = 8 ∨ k2 = 9 ∨ k2 = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [b2SolIds]
    exact hDisjBotCopy (bBot + k1) hm1 (heq ▸ hm2)
  have ha_ne_b : ∀ k, k ≤ 10 → aConn ≠ b + k := fun k hk heq => haNotCopy (by
    rw [heq]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [b2SolIds])
  have ha_ne_bot : ∀ k, k ≤ 10 → aConn ≠ bBot + k := fun k hk heq => haNotBot (by
    rw [heq]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [b2SolIds])
  obtain ⟨s1, l7, f0, e0, f1, e1, htr1, hs1_ts, hF1, hl7, hf0, he0, hf1, he1,
          h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
          hn5, hn6, hn9, hn10, hnl7, hw101, hw102, hw91, hw92, hw61, hBP, hBN⟩ :=
    reduce_B2Sol_internal (by omega) hCopy
  rw [hts] at hs1_ts hw92 hBP hBN
  have hk1NotA : aConn ∉ [b, b + 1, b + 2, b + 3, b + 4, b + 7, b + 8] := by
    simp; exact ⟨ha_ne_b 0 (by omega), ha_ne_b 1 (by omega), ha_ne_b 2 (by omega), ha_ne_b 3 (by omega),
                 ha_ne_b 4 (by omega), ha_ne_b 7 (by omega), ha_ne_b 8 (by omega)⟩
  have hk1NotBot : ∀ k, k ≤ 10 → bBot + k ∉ [b, b + 1, b + 2, b + 3, b + 4, b + 7, b + 8] := fun k hk => by
    simp; exact ⟨hk_ne k 0 hk (by omega), hk_ne k 1 hk (by omega), hk_ne k 2 hk (by omega), hk_ne k 3 hk (by omega),
                 hk_ne k 4 hk (by omega), hk_ne k 7 hk (by omega), hk_ne k 8 hk (by omega)⟩
  have hk1NotNext : nextOut.notIn [b, b + 1, b + 2, b + 3, b + 4, b + 7, b + 8] :=
    portNotIn_sub hNextOut (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [b2SolIds])
  have hApp1 : HasNode s1 aConn ⟨.app, []⟩ := hF1.2.1 _ _ hk1NotA hApp
  have hw0_1 : HasWire s1 (.cell (b + 10) 0) (.cell aConn 0) [] :=
    (hF1.2.2 _ _ _ (by simp [PortRef.notIn, hk1NotA]) (by simp [PortRef.notIn]) hw0).symm
  have hw1_1 : HasWire s1 (.cell aConn 1) (.cell (bBot + 10) 0) [] :=
    hF1.2.2 _ _ _ (by simp [PortRef.notIn, hk1NotA]) (by simp [PortRef.notIn, hk1NotBot 10 (by omega)]) hw1
  have hw2_1 : HasWire s1 (.cell aConn 2) nextOut [] :=
    hF1.2.2 _ _ _ (by simp [PortRef.notIn, hk1NotA]) hk1NotNext hw2
  -- Step 5: beta (b + 10) aConn, ts = 5:
  obtain ⟨s2, hstep2, hs2_ts, hF2, hw2_A5_bot10, hw2_L9_next⟩ :=
    beta_macro (ha_ne_b 10 (by omega)).symm hn10 hApp1 hw0_1 hw101 hw102 hw1_1 hw2_1
      (by simp [PortRef.notIn, (ha_ne_b 5 (by omega)).symm])
      (by simp [PortRef.notIn, (ha_ne_b 9 (by omega)).symm])
      (by intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h
          · exact hk_ne 10 10 (by omega) (by omega) h
          · exact ha_ne_bot 10 (by omega) h.symm)
      (portNotIn_sub hNextOut (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> simp [b2SolIds]))
  rw [hs1_ts] at hs2_ts hw2_A5_bot10 hw2_L9_next
  have hw2_L9_next' : HasWire s2 (.cell (b + 9) 0) nextOut [.pos 5] := by
    simpa [invWord, catWord_nil_left, catWord_nil_right] using hw2_L9_next
  -- Step 6: beta (bBot + 10) (b + 5), ts = 6:
  have hF12 : FramePres st s2 (aConn :: [b, b + 1, b + 2, b + 3, b + 4, b + 7, b + 8, b + 10]) :=
    FramePres.weaken (FramePres.trans hF1 hF2) (fun x hx => by
      simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have hNotK12_bot : ∀ k, k ≤ 10 → bBot + k ∉ aConn :: [b, b + 1, b + 2, b + 3, b + 4, b + 7, b + 8, b + 10] := fun k hk => by
    simp; exact ⟨(ha_ne_bot k hk).symm, hk_ne k 0 hk (by omega), hk_ne k 1 hk (by omega), hk_ne k 2 hk (by omega),
                 hk_ne k 3 hk (by omega), hk_ne k 4 hk (by omega), hk_ne k 7 hk (by omega), hk_ne k 8 hk (by omega), hk_ne k 10 hk (by omega)⟩
  have hnBot10_2 : HasNode s2 (bBot + 10) ⟨.lam, []⟩ := hF12.2.1 _ _ (hNotK12_bot 10 (by omega)) hBot.n10
  have hn5_2 : HasNode s2 (b + 5) ⟨.app, []⟩ := hF2.2.1 _ _ (by simp [(ha_ne_b 5 (by omega)).symm]) hn5
  have hwBot10_1 : HasWire s2 (.cell (bBot + 10) 1) (.cell (bBot + 5) 0) [.neg 1, .neg 1] :=
    hF12.2.2 _ _ _ (by simp [PortRef.notIn, hNotK12_bot 10 (by omega)]) (by simp [PortRef.notIn, hNotK12_bot 5 (by omega)]) hBot.w101
  have hwBot10_2 : HasWire s2 (.cell (bBot + 10) 2) (.cell (bBot + 9) 0) [] :=
    hF12.2.2 _ _ _ (by simp [PortRef.notIn, hNotK12_bot 10 (by omega)]) (by simp [PortRef.notIn, hNotK12_bot 9 (by omega)]) hBot.w102
  have hf0_ne_b10 : f0 ≠ b + 10 := by have := hCopy.n10.1; omega
  have hf0_ne_a : f0 ≠ aConn := by have := hApp.1; omega
  have hw51_2 : HasWire s2 (.cell (b + 5) 1) (.cell f0 0) [] :=
    (hF2.2.2 _ _ _ (by simp [PortRef.notIn, hf0_ne_b10, hf0_ne_a]) (by simp [PortRef.notIn, (ha_ne_b 5 (by omega)).symm]) hBP.h0).symm
  have hw52_2 : HasWire s2 (.cell (b + 5) 2) (.cell (b + 6) 1) [] :=
    (hF2.2.2 _ _ _ (by simp [PortRef.notIn, (ha_ne_b 6 (by omega)).symm]) (by simp [PortRef.notIn, (ha_ne_b 5 (by omega)).symm]) hw61).symm
  have hf0_ne_bot10 : f0 ≠ bBot + 10 := by have := hBot.n10.1; omega
  have hf0_ne_b5 : f0 ≠ b + 5 := by have := hCopy.n5.1; omega
  obtain ⟨s3, hstep3, hs3_ts, hF3, _, hw3_bot9_A6⟩ :=
    beta_macro (hk_ne 10 5 (by omega) (by omega)) hnBot10_2 hn5_2 hw2_A5_bot10.symm
      hwBot10_1 hwBot10_2 hw51_2 hw52_2
      (by intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h
          · omega
          · exact hk_ne 5 5 (by omega) (by omega) h)
      (by intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h
          · omega
          · exact hk_ne 9 5 (by omega) (by omega) h)
      (by simp [PortRef.notIn, hf0_ne_bot10, hf0_ne_b5])
      (by intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h
          · exact hk_ne 10 6 (by omega) (by omega) h.symm
          · omega)
  have hF23 : FramePres s1 s3 [b + 10, aConn, bBot + 10, b + 5] := FramePres.trans hF2 hF3
  have hFAll : FramePres st s3 (aConn :: (bBot + 10) :: [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 7, b + 8, b + 10]) :=
    FramePres.weaken (FramePres.trans hF1 hF23) (fun x hx => by
      simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have hFreshNot : ∀ x, st.nid ≤ x → x ∉ [b + 10, aConn, bBot + 10, b + 5] := fun x hx => by
    have h1 := hCopy.n10.1; have h2 := hApp.1; have h3 := hBot.n10.1; have h4 := hCopy.n5.1
    simp; omega
  have hNotF23_b6 : b + 6 ∉ [b + 10, aConn, bBot + 10, b + 5] := by
    intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h
    · omega
    · exact ha_ne_b 6 (by omega) h.symm
    · exact hk_ne 10 6 (by omega) (by omega) h.symm
    · omega
  have hNotF23_b9 : b + 9 ∉ [b + 10, aConn, bBot + 10, b + 5] := by
    intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h
    · omega
    · exact ha_ne_b 9 (by omega) h.symm
    · exact hk_ne 10 9 (by omega) (by omega) h.symm
    · omega
  have hNotF3_next : nextOut.notIn [bBot + 10, b + 5] :=
    portNotIn_sub hNextOut (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> simp [b2SolIds])
  refine ⟨s3, l7, f0, e0, f1, e1, _,
    by simpa using NetSteps.trans htr1 (NetSteps.trans hstep2 hstep3),
    by rw [hs3_ts, hs2_ts], hFAll, hl7, hf0, he0, hf1, he1,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    hF23.2.1 _ _ hNotF23_b9 hn9,
    hF3.2.2 _ _ _ (by intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                      rcases hm with h | h
                      · exact hk_ne 10 9 (by omega) (by omega) h.symm
                      · omega) hNotF3_next hw2_L9_next',
    hF23.2.2 _ _ _ (by simp [PortRef.notIn, hNotF23_b9]) (by simp [PortRef.notIn, hNotF23_b6]) hw91,
    hF23.2.2 _ _ _ (by simp [PortRef.notIn, hNotF23_b9]) (by simp [PortRef.notIn, hFreshNot l7 hl7]) hw92,
    hF23.2.1 _ _ hNotF23_b6 hn6,
    hw3_bot9_A6.symm,
    hF23.2.1 _ _ (hFreshNot l7 hl7) hnl7,
    (hF23.2.2 _ _ _ (by simp [PortRef.notIn, hFreshNot f0 hf0]) (by simp [PortRef.notIn, hFreshNot l7 hl7]) hBP.h1).symm,
    ⟨h10, hF23.2.1 _ _ (hFreshNot f1 hf1) hBN.hN, hF23.2.1 _ _ (hFreshNot e1 he1) hBN.hE,
      hF23.2.2 _ _ _ (by simp [PortRef.notIn, hFreshNot f1 hf1]) (by simp [PortRef.notIn, hFreshNot e1 he1]) hBN.h2,
      hF23.2.2 _ _ _ (by simp [PortRef.notIn, hFreshNot f1 hf1]) (by simp [PortRef.notIn, hFreshNot l7 hl7]) hBN.h1,
      hF23.2.2 _ _ _ (by simp [PortRef.notIn, hFreshNot f1 hf1]) (by simp [PortRef.notIn, hNotF23_b6]) hBN.h0⟩⟩

/-- Stage `s ≥ 3` attachment (`6 NetStep`s, `nextTs: p → p + 5`, 0 COMM words):
    attaches `(copy_s, aConn_s)` to `oldTopL`, injecting `BeadP([q, -r])` into `oldSL0` across
    `lBlk uPrev u v`, wiring `A6_s.p1` to `oldSR0` across `aBlk uPrev pPrev qPrev u v`,
    and updating `topL := copy_s.L9`! -/
theorem attach_B2Sol_step {st : NetState} {b aConn oldTopL : Nat} {oldSL0 oldSR0 nextOut : PortRef}
    {pPrev qPrev uPrev : Nat}
    (hPrev : 2 ≤ pPrev ∧ qPrev = pPrev + 1 ∧ qPrev < uPrev ∧ uPrev < st.nextTs)
    (hCopy : B2SolCopy st b)
    (hApp : HasNode st aConn ⟨.app, []⟩)
    (hw0 : HasWire st (.cell aConn 0) (.cell (b + 10) 0) [])
    (hw1 : HasWire st (.cell aConn 1) (.cell oldTopL 0) [.neg uPrev])
    (hw2 : HasWire st (.cell aConn 2) nextOut [])
    (hOldTop : HasNode st oldTopL ⟨.lam, []⟩)
    (hOldL : HasWire st (.cell oldTopL 1) oldSL0 [.neg 1])
    (hOldR : HasWire st (.cell oldTopL 2) oldSR0 [.neg qPrev, .neg pPrev, .pos 1, .pos qPrev])
    (haNotCopy : aConn ∉ b2SolIds b)
    (hTopNotCopy : oldTopL ∉ aConn :: b2SolIds b)
    (hSLOut : oldSL0.notIn (oldTopL :: aConn :: b2SolIds b))
    (hSROut : oldSR0.notIn (oldTopL :: aConn :: b2SolIds b))
    (hNextOut : nextOut.notIn (oldTopL :: aConn :: b2SolIds b)) :
    let p := st.nextTs
    let q := p + 1
    let r := p + 2
    let u := p + 3
    let v := p + 4
    ∃ st' l7 f0 e0 f1 e1,
      NetSteps st 6 [] st' ∧ st'.nextTs = p + 5 ∧
      FramePres st st' (oldTopL :: aConn :: [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 7, b + 8, b + 10]) ∧
      st.nid ≤ l7 ∧ st.nid ≤ f0 ∧ st.nid ≤ e0 ∧ st.nid ≤ f1 ∧ st.nid ≤ e1 ∧
      l7 ≠ f0 ∧ l7 ≠ e0 ∧ l7 ≠ f1 ∧ l7 ≠ e1 ∧ f0 ≠ e0 ∧ f0 ≠ f1 ∧ f0 ≠ e1 ∧ e0 ≠ f1 ∧ e0 ≠ e1 ∧ f1 ≠ e1 ∧
      HasNode st' (b + 9) ⟨.lam, []⟩ ∧
      HasWire st' (.cell (b + 9) 0) nextOut [.pos u] ∧
      HasWire st' (.cell (b + 9) 1) (.cell (b + 6) 0) [.neg 1] ∧
      HasWire st' (.cell (b + 9) 2) (.cell l7 0) [.neg q, .neg p, .pos 1, .pos q] ∧
      HasNode st' (b + 6) ⟨.app, []⟩ ∧
      HasWire st' (.cell (b + 6) 1) oldSR0 (aBlk uPrev pPrev qPrev u v) ∧
      HasNode st' l7 ⟨.lam, []⟩ ∧
      BeadP st' f0 e0 [.pos q, .neg r] (.cell l7 1) oldSL0 (lBlk uPrev u v) ∧
      BeadN st' f1 e1 [.pos q, .neg r] (.cell l7 2) (.cell (b + 6) 2) [] := by
  let p := st.nextTs
  let q := p + 1
  let r := p + 2
  let u := p + 3
  let v := p + 4
  have hp2 : 2 ≤ p := by omega
  have ha_ne_b : ∀ k, k ≤ 10 → aConn ≠ b + k := fun k hk heq => haNotCopy (by
    rw [heq]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [b2SolIds])
  have htop_ne_a : oldTopL ≠ aConn := fun heq => hTopNotCopy (by simp [heq])
  have htop_ne_b : ∀ k, k ≤ 10 → oldTopL ≠ b + k := fun k hk heq => hTopNotCopy (by
    rw [heq]; simp
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [b2SolIds])
  obtain ⟨s1, l7, f0, e0, f1, e1, htr1, hs1_ts, hF1, hl7, hf0, he0, hf1, he1,
          h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
          hn5, hn6, hn9, hn10, hnl7, hw101, hw102, hw91, hw92, hw61, hBP, hBN⟩ :=
    reduce_B2Sol_internal hp2 hCopy
  have hk1NotA : aConn ∉ [b, b + 1, b + 2, b + 3, b + 4, b + 7, b + 8] := by
    simp; exact ⟨ha_ne_b 0 (by omega), ha_ne_b 1 (by omega), ha_ne_b 2 (by omega), ha_ne_b 3 (by omega),
                 ha_ne_b 4 (by omega), ha_ne_b 7 (by omega), ha_ne_b 8 (by omega)⟩
  have hk1NotTop : oldTopL ∉ [b, b + 1, b + 2, b + 3, b + 4, b + 7, b + 8] := by
    simp; exact ⟨htop_ne_b 0 (by omega), htop_ne_b 1 (by omega), htop_ne_b 2 (by omega), htop_ne_b 3 (by omega),
                 htop_ne_b 4 (by omega), htop_ne_b 7 (by omega), htop_ne_b 8 (by omega)⟩
  have hk1NotNext : nextOut.notIn [b, b + 1, b + 2, b + 3, b + 4, b + 7, b + 8] :=
    portNotIn_sub hNextOut (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [b2SolIds])
  have hApp1 : HasNode s1 aConn ⟨.app, []⟩ := hF1.2.1 _ _ hk1NotA hApp
  have hw0_1 : HasWire s1 (.cell (b + 10) 0) (.cell aConn 0) [] :=
    (hF1.2.2 _ _ _ (by simp [PortRef.notIn, hk1NotA]) (by simp [PortRef.notIn]) hw0).symm
  have hw1_1 : HasWire s1 (.cell aConn 1) (.cell oldTopL 0) [.neg uPrev] :=
    hF1.2.2 _ _ _ (by simp [PortRef.notIn, hk1NotA]) (by simp [PortRef.notIn, hk1NotTop]) hw1
  have hw2_1 : HasWire s1 (.cell aConn 2) nextOut [] :=
    hF1.2.2 _ _ _ (by simp [PortRef.notIn, hk1NotA]) hk1NotNext hw2
  -- Step 5: beta (b + 10) aConn, ts = u (= p + 3):
  obtain ⟨s2, hstep2, hs2_ts, hF2, hw2_A5_top, hw2_L9_next⟩ :=
    beta_macro (ha_ne_b 10 (by omega)).symm hn10 hApp1 hw0_1 hw101 hw102 hw1_1 hw2_1
      (by simp [PortRef.notIn, (ha_ne_b 5 (by omega)).symm])
      (by simp [PortRef.notIn, (ha_ne_b 9 (by omega)).symm])
      (by simp [PortRef.notIn, htop_ne_a, htop_ne_b 10 (by omega)])
      (portNotIn_sub hNextOut (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> simp [b2SolIds]))
  have hw2_L9_next' : HasWire s2 (.cell (b + 9) 0) nextOut [.pos u] := by
    rw [hs1_ts] at hw2_L9_next
    simpa [invWord, catWord_nil_left, catWord_nil_right] using hw2_L9_next
  have hw2_top_A5 : HasWire s2 (.cell oldTopL 0) (.cell (b + 5) 0) [.pos uPrev, .neg u, .neg 1, .neg 1] := by
    rw [hs1_ts] at hw2_A5_top
    have hcat1 : catWord [.pos u] [.neg uPrev] = [.pos u, .neg uPrev] :=
      (catWord_append_of_reduced (u := [.pos u]) (v := [.neg uPrev]) trivial trivial
        (fun a b' u' v' hu hv => by
          have ha : a = .pos u := eq_of_singleton_append hu
          have hb : b' = .neg uPrev := by cases hv; rfl
          subst ha; subst hb; intro heq; simp [SignedLetter.inv] at heq; omega)).1
    have hcat2 : catWord [.pos 1, .pos 1] [.pos u, .neg uPrev] = [.pos 1, .pos 1, .pos u, .neg uPrev] :=
      (catWord_append_of_reduced (u := [.pos 1, .pos 1]) (v := [.pos u, .neg uPrev])
        (by simp [IsReduced, SignedLetter.inv])
        (by simp [IsReduced, SignedLetter.inv]; omega)
        (fun a b' u' v' hu hv => by
          have ha : a = .pos 1 := eq_of_append_last (show [.pos 1] ++ [.pos 1] = u' ++ [a] from hu)
          have hb : b' = .pos u := by cases hv; rfl
          subst ha; subst hb; intro heq; cases heq)).1
    have hinv11 : invWord [.neg 1, .neg 1] = [.pos 1, .pos 1] := rfl
    rw [catWord_nil_right, hcat1, hinv11, hcat2] at hw2_A5_top
    simpa [invWord, SignedLetter.inv] using hw2_A5_top.symm
  -- Step 6: beta oldTopL (b + 5), ts = v (= p + 4):
  have hF12 : FramePres st s2 (aConn :: [b, b + 1, b + 2, b + 3, b + 4, b + 7, b + 8, b + 10]) :=
    FramePres.weaken (FramePres.trans hF1 hF2) (fun x hx => by
      simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have hTopNotK12 : oldTopL ∉ aConn :: [b, b + 1, b + 2, b + 3, b + 4, b + 7, b + 8, b + 10] := by
    simp; exact ⟨htop_ne_a, htop_ne_b 0 (by omega), htop_ne_b 1 (by omega), htop_ne_b 2 (by omega),
                 htop_ne_b 3 (by omega), htop_ne_b 4 (by omega), htop_ne_b 7 (by omega), htop_ne_b 8 (by omega), htop_ne_b 10 (by omega)⟩
  have hSLNotK12 : oldSL0.notIn (aConn :: [b, b + 1, b + 2, b + 3, b + 4, b + 7, b + 8, b + 10]) :=
    portNotIn_sub hSLOut (fun z hz => by
      simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [b2SolIds])
  have hSRNotK12 : oldSR0.notIn (aConn :: [b, b + 1, b + 2, b + 3, b + 4, b + 7, b + 8, b + 10]) :=
    portNotIn_sub hSROut (fun z hz => by
      simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [b2SolIds])
  have hnOldTop_2 : HasNode s2 oldTopL ⟨.lam, []⟩ := hF12.2.1 _ _ hTopNotK12 hOldTop
  have hn5_2 : HasNode s2 (b + 5) ⟨.app, []⟩ := hF2.2.1 _ _ (by simp [(ha_ne_b 5 (by omega)).symm]) hn5
  have hwOldL_2 : HasWire s2 (.cell oldTopL 1) oldSL0 [.neg 1] :=
    hF12.2.2 _ _ _ (by simp [PortRef.notIn, hTopNotK12]) hSLNotK12 hOldL
  have hwOldR_2 : HasWire s2 (.cell oldTopL 2) oldSR0 [.neg qPrev, .neg pPrev, .pos 1, .pos qPrev] :=
    hF12.2.2 _ _ _ (by simp [PortRef.notIn, hTopNotK12]) hSRNotK12 hOldR
  have hf0_ne_b10 : f0 ≠ b + 10 := by have := hCopy.n10.1; omega
  have hf0_ne_a : f0 ≠ aConn := by have := hApp.1; omega
  have hf0_ne_top : f0 ≠ oldTopL := by have := hOldTop.1; omega
  have hf0_ne_b5 : f0 ≠ b + 5 := by have := hCopy.n5.1; omega
  have hw51_2 : HasWire s2 (.cell (b + 5) 1) (.cell f0 0) [] :=
    (hF2.2.2 _ _ _ (by simp [PortRef.notIn, hf0_ne_b10, hf0_ne_a]) (by simp [PortRef.notIn, (ha_ne_b 5 (by omega)).symm]) hBP.h0).symm
  have hw52_2 : HasWire s2 (.cell (b + 5) 2) (.cell (b + 6) 1) [] :=
    (hF2.2.2 _ _ _ (by simp [PortRef.notIn, (ha_ne_b 6 (by omega)).symm]) (by simp [PortRef.notIn, (ha_ne_b 5 (by omega)).symm]) hw61).symm
  obtain ⟨s3, hstep3, hs3_ts, hF3, hw3_SL_f0, hw3_SR_A6⟩ :=
    beta_macro (htop_ne_b 5 (by omega)) hnOldTop_2 hn5_2 hw2_top_A5 hwOldL_2 hwOldR_2 hw51_2 hw52_2
      (portNotIn_sub hSLOut (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> simp [b2SolIds]))
      (portNotIn_sub hSROut (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> simp [b2SolIds]))
      (by simp [PortRef.notIn, hf0_ne_top, hf0_ne_b5])
      (by simp [PortRef.notIn, (htop_ne_b 6 (by omega)).symm])
  -- Simplify the two beta output wires to `lBlk uPrev u v` and `aBlk uPrev pPrev qPrev u v`!
  have hs2_eq_v : s2.nextTs = v := by rw [hs2_ts, hs1_ts]
  have hVcat : catWord [.pos s2.nextTs] [.pos uPrev, .neg u, .neg 1, .neg 1] =
      [.pos v, .pos uPrev, .neg u, .neg 1, .neg 1] := by
    rw [hs2_eq_v]
    have hr : IsReduced [.pos uPrev, .neg u, .neg 1, .neg 1] := by
      simp [IsReduced, SignedLetter.inv]; omega
    exact (catWord_append_of_reduced (u := [.pos v]) (v := [.pos uPrev, .neg u, .neg 1, .neg 1]) trivial hr
      (fun a b' u' v' hu hv => by
        have ha : a = .pos v := eq_of_singleton_append hu
        have hb : b' = .pos uPrev := by cases hv; rfl
        subst ha; subst hb; intro heq; cases heq)).1
  have hrV : IsReduced [.pos v, .pos uPrev, .neg u, .neg 1, .neg 1] := by
    simp [IsReduced, SignedLetter.inv]; omega
  have hw3_f0_SL : HasWire s3 (.cell f0 0) oldSL0 (lBlk uPrev u v) := by
    rw [catWord_nil_right, hVcat] at hw3_SL_f0
    have hcat := (catWord_append_of_reduced (u := [.pos 1]) (v := [.pos v, .pos uPrev, .neg u, .neg 1, .neg 1]) trivial hrV
      (fun a b' u' v' hu hv => by
        have ha : a = .pos 1 := eq_of_singleton_append hu
        have hb : b' = .pos v := by cases hv; rfl
        subst ha; subst hb; intro heq; cases heq)).1
    have hinv1 : invWord [.neg 1] = [.pos 1] := rfl
    rw [hinv1, hcat] at hw3_SL_f0
    simpa [lBlk, invWord, SignedLetter.inv] using hw3_SL_f0.symm
  have hw3_A6_SR : HasWire s3 (.cell (b + 6) 1) oldSR0 (aBlk uPrev pPrev qPrev u v) := by
    rw [catWord_nil_right, hVcat] at hw3_SR_A6
    have hinvR : invWord [.neg qPrev, .neg pPrev, .pos 1, .pos qPrev] = [.neg qPrev, .neg 1, .pos pPrev, .pos qPrev] := rfl
    have hrL : IsReduced [.neg qPrev, .neg 1, .pos pPrev, .pos qPrev] := by
      simp [IsReduced, SignedLetter.inv]; omega
    have hcat := (catWord_append_of_reduced hrL hrV
      (fun a b' u' v' hu hv => by
        have ha : a = .pos qPrev := eq_of_append_last (show [.neg qPrev, .neg 1, .pos pPrev] ++ [.pos qPrev] = u' ++ [a] from hu)
        have hb : b' = .pos v := by cases hv; rfl
        subst ha; subst hb; intro heq; cases heq)).1
    rw [hinvR, hcat] at hw3_SR_A6
    simpa [aBlk, invWord, SignedLetter.inv] using hw3_SR_A6.symm
  have hF23 : FramePres s1 s3 [b + 10, aConn, oldTopL, b + 5] := FramePres.trans hF2 hF3
  have hFAll : FramePres st s3 (oldTopL :: aConn :: [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 7, b + 8, b + 10]) :=
    FramePres.weaken (FramePres.trans hF1 hF23) (fun x hx => by
      simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have hFreshNot : ∀ x, st.nid ≤ x → x ∉ [b + 10, aConn, oldTopL, b + 5] := fun x hx => by
    have h1 := hCopy.n10.1; have h2 := hApp.1; have h3 := hOldTop.1; have h4 := hCopy.n5.1
    simp; omega
  have hNotF23_b6 : b + 6 ∉ [b + 10, aConn, oldTopL, b + 5] := by
    simp [(ha_ne_b 6 (by omega)).symm, (htop_ne_b 6 (by omega)).symm]
  have hNotF23_b9 : b + 9 ∉ [b + 10, aConn, oldTopL, b + 5] := by
    simp [(ha_ne_b 9 (by omega)).symm, (htop_ne_b 9 (by omega)).symm]
  have hNotF3_next : nextOut.notIn [oldTopL, b + 5] :=
    portNotIn_sub hNextOut (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> simp [b2SolIds])
  refine ⟨s3, l7, f0, e0, f1, e1,
    by simpa using NetSteps.trans htr1 (NetSteps.trans hstep2 hstep3),
    by rw [hs3_ts, hs2_eq_v], hFAll, hl7, hf0, he0, hf1, he1,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    hF23.2.1 _ _ hNotF23_b9 hn9,
    hF3.2.2 _ _ _ (by simp [PortRef.notIn, (htop_ne_b 9 (by omega)).symm]) hNotF3_next hw2_L9_next',
    hF23.2.2 _ _ _ (by simp [PortRef.notIn, hNotF23_b9]) (by simp [PortRef.notIn, hNotF23_b6]) hw91,
    hF23.2.2 _ _ _ (by simp [PortRef.notIn, hNotF23_b9]) (by simp [PortRef.notIn, hFreshNot l7 hl7]) hw92,
    hF23.2.1 _ _ hNotF23_b6 hn6,
    hw3_A6_SR,
    hF23.2.1 _ _ (hFreshNot l7 hl7) hnl7,
    ⟨h5, hF23.2.1 _ _ (hFreshNot f0 hf0) hBP.hP, hF23.2.1 _ _ (hFreshNot e0 he0) hBP.hE,
      hF23.2.2 _ _ _ (by simp [PortRef.notIn, hFreshNot f0 hf0]) (by simp [PortRef.notIn, hFreshNot e0 he0]) hBP.h2,
      hF23.2.2 _ _ _ (by simp [PortRef.notIn, hFreshNot f0 hf0]) (by simp [PortRef.notIn, hFreshNot l7 hl7]) hBP.h1,
      hw3_f0_SL⟩,
    ⟨h10, hF23.2.1 _ _ (hFreshNot f1 hf1) hBN.hN, hF23.2.1 _ _ (hFreshNot e1 he1) hBN.hE,
      hF23.2.2 _ _ _ (by simp [PortRef.notIn, hFreshNot f1 hf1]) (by simp [PortRef.notIn, hFreshNot e1 he1]) hBN.h2,
      hF23.2.2 _ _ _ (by simp [PortRef.notIn, hFreshNot f1 hf1]) (by simp [PortRef.notIn, hFreshNot l7 hl7]) hBN.h1,
      hF23.2.2 _ _ _ (by simp [PortRef.notIn, hFreshNot f1 hf1]) (by simp [PortRef.notIn, hNotF23_b6]) hBN.h0⟩⟩

-- ----------------------------------------------------------------------------
-- 4E. CHAIN RELINK HELPERS, `IsEarlierEval`, `Spine`, AND `walk_spine`
-- ----------------------------------------------------------------------------

/-- Monotonic earlier-stage stack predicate on Target Rung beads. -/
def IsEarlierEval (us : List Nat) (s : Stack) : Prop :=
  (∃ q0, 0 < q0 ∧ s = [0, q0, 0]) ∨
  (∃ pref uOld rest extra, us = pref ++ uOld :: extra ∧
    s = 0 :: 0 :: spinePrefix pref ++ uOld :: 1 :: 1 :: rest)

theorem isEarlierEval_append {us : List Nat} {u : Nat} {s : Stack}
    (h : IsEarlierEval us s) : IsEarlierEval (us ++ [u]) s := by
  rcases h with ⟨q0, hq0, hs⟩ | ⟨pref, uOld, rest, extra, hus, hs⟩
  · exact Or.inl ⟨q0, hq0, hs⟩
  · exact Or.inr ⟨pref, uOld, rest, extra ++ [u], by simp [hus, List.append_assoc], hs⟩

theorem isEarlierEval_new {us : List Nat} {uCur qCur : Nat} :
    IsEarlierEval (us ++ [uCur]) (0 :: 0 :: spinePrefix us ++ [uCur, 1, 1, 0, qCur, 0]) :=
  Or.inr ⟨us, uCur, [0, qCur, 0], [], rfl, rfl⟩

theorem ptLt_of_isEarlierEval {us : List Nat} {uCur : Nat} {s tail : Stack}
    (h : IsEarlierEval us s) :
    ptLt s (0 :: 0 :: spinePrefix us ++ uCur :: tail) := by
  rcases h with ⟨q0, hq0, rfl⟩ | ⟨pref, uOld, rest, extra, hus, rfl⟩
  · exact ptLt_spine_base hq0 _
  · rw [hus, spinePrefix_append]
    simpa [spinePrefix, List.append_assoc] using
      ptLt_spine_step pref uOld rest (spinePrefix extra ++ uCur :: tail)

theorem NChain.relink_right {st st' : NetState} {l oldR newR midL : PortRef} {ws : List Word} {ids killed : List Nat}
    (h : NChain st l oldR ws ids) (hF : FramePres st st' killed)
    (hdisj : listDisj ids killed) (hl : l.notIn killed)
    (hOld : HasWire st midL oldR []) (hNew : HasWire st' midL newR [])
    (hNewOut : newR.notIn ids) :
    NChain st' l newR ws ids :=
  match h with
  | .nil hw => by
    have hEq := (HasWire.det hOld.symm hw.symm).1
    rw [hEq] at hNew
    exact NChain.nil hNew
  | .cons (midP := mid2) (b := b) (eb := eb) (ids := ids') hB hrest hLOut _ hbN hebN => by
    have hbK : b ∉ killed := hdisj b (by simp)
    have hebK : eb ∉ killed := hdisj eb (by simp)
    have hdisj' : listDisj ids' killed := fun x hx => hdisj x (by simp [hx])
    have hNewOut' : newR.notIn ids' := portNotIn_sub hNewOut (fun z hz => by simp [hz])
    have hrest' := hrest.relink_right hF hdisj' (by simp [PortRef.notIn, hbK]) hOld hNew hNewOut'
    obtain ⟨mid2', hmid2'⟩ := hrest'.left_wire
    have hNewB : newR.notIn [b, eb] := portNotIn_sub hNewOut (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl <;> simp)
    exact NChain.cons ⟨hB.hne, hF.2.1 _ _ hbK hB.hN, hF.2.1 _ _ hebK hB.hE,
      hF.2.2 _ _ _ (by simp [PortRef.notIn, hbK]) (by simp [PortRef.notIn, hebK]) hB.h2,
      hmid2',
      hF.2.2 _ _ _ (by simp [PortRef.notIn, hbK]) hl hB.h0⟩ hrest' hLOut hNewB hbN hebN

theorem PChain.relink_left {st st' : NetState} {oldL newL r midR : PortRef} {ws : List Word} {ids killed : List Nat}
    (h : PChain st oldL r ws ids) (hF : FramePres st st' killed)
    (hdisj : listDisj ids killed) (hr : r.notIn killed)
    (hOld : HasWire st oldL midR []) (hNew : HasWire st' newL midR [])
    (hNewOut : newL.notIn ids) :
    PChain st' newL r ws ids :=
  match h with
  | .nil hw => by
    have hEq := (HasWire.det hOld hw).1
    rw [hEq] at hNew
    exact PChain.nil hNew
  | .cons (midP := mid2) (b := b) (eb := eb) (ids := ids') hB hrest hROut _ hbN hebN => by
    have hbK : b ∉ killed := hdisj b (by simp)
    have hebK : eb ∉ killed := hdisj eb (by simp)
    have hdisj' : listDisj ids' killed := fun x hx => hdisj x (by simp [hx])
    have hNewOut' : newL.notIn ids' := portNotIn_sub hNewOut (fun z hz => by simp [hz])
    have hrest' := hrest.relink_left hF hdisj' (by simp [PortRef.notIn, hbK]) hOld hNew hNewOut'
    obtain ⟨mid2', hmid2'⟩ := hrest'.right_wire
    have hNewB : newL.notIn [b, eb] := portNotIn_sub hNewOut (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl <;> simp)
    exact PChain.cons ⟨hB.hne, hF.2.1 _ _ hbK hB.hP, hF.2.1 _ _ hebK hB.hE,
      hF.2.2 _ _ _ (by simp [PortRef.notIn, hbK]) (by simp [PortRef.notIn, hebK]) hB.h2,
      hmid2',
      hF.2.2 _ _ _ (by simp [PortRef.notIn, hbK]) hr hB.h0⟩ hrest' hROut hNewB hbN hebN

theorem NChain.right_mate_in_ids {st : NetState} {l r mid : PortRef} {w : Word} {ws : List Word} {ids : List Nat} :
    NChain st l r (w :: ws) ids → HasWire st mid r [] → ∃ x ∈ ids, mid = .cell x 1
  | .cons (b := b) hB (.nil hw) _ _ _ _, hmid => by
      have hEq := (HasWire.det hmid.symm hw.symm).1
      exact ⟨b, by simp, hEq⟩
  | .cons _ (hrest := .cons hB2 hrest2 hL2 hR2 hb2 heb2) _ _ _ _, hmid => by
      obtain ⟨x, hx, hEq⟩ := (NChain.cons hB2 hrest2 hL2 hR2 hb2 heb2).right_mate_in_ids hmid
      exact ⟨x, by simp [hx], hEq⟩

theorem PChain.left_mate_in_ids {st : NetState} {l r mid : PortRef} {w : Word} {ws : List Word} {ids : List Nat} :
    PChain st l r (w :: ws) ids → HasWire st l mid [] → ∃ x ∈ ids, mid = .cell x 1
  | .cons (b := b) hB (.nil hw) _ _ _ _, hmid => by
      have hEq := (HasWire.det hmid hw).1
      exact ⟨b, by simp, hEq⟩
  | .cons _ (hrest := .cons hB2 hrest2 hR2 hL2 hb2 heb2) _ _ _ _, hmid => by
      obtain ⟨x, hx, hEq⟩ := (PChain.cons hB2 hrest2 hR2 hL2 hb2 heb2).left_mate_in_ids hmid
      exact ⟨x, by simp [hx], hEq⟩

theorem NChain.left_mate_in_ids {st : NetState} {l r p : PortRef} {ws : List Word} {ids : List Nat} :
    NChain st l r ws ids → ws ≠ [] → HasWire st l p [] → ∃ x ∈ ids, p = .cell x 0
  | .nil _, hne, _ => False.elim (hne rfl)
  | .cons (b := b) hB _ _ _ _ _, _, hp =>
      ⟨b, by simp, (HasWire.det hp hB.h0.symm).1⟩

theorem PChain.right_mate_in_ids {st : NetState} {l r p : PortRef} {ws : List Word} {ids : List Nat} :
    PChain st l r ws ids → ws ≠ [] → HasWire st r p [] → ∃ x ∈ ids, p = .cell x 0
  | .nil _, hne, _ => False.elim (hne rfl)
  | .cons (b := b) hB _ _ _ _ _, _, hp =>
      ⟨b, by simp, (HasWire.det hp hB.h0.symm).1⟩

theorem NChain.len_eq {st : NetState} {l r : PortRef} {ws : List Word} {ids : List Nat}
    (h : NChain st l r ws ids) : ids.length = 2 * ws.length := by
  induction h with
  | nil _ => rfl
  | cons _ _ _ _ _ _ ih => simp [ih]; omega

theorem PChain.len_eq {st : NetState} {l r : PortRef} {ws : List Word} {ids : List Nat}
    (h : PChain st l r ws ids) : ids.length = 2 * ws.length := by
  induction h with
  | nil _ => rfl
  | cons _ _ _ _ _ _ ih => simp [ih]; omega

-- ============================================================================
-- SECTION 3B: GENERAL CHROMATIC LOWER BOUND, MARKER PREDICATES & UPGRADED SPINE
-- ============================================================================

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

/-- Underlying timestamp index of a signed letter. -/
def SignedLetter.idx : SignedLetter → Nat
  | .pos e => e
  | .neg e => e

theorem SignedLetter.idx_inv : ∀ a : SignedLetter, a.inv.idx = a.idx
  | .pos _ => rfl
  | .neg _ => rfl

/-- Predicate stating every letter in `w` has timestamp index satisfying `P`. -/
def WordSafe (P : Nat → Prop) (w : Word) : Prop :=
  ∀ a ∈ w, P a.idx

theorem wordSafe_nil {P : Nat → Prop} : WordSafe P [] := fun _ h => nomatch h

theorem wordSafe_append {P : Nat → Prop} {u v : Word} (hu : WordSafe P u) (hv : WordSafe P v) :
    WordSafe P (u ++ v) := fun a ha => by
  rcases List.mem_append.mp ha with h1 | h2
  · exact hu a h1
  · exact hv a h2

theorem wordSafe_invWord {P : Nat → Prop} {w : Word} (hw : WordSafe P w) :
    WordSafe P (invWord w) := fun a ha => by
  unfold invWord at ha
  rw [List.mem_reverse, List.mem_map] at ha
  rcases ha with ⟨b, hb, rfl⟩
  rw [SignedLetter.idx_inv]
  exact hw b hb

theorem wordSafe_mono {P Q : Nat → Prop} {w : Word} (h : WordSafe P w) (hPQ : ∀ x, P x → Q x) :
    WordSafe Q w := fun a ha => hPQ a.idx (h a ha)

theorem wordSafe_lBlk {P : Nat → Prop} {uPrev uCur vCur : Nat}
    (h1 : P 1) (h2 : P uPrev) (h3 : P uCur) (h4 : P vCur) :
    WordSafe P (lBlk uPrev uCur vCur) := fun a ha => by
  simp only [lBlk, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem wordSafe_aBlk {P : Nat → Prop} {uPrev pPrev qPrev uCur vCur : Nat}
    (h1 : P 1) (h2 : P uPrev) (h3 : P pPrev) (h4 : P qPrev) (h5 : P uCur) (h6 : P vCur) :
    WordSafe P (aBlk uPrev pPrev qPrev uCur vCur) := fun a ha => by
  simp only [aBlk, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Unique stage-marker shape for `BeadP` / Target-Rung words:
    starts with `[.pos qTop, .neg rMark] ++ suf`, where `qTop` and every letter in `suf`
    satisfy `avoid` and `< tsB`. -/
def MarkedP (w : Word) (qTop rMark : Nat) (avoid : Nat → Prop) (tsB : Nat) : Prop :=
  ∃ suf, w = [.pos qTop, .neg rMark] ++ suf ∧
    avoid qTop ∧ qTop < tsB ∧
    (∀ a ∈ suf, avoid a.idx ∧ a.idx < tsB)

/-- Unique stage-marker shape for `BeadN` words mid-spine:
    ends with `[.neg vLast, .neg 1]` (`2 ≤ vLast`) after `[.pos qTop, .neg rMark] ++ suf0`. -/
def MarkedN (w : Word) (qTop rMark : Nat) (avoid : Nat → Prop) (tsB : Nat) : Prop :=
  ∃ suf0 vLast, 2 ≤ vLast ∧ w = [.pos qTop, .neg rMark] ++ suf0 ++ [.neg vLast, .neg 1] ∧
    avoid qTop ∧ qTop < tsB ∧
    (∀ a ∈ suf0 ++ [.neg vLast, .neg 1], avoid a.idx ∧ a.idx < tsB)

theorem MarkedP.mono_bound {w : Word} {qTop rMark ts1 ts2 : Nat} {avoid : Nat → Prop}
    (h : MarkedP w qTop rMark avoid ts1) (hle : ts1 ≤ ts2) :
    MarkedP w qTop rMark avoid ts2 := by
  rcases h with ⟨suf, heq, hqA, hqLt, hsuf⟩
  exact ⟨suf, heq, hqA, by omega, fun a ha => ⟨(hsuf a ha).1, by have := (hsuf a ha).2; omega⟩⟩

theorem MarkedN.toMarkedP {w : Word} {qTop rMark tsB : Nat} {avoid : Nat → Prop}
    (h : MarkedN w qTop rMark avoid tsB) : MarkedP w qTop rMark avoid tsB := by
  rcases h with ⟨suf0, vLast, _, heq, hqA, hqLt, hsuf⟩
  exact ⟨suf0 ++ [.neg vLast, .neg 1], by simpa [List.append_assoc] using heq, hqA, hqLt, hsuf⟩

/-- Alternating `.app` / `.lam` vertical spine tracking edge timestamp avoidance `avoid : Nat → Prop`! -/
inductive Spine : NetState → (Nat → Prop) → Bool → Bool → Nat → Nat → PortRef → List Nat → List Nat → List Nat → Prop where
  | baseA {st : NetState} {avoid : Nat → Prop} {tgt p1Id p1Port : Nat} {p2Rung : PortRef} {w1 : Word}
      (hN : HasNode st tgt ⟨.app, []⟩)
      (hw1 : HasWire st (.cell tgt 1) (.cell p1Id p1Port) w1)
      (hw2 : HasWire st (.cell tgt 2) p2Rung [])
      (hp1Ne : p1Id ≠ tgt) :
      Spine st avoid true true tgt tgt p2Rung [tgt] [p1Id] []
  | baseL {st : NetState} {avoid : Nat → Prop} {tgt p1Id p1Port : Nat} {p2Rung : PortRef} {w1 : Word}
      (hN : HasNode st tgt ⟨.lam, []⟩)
      (hw1 : HasWire st (.cell tgt 1) (.cell p1Id p1Port) w1)
      (hw2 : HasWire st (.cell tgt 2) p2Rung [])
      (hp1Ne : p1Id ≠ tgt) :
      Spine st avoid false false tgt tgt p2Rung [tgt] [p1Id] []
  | stepA {st : NetState} {avoid : Nat → Prop} {endIsA : Bool} {top nextTop tgt p2Id p2Port : Nat}
      {p2Rung : PortRef} {w2 : Word} {uPrev pPrev qPrev uCur vCur : Nat}
      {idsRest parkedRest usRest : List Nat}
      (hN : HasNode st top ⟨.app, []⟩)
      (hw1 : HasWire st (.cell top 1) (.cell nextTop 0) (aBlk uPrev pPrev qPrev uCur vCur))
      (hw2 : HasWire st (.cell top 2) (.cell p2Id p2Port) w2)
      (hPar : 2 ≤ pPrev ∧ qPrev = pPrev + 1 ∧ qPrev < uPrev ∧ uPrev < uCur ∧ uCur < vCur ∧ vCur < st.nextTs)
      (hAvA : WordSafe avoid (aBlk uPrev pPrev qPrev uCur vCur))
      (hrest : Spine st avoid false endIsA nextTop tgt p2Rung idsRest parkedRest usRest)
      (htopNotIds : top ∉ idsRest) (htopNotP : top ∉ parkedRest)
      (hp2NeTop : p2Id ≠ top) (hp2NotIds : p2Id ∉ idsRest) :
      Spine st avoid true endIsA top tgt p2Rung (top :: idsRest) (p2Id :: parkedRest) (usRest ++ [uCur])
  | stepL {st : NetState} {avoid : Nat → Prop} {endIsA : Bool} {top nextTop tgt p2Id p2Port : Nat}
      {p2Rung : PortRef} {w2 : Word} {uPrev uCur vCur : Nat}
      {idsRest parkedRest usRest : List Nat}
      (hN : HasNode st top ⟨.lam, []⟩)
      (hw1 : HasWire st (.cell top 1) (.cell nextTop 0) (lBlk uPrev uCur vCur))
      (hw2 : HasWire st (.cell top 2) (.cell p2Id p2Port) w2)
      (hPar : 1 < uPrev ∧ uPrev < uCur ∧ uCur < vCur ∧ vCur < st.nextTs)
      (hAvL : WordSafe avoid (lBlk uPrev uCur vCur))
      (hrest : Spine st avoid true endIsA nextTop tgt p2Rung idsRest parkedRest usRest)
      (htopNotIds : top ∉ idsRest) (htopNotP : top ∉ parkedRest)
      (hp2NeTop : p2Id ≠ top) (hp2NotIds : p2Id ∉ idsRest) :
      Spine st avoid false endIsA top tgt p2Rung (top :: idsRest) (p2Id :: parkedRest) (usRest ++ [uCur])

theorem Spine.top_mem_ids {st : NetState} {avoid : Nat → Prop} {topIsA endIsA : Bool} {top tgt : Nat} {p2Rung : PortRef}
    {ids parked us : List Nat} (h : Spine st avoid topIsA endIsA top tgt p2Rung ids parked us) :
    top ∈ ids := by
  cases h <;> simp

theorem Spine.tgt_mem_ids {st : NetState} {avoid : Nat → Prop} {topIsA endIsA : Bool} {top tgt : Nat} {p2Rung : PortRef}
    {ids parked us : List Nat} (h : Spine st avoid topIsA endIsA top tgt p2Rung ids parked us) :
    tgt ∈ ids := by
  induction h with
  | baseA _ _ _ _ => simp
  | baseL _ _ _ _ => simp
  | stepA _ _ _ _ _ _ _ _ _ _ ih => exact List.mem_cons_of_mem _ ih
  | stepL _ _ _ _ _ _ _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

theorem Spine.ids_lt {st : NetState} {avoid : Nat → Prop} {topIsA endIsA : Bool} {top tgt : Nat} {p2Rung : PortRef}
    {ids parked us : List Nat} (h : Spine st avoid topIsA endIsA top tgt p2Rung ids parked us) :
    ∀ x ∈ ids, x < st.nid := by
  induction h with
  | baseA hN _ _ _ => intro x hx; simp at hx; subst hx; exact hN.1
  | baseL hN _ _ _ => intro x hx; simp at hx; subst hx; exact hN.1
  | stepA hN _ _ _ _ _ _ _ _ _ ih =>
    intro x hx; simp at hx; rcases hx with rfl | hx'; exact hN.1; exact ih x hx'
  | stepL hN _ _ _ _ _ _ _ _ _ ih =>
    intro x hx; simp at hx; rcases hx with rfl | hx'; exact hN.1; exact ih x hx'

theorem Spine.parked_lt {st : NetState} {avoid : Nat → Prop} {topIsA endIsA : Bool} {top tgt : Nat} {p2Rung : PortRef}
    {ids parked us : List Nat} (h : Spine st avoid topIsA endIsA top tgt p2Rung ids parked us) :
    ∀ x ∈ parked, x < st.nid := by
  induction h with
  | baseA _ hw1 _ _ => intro x hx; simp at hx; subst hx; exact hw1.2.2.1
  | baseL _ hw1 _ _ => intro x hx; simp at hx; subst hx; exact hw1.2.2.1
  | stepA _ _ hw2 _ _ _ _ _ _ _ ih =>
    intro x hx; simp at hx; rcases hx with rfl | hx'; exact hw2.2.2.1; exact ih x hx'
  | stepL _ _ hw2 _ _ _ _ _ _ _ ih =>
    intro x hx; simp at hx; rcases hx with rfl | hx'; exact hw2.2.2.1; exact ih x hx'

theorem Spine.rung_wire {st : NetState} {avoid : Nat → Prop} {topIsA endIsA : Bool} {top tgt : Nat} {p2Rung : PortRef}
    {ids parked us : List Nat} (h : Spine st avoid topIsA endIsA top tgt p2Rung ids parked us) :
    HasWire st (.cell tgt 2) p2Rung [] := by
  induction h with
  | baseA _ _ hw2 _ => exact hw2
  | baseL _ _ hw2 _ => exact hw2
  | stepA _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | stepL _ _ _ _ _ _ _ _ _ _ ih => exact ih

theorem Spine.len_eq {st : NetState} {avoid : Nat → Prop} {topIsA endIsA : Bool} {top tgt : Nat} {p2Rung : PortRef}
    {ids parked us : List Nat} (h : Spine st avoid topIsA endIsA top tgt p2Rung ids parked us) :
    ids.length = us.length + 1 := by
  induction h with
  | baseA _ _ _ _ => rfl
  | baseL _ _ _ _ => rfl
  | stepA _ _ _ _ _ _ _ _ _ _ ih => simp [ih]
  | stepL _ _ _ _ _ _ _ _ _ _ ih => simp [ih]

theorem Spine.disj_ids_parked {st : NetState} {avoid : Nat → Prop} {topIsA endIsA : Bool} {top tgt : Nat} {p2Rung : PortRef}
    {ids parked us : List Nat} (h : Spine st avoid topIsA endIsA top tgt p2Rung ids parked us) :
    listDisj ids parked := by
  induction h with
  | baseA _ _ _ hp1 =>
    intro x hx hm; simp at hx hm; subst hx; exact hp1 hm.symm
  | baseL _ _ _ hp1 =>
    intro x hx hm; simp at hx hm; subst hx; exact hp1 hm.symm
  | stepA _ _ _ _ _ _ _ htopP hp2Top hp2Ids ih =>
    intro x hx hm; simp at hx hm
    rcases hx with rfl | hx'
    · rcases hm with h | h; exact hp2Top h.symm; exact htopP h
    · rcases hm with rfl | h; exact hp2Ids hx'; exact ih x hx' h
  | stepL _ _ _ _ _ _ _ htopP hp2Top hp2Ids ih =>
    intro x hx hm; simp at hx hm
    rcases hx with rfl | hx'
    · rcases hm with h | h; exact hp2Top h.symm; exact htopP h
    · rcases hm with rfl | h; exact hp2Ids hx'; exact ih x hx' h

/-- Strengthen a Spine's `avoid` predicate using the fact that every spine-edge timestamp is `< st.nextTs`! -/
theorem Spine.strengthen_avoid {st : NetState} {avoid avoid' : Nat → Prop} {topIsA endIsA : Bool}
    {top tgt : Nat} {p2Rung : PortRef} {ids parked us : List Nat}
    (h : Spine st avoid topIsA endIsA top tgt p2Rung ids parked us)
    (hImp : ∀ x, avoid x → x < st.nextTs → avoid' x) :
    Spine st avoid' topIsA endIsA top tgt p2Rung ids parked us := by
  induction h with
  | baseA hN hw1 hw2 hp1 => exact Spine.baseA hN hw1 hw2 hp1
  | baseL hN hw1 hw2 hp1 => exact Spine.baseL hN hw1 hw2 hp1
  | stepA hN hw1 hw2 hPar hAvA _ h1 h2 h3 h4 ih =>
    have hAvA' : WordSafe avoid' (aBlk _ _ _ _ _) := fun a ha => by
      have haAv := hAvA a ha
      have haLt : a.idx < st.nextTs := by
        simp only [aBlk, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [SignedLetter.idx] <;> omega
      exact hImp a.idx haAv haLt
    exact Spine.stepA hN hw1 hw2 hPar hAvA' ih h1 h2 h3 h4
  | stepL hN hw1 hw2 hPar hAvL _ h1 h2 h3 h4 ih =>
    have hAvL' : WordSafe avoid' (lBlk _ _ _) := fun a ha => by
      have haAv := hAvL a ha
      have haLt : a.idx < st.nextTs := by
        simp only [lBlk, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [SignedLetter.idx] <;> omega
      exact hImp a.idx haAv haLt
    exact Spine.stepL hN hw1 hw2 hPar hAvL' ih h1 h2 h3 h4

theorem Spine.relink_rung {st st' : NetState} {avoid : Nat → Prop} {topIsA endIsA : Bool} {top tgt : Nat}
    {oldRung newRung : PortRef} {ids parked us killed : List Nat} :
    Spine st avoid topIsA endIsA top tgt oldRung ids parked us →
    FramePres st st' killed → st.nextTs ≤ st'.nextTs →
    listDisj ids killed → listDisj parked killed →
    HasWire st' (.cell tgt 2) newRung [] →
    Spine st' avoid topIsA endIsA top tgt newRung ids parked us
  | .baseA (p1Id := p1Id) hN hw1 _ hp1, hF, _, hDI, hDP, hNew =>
      have htopK : top ∉ killed := hDI top (by simp)
      have hp1K : p1Id ∉ killed := hDP p1Id (by simp)
      Spine.baseA (hF.2.1 _ _ htopK hN)
        (hF.2.2 _ _ _ (by simp [PortRef.notIn, htopK]) (by simp [PortRef.notIn, hp1K]) hw1)
        hNew hp1
  | .baseL (p1Id := p1Id) hN hw1 _ hp1, hF, _, hDI, hDP, hNew =>
      have htopK : top ∉ killed := hDI top (by simp)
      have hp1K : p1Id ∉ killed := hDP p1Id (by simp)
      Spine.baseL (hF.2.1 _ _ htopK hN)
        (hF.2.2 _ _ _ (by simp [PortRef.notIn, htopK]) (by simp [PortRef.notIn, hp1K]) hw1)
        hNew hp1
  | .stepA (nextTop := nextTop) (p2Id := p2Id) hN hw1 hw2 hPar hAvA hrest h1 h2 h3 h4, hF, hts, hDI, hDP, hNew =>
      have htopK : top ∉ killed := hDI top (by simp)
      have hp2K : p2Id ∉ killed := hDP p2Id (by simp)
      have hDI' : listDisj _ killed := fun x hx => hDI x (by simp [hx])
      have hDP' : listDisj _ killed := fun x hx => hDP x (by simp [hx])
      have hnextK : nextTop ∉ killed := hDI' nextTop hrest.top_mem_ids
      Spine.stepA (hF.2.1 _ _ htopK hN)
        (hF.2.2 _ _ _ (by simp [PortRef.notIn, htopK]) (by simp [PortRef.notIn, hnextK]) hw1)
        (hF.2.2 _ _ _ (by simp [PortRef.notIn, htopK]) (by simp [PortRef.notIn, hp2K]) hw2)
        ⟨hPar.1, hPar.2.1, hPar.2.2.1, hPar.2.2.2.1, hPar.2.2.2.2.1, by omega⟩
        hAvA (hrest.relink_rung hF hts hDI' hDP' hNew) h1 h2 h3 h4
  | .stepL (nextTop := nextTop) (p2Id := p2Id) hN hw1 hw2 hPar hAvL hrest h1 h2 h3 h4, hF, hts, hDI, hDP, hNew =>
      have htopK : top ∉ killed := hDI top (by simp)
      have hp2K : p2Id ∉ killed := hDP p2Id (by simp)
      have hDI' : listDisj _ killed := fun x hx => hDI x (by simp [hx])
      have hDP' : listDisj _ killed := fun x hx => hDP x (by simp [hx])
      have hnextK : nextTop ∉ killed := hDI' nextTop hrest.top_mem_ids
      Spine.stepL (hF.2.1 _ _ htopK hN)
        (hF.2.2 _ _ _ (by simp [PortRef.notIn, htopK]) (by simp [PortRef.notIn, hnextK]) hw1)
        (hF.2.2 _ _ _ (by simp [PortRef.notIn, htopK]) (by simp [PortRef.notIn, hp2K]) hw2)
        ⟨hPar.1, hPar.2.1, hPar.2.2.1, by omega⟩
        hAvL (hrest.relink_rung hF hts hDI' hDP' hNew) h1 h2 h3 h4

theorem Spine.frame {st st' : NetState} {avoid : Nat → Prop} {topIsA endIsA : Bool} {top tgt : Nat}
    {p2Rung : PortRef} {ids parked us killed : List Nat}
    (h : Spine st avoid topIsA endIsA top tgt p2Rung ids parked us)
    (hF : FramePres st st' killed) (hts : st.nextTs ≤ st'.nextTs)
    (hDI : listDisj ids killed) (hDP : listDisj parked killed) (hR : p2Rung.notIn killed) :
    Spine st' avoid topIsA endIsA top tgt p2Rung ids parked us :=
  h.relink_rung hF hts hDI hDP
    (hF.2.2 _ _ _ (by simp [PortRef.notIn, hDI _ h.tgt_mem_ids]) hR h.rung_wire)

/-- Word-shape precondition for a `BeadP` entering a `topIsA = true` spine node across `lBlk`,
    including unique-marker tracking `MarkedP`! -/
def WalkInP (wa : Word) (uInCur : Nat) (accAfter : List Nat) (uTop qTop rMark : Nat)
    (avoid : Nat → Prop) (tsB : Nat) : Prop :=
  ValidWord wa ∧ IsReduced wa ∧ (∃ p' tau, 2 ≤ tau ∧ wa = p' ++ [.neg tau]) ∧
  1 < uTop ∧ 1 < qTop ∧ (∀ u ∈ accAfter, 1 < u) ∧
  MarkedP wa qTop rMark avoid tsB ∧
  ((accAfter = [] ∧ uTop = uInCur ∧ evalWord wa [0] = [0, qTop, 0]) ∨
   (∃ acc, accAfter = uInCur :: acc ∧
     evalWord wa [0] = 0 :: 0 :: spinePrefix acc ++ [uTop, 1, 1, 0, qTop, 0]))

/-- Word-shape precondition for a `BeadN` entering a `topIsA = false` spine node across `aBlk`,
    including unique-marker tracking `MarkedN`! -/
def WalkInN (wb : Word) (acc : List Nat) (uTop qTop rMark : Nat)
    (avoid : Nat → Prop) (tsB : Nat) : Prop :=
  ValidWord wb ∧ IsReduced wb ∧ (∃ p' vLast, 2 ≤ vLast ∧ wb = p' ++ [.neg vLast, .neg 1]) ∧
  1 < uTop ∧ 1 < qTop ∧ (∀ u ∈ acc, 1 < u) ∧
  MarkedN wb qTop rMark avoid tsB ∧
  evalWord wb [0] = 0 :: 0 :: spinePrefix acc ++ [uTop, 1, 1, 0, qTop, 0]

theorem walkInP_step_lBlk {wa : Word} {uPrev uCur vCur uTop qTop rMark tsB : Nat}
    {accAfter : List Nat} {avoid : Nat → Prop}
    (hIn : WalkInP wa uCur accAfter uTop qTop rMark avoid tsB)
    (hPar : 1 < uPrev ∧ uPrev < uCur ∧ uCur < vCur ∧ vCur < tsB)
    (hAvL : WordSafe avoid (lBlk uPrev uCur vCur)) :
    WalkInN (catWord wa (lBlk uPrev uCur vCur)) accAfter uTop qTop rMark avoid tsB := by
  rcases hIn with ⟨hVal, hRed, ⟨p', tau, htau, hwaEq⟩, huTop, hqTop, hGt1, hMarkP, hEval⟩
  have hValL : ValidWord (lBlk uPrev uCur vCur) := validWord_lBlk (by omega) (by omega) (by omega)
  have hRedL : IsReduced (lBlk uPrev uCur vCur) := isReduced_lBlk hPar.2.1
  have hcat := catWord_append_of_reduced hRed hRedL (fun a b u' v' hu hv => by
    rw [hwaEq] at hu
    have ha : a = .neg tau := eq_of_append_last hu
    have hb : b = .pos 1 := by cases hv; rfl
    subst ha; subst hb
    intro h; simp [SignedLetter.inv] at h; omega)
  have hEvalOut : evalWord (catWord wa (lBlk uPrev uCur vCur)) [0] =
      0 :: 0 :: spinePrefix accAfter ++ [uTop, 1, 1, 0, qTop, 0] := by
    rw [evalWord_catWord (s := [0]) trivial hVal hValL]
    rcases hEval with ⟨rfl, rfl, hev⟩ | ⟨acc, rfl, hev⟩
    · rw [hev, eval_lBlk_init hqTop hPar.1 hPar.2.1 hPar.2.2.1]
      rfl
    · rw [hev]
      cases acc with
      | nil =>
        simpa [spinePrefix] using eval_lBlk_step huTop hPar.1 hPar.2.1 hPar.2.2.1 (rest := [1, 1, 0, qTop, 0])
      | cons x xs =>
        have hx : 1 < x := hGt1 x (by simp)
        simpa [spinePrefix, List.append_assoc] using
          eval_lBlk_step hx hPar.1 hPar.2.1 hPar.2.2.1 (rest := 1 :: 0 :: spinePrefix xs ++ [uTop, 1, 1, 0, qTop, 0])
  rcases hMarkP with ⟨suf, hwaM, hqAv, hqLt, hsuf⟩
  have hMarkN : MarkedN (catWord wa (lBlk uPrev uCur vCur)) qTop rMark avoid tsB := by
    refine ⟨suf ++ [.pos 1, .pos 1, .pos uCur, .neg uPrev], vCur, by omega, ?_, hqAv, hqLt, ?_⟩
    · rw [hcat.1, hwaM]; simp [lBlk, List.append_assoc]
    · intro a ha
      have ha' : a ∈ suf ++ lBlk uPrev uCur vCur := by simpa [lBlk, List.append_assoc] using ha
      rcases List.mem_append.mp ha' with h1 | h2
      · exact hsuf a h1
      · refine ⟨hAvL a h2, ?_⟩
        simp only [lBlk, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SignedLetter.idx] <;> omega
  refine ⟨catWord_valid hVal hValL, hcat.1 ▸ hcat.2,
    ⟨wa ++ [.pos 1, .pos 1, .pos uCur, .neg uPrev], vCur, by omega, by rw [hcat.1]; simp [lBlk, List.append_assoc]⟩,
    huTop, hqTop, hGt1, hMarkN, hEvalOut⟩

theorem walkInN_step_aBlk {wb : Word} {uPrev pPrev qPrev uCur vCur tau uTop qTop rMark : Nat}
    {acc : List Nat} {avoid : Nat → Prop}
    (hIn : WalkInN wb acc uTop qTop rMark avoid tau)
    (hPar : 2 ≤ pPrev ∧ qPrev = pPrev + 1 ∧ qPrev < uPrev ∧ uPrev < uCur ∧ uCur < vCur ∧ vCur < tau)
    (hAvA : WordSafe avoid (aBlk uPrev pPrev qPrev uCur vCur))
    (hAvTau : avoid tau) :
    let vW := catWord (catWord wb (aBlk uPrev pPrev qPrev uCur vCur)) [.neg tau]
    ValidWord vW ∧ IsReduced vW ∧ (∃ p', vW = p' ++ [.neg tau]) ∧ 4 ≤ tau ∧
    MarkedP vW qTop rMark avoid (tau + 1) ∧
    evalWord vW [0] = 0 :: 0 :: spinePrefix (uCur :: acc) ++ [uTop, 1, 1, 0, qTop, 0] := by
  rcases hIn with ⟨hVal, hRed, _, huTop, hqTop, hGt1, hMarkN, hEval⟩
  rcases hMarkN with ⟨suf0, vLast, hvLast, hwbM, hqAv, hqLt, hsuf0⟩
  have hValA : ValidWord (aBlk uPrev pPrev qPrev uCur vCur) :=
    validWord_aBlk (by omega) (by omega) (by omega) (by omega) (by omega)
  have hRedA : IsReduced (aBlk uPrev pPrev qPrev uCur vCur) :=
    isReduced_aBlk hPar.2.2.2.1 (by omega)
  have hValTau : ValidWord [.neg tau] := fun x hx => by simp at hx; subst hx; simp [SignedLetter.valid]; omega
  have hwbEq' : wb = (([.pos qTop, .neg rMark] ++ suf0) ++ [.neg vLast]) ++ [.neg 1] := by
    simpa [List.append_assoc] using hwbM
  have haEq' : aBlk uPrev pPrev qPrev uCur vCur =
      .pos 1 :: [.pos 1, .pos uCur, .neg uPrev, .neg vCur, .neg qPrev, .neg pPrev, .pos 1, .pos qPrev] := rfl
  have hMid := catWord_cancel_one (u' := ([.pos qTop, .neg rMark] ++ suf0) ++ [.neg vLast])
    (v' := [.pos 1, .pos uCur, .neg uPrev, .neg vCur, .neg qPrev, .neg pPrev, .pos 1, .pos qPrev])
    (a := .neg 1) (b := .pos 1) (hwbEq' ▸ hRed) hRedA rfl (fun x y u'' v'' hu hv => by
      have hx : x = .neg vLast := eq_of_append_last hu
      have hy : y = .pos 1 := by cases hv; rfl
      subst hx; subst hy
      intro h; simp [SignedLetter.inv] at h; omega)
  have hMidEq : catWord wb (aBlk uPrev pPrev qPrev uCur vCur) =
      (([.pos qTop, .neg rMark] ++ suf0) ++ [.neg vLast] ++ [.pos 1, .pos uCur, .neg uPrev, .neg vCur, .neg qPrev, .neg pPrev, .pos 1]) ++ [.pos qPrev] := by
    rw [hwbEq', haEq', hMid.1]
    simp [List.append_assoc]
  have hMidRed : IsReduced (catWord wb (aBlk uPrev pPrev qPrev uCur vCur)) := by
    rw [hwbEq', haEq', hMid.1]; exact hMid.2
  have hFinal := catWord_append_of_reduced (v := [.neg tau]) hMidRed trivial (fun a b u' v' hu hv => by
    rw [hMidEq] at hu
    have ha : a = .pos qPrev := eq_of_append_last hu
    have hb : b = .neg tau := by cases hv; rfl
    subst ha; subst hb
    intro h; simp [SignedLetter.inv] at h; omega)
  have hMarkOut : MarkedP (catWord (catWord wb (aBlk uPrev pPrev qPrev uCur vCur)) [.neg tau]) qTop rMark avoid (tau + 1) := by
    refine ⟨suf0 ++ [.neg vLast] ++ [.pos 1, .pos uCur, .neg uPrev, .neg vCur, .neg qPrev, .neg pPrev, .pos 1, .pos qPrev, .neg tau],
      ?_, hqAv, by omega, ?_⟩
    · rw [hFinal.1, hMidEq]; simp [List.append_assoc]
    · intro a ha
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with (h1 | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · have := hsuf0 a (by simp [h1]); exact ⟨this.1, by omega⟩
      · have := hsuf0 (.neg vLast) (by simp); exact ⟨this.1, by omega⟩
      · exact ⟨hAvA (.pos 1) (by simp [aBlk]), by simp [SignedLetter.idx]; omega⟩
      · exact ⟨hAvA (.pos uCur) (by simp [aBlk]), by simp [SignedLetter.idx]; omega⟩
      · exact ⟨hAvA (.neg uPrev) (by simp [aBlk]), by simp [SignedLetter.idx]; omega⟩
      · exact ⟨hAvA (.neg vCur) (by simp [aBlk]), by simp [SignedLetter.idx]; omega⟩
      · exact ⟨hAvA (.neg qPrev) (by simp [aBlk]), by simp [SignedLetter.idx]; omega⟩
      · exact ⟨hAvA (.neg pPrev) (by simp [aBlk]), by simp [SignedLetter.idx]; omega⟩
      · exact ⟨hAvA (.pos 1) (by simp [aBlk]), by simp [SignedLetter.idx]; omega⟩
      · exact ⟨hAvA (.pos qPrev) (by simp [aBlk]), by simp [SignedLetter.idx]; omega⟩
      · exact ⟨hAvTau, Nat.lt_succ_self tau⟩
  have hEvalOut : evalWord (catWord (catWord wb (aBlk uPrev pPrev qPrev uCur vCur)) [.neg tau]) [0] =
      0 :: 0 :: spinePrefix (uCur :: acc) ++ [uTop, 1, 1, 0, qTop, 0] := by
    rw [evalWord_catWord (s := [0]) trivial (catWord_valid hVal hValA) hValTau,
        evalWord_catWord (s := [0]) trivial hVal hValA,
        ← evalWord_append, hEval]
    cases acc with
    | nil =>
      simpa [spinePrefix] using eval_aBlk_tau_step huTop (by omega) hPar.2.2.2.1 hPar.2.2.2.2.1
        (by omega) (by omega) (by omega) (rest := [1, 1, 0, qTop, 0])
    | cons x xs =>
      have hx : 1 < x := hGt1 x (by simp)
      simpa [spinePrefix, List.append_assoc] using
        eval_aBlk_tau_step hx (by omega) hPar.2.2.2.1 hPar.2.2.2.2.1
          (by omega) (by omega) (by omega) (rest := 1 :: 0 :: spinePrefix xs ++ [uTop, 1, 1, 0, qTop, 0])
  exact ⟨catWord_valid (catWord_valid hVal hValA) hValTau, hFinal.1 ▸ hFinal.2,
    ⟨catWord wb (aBlk uPrev pPrev qPrev uCur vCur), hFinal.1⟩, by omega, hMarkOut, hEvalOut⟩

/-- Unified entry precondition for `walk_spine` carrying `avoid` and `rMark`! -/
def SpineEntry (st : NetState) (avoid : Nat → Prop) (topIsA : Bool) (top b eb : Nat) (pIn : PortRef)
    (wIn : Word) (accAfter : List Nat) (uTop qTop rMark : Nat) : Prop :=
  match topIsA with
  | true => ∃ wa uInPrev uInCur vInCur,
      wIn = lBlk uInPrev uInCur vInCur ∧
      1 < uInPrev ∧ uInPrev < uInCur ∧ uInCur < vInCur ∧ vInCur < st.nextTs ∧
      WordSafe avoid (lBlk uInPrev uInCur vInCur) ∧
      BeadP st b eb wa pIn (.cell top 0) wIn ∧
      WalkInP wa uInCur accAfter uTop qTop rMark avoid st.nextTs
  | false => ∃ wb uInPrev pInPrev qInPrev uInCur vInCur acc,
      wIn = aBlk uInPrev pInPrev qInPrev uInCur vInCur ∧
      2 ≤ pInPrev ∧ qInPrev = pInPrev + 1 ∧ qInPrev < uInPrev ∧
      uInPrev < uInCur ∧ uInCur < vInCur ∧ vInCur < st.nextTs ∧
      WordSafe avoid (aBlk uInPrev pInPrev qInPrev uInCur vInCur) ∧
      accAfter = uInCur :: acc ∧
      BeadN st b eb wb pIn (.cell top 0) wIn ∧
      WalkInN wb acc uTop qTop rMark avoid st.nextTs

/-- Unified exit postcondition for `walk_spine` delivering `MarkedP wOut qTop rMark avoid st.nextTs`! -/
def SpineExit (st : NetState) (avoid : Nat → Prop) (endIsA : Bool) (tgt' : Nat) (p2Rung : PortRef)
    (bOut eOut : Nat) (usOut : List Nat) (uTop qTop rMark : Nat) : Prop :=
  match endIsA with
  | true => ∃ wOut, BeadP st bOut eOut wOut (.cell tgt' 2) p2Rung [] ∧
      IsTargetP wOut usOut uTop qTop ∧ MarkedP wOut qTop rMark avoid st.nextTs
  | false => ∃ wOut, BeadN st bOut eOut wOut (.cell tgt' 2) p2Rung [] ∧
      IsTargetN wOut (some (usOut, uTop, qTop)) 3 ∧ MarkedP wOut qTop rMark avoid st.nextTs

/-- Unified spine-traversal theorem preserving unique stage markers `MarkedP`! -/
theorem walk_spine :
    ∀ {st : NetState} {avoid : Nat → Prop} {topIsA endIsA : Bool} {top tgt b eb uTop qTop rMark : Nat}
      {pIn p2Rung : PortRef} {wIn : Word} {ids parked us accAfter : List Nat},
      Spine st avoid topIsA endIsA top tgt p2Rung ids parked us →
      SpineEntry st avoid topIsA top b eb pIn wIn accAfter uTop qTop rMark →
      (∀ x, st.nextTs ≤ x → avoid x) →
      b ∉ ids → eb ∉ ids → b ∉ parked → eb ∉ parked →
      pIn.notIn (b :: eb :: ids) →
      p2Rung.notIn (b :: eb :: ids) →
      ∃ st' top' tgt' bOut eOut ids' parked',
        NetSteps st (2 * ids.length) [] st' ∧
        st.nextTs ≤ st'.nextTs ∧
        FramePres st st' (b :: eb :: ids) ∧
        st.nid ≤ bOut ∧ st.nid ≤ eOut ∧
        (∀ x ∈ ids', st.nid ≤ x) ∧
        (∀ x ∈ parked', x ∈ parked ∨ st.nid ≤ x) ∧
        ids'.length = ids.length ∧
        bOut ∉ ids' ∧ eOut ∉ ids' ∧ bOut ∉ parked' ∧ eOut ∉ parked' ∧
        HasWire st' pIn (.cell top' 0) wIn ∧
        Spine st' avoid topIsA endIsA top' tgt' (.cell bOut 1) ids' parked' us ∧
        SpineExit st' avoid endIsA tgt' p2Rung bOut eOut (us ++ accAfter) uTop qTop rMark
  | st, avoid, true, true, tgt, _, b, eb, uTop, qTop, rMark, pIn, p2Rung, wIn, _, _, _, accAfter,
    .baseA (p1Id := p1Id) (p1Port := p1Port) hN hw1 hw2 hp1Ne, hEntry, _hAvGe,
    hbIds, hebIds, hbP, hebP, hpIn, hp2Rung => by
      rcases hEntry with ⟨wa, uInPrev, uInCur, vInCur, rfl, h1, h2, h3, h4, hAvL, hB, hWalkP⟩
      have hbj : b ≠ tgt := fun h => hbIds (by simp [h])
      have hebj : eb ≠ tgt := fun h => hebIds (by simp [h])
      have hp1Out : (PortRef.cell p1Id p1Port).notIn [b, eb, tgt] := by
        simp [PortRef.notIn]
        exact ⟨fun h => hbP (by simp [h]), fun h => hebP (by simp [h]), hp1Ne⟩
      obtain ⟨s1, c0, f0, e0, f1, e1, htr, hts, hF, hc0, hf0, he0, hf1, he1,
              h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
              hnc0, hwc0, hBN0, hBP1⟩ :=
        soliton_dup_app hbj hebj hB hN hw1 hw2 hpIn hp1Out hp2Rung
      have hWalkN := walkInP_step_lBlk hWalkP ⟨h1, h2, h3, h4⟩ hAvL
      rcases hWalkN with ⟨hVal, hRed, ⟨p', vLast, _, hEq⟩, _, _, _, hMarkN, hEval⟩
      have hTgtP : IsTargetP (catWord wa (lBlk uInPrev uInCur vInCur)) accAfter uTop qTop :=
        ⟨hVal, hRed, ⟨p' ++ [.neg vLast], by simpa [List.append_assoc] using hEq⟩, hEval⟩
      refine ⟨s1, c0, c0, f1, e1, [c0], [f0], htr, by rw [hts]; exact Nat.le_refl _, hF,
        hf1, he1, fun x hx => by simp at hx; subst hx; exact hc0,
        fun x hx => by simp at hx; subst hx; exact Or.inr hf0,
        rfl, by simp [h14.symm], by simp [h15.symm], by simp [h24.symm], by simp [h25.symm],
        hwc0, Spine.baseA hnc0 hBN0.h1.symm hBP1.h1.symm h12.symm,
        ⟨catWord wa (lBlk uInPrev uInCur vInCur), hBP1, hTgtP, by rw [hts]; exact hMarkN.toMarkedP⟩⟩
  | st, avoid, false, false, tgt, _, b, eb, uTop, qTop, rMark, pIn, p2Rung, wIn, _, _, _, accAfter,
    .baseL (p1Id := p1Id) (p1Port := p1Port) hN hw1 hw2 hp1Ne, hEntry, hAvGe,
    hbIds, hebIds, hbP, hebP, hpIn, hp2Rung => by
      rcases hEntry with ⟨wb, uInPrev, pInPrev, qInPrev, uInCur, vInCur, acc,
        rfl, hp1, hq1, hqu, hu1, huv, hvts, hAvA, rfl, hB, hWalkN⟩
      have hjb : tgt ≠ b := fun h => hbIds (by simp [h])
      have hjeb : tgt ≠ eb := fun h => hebIds (by simp [h])
      have hp1Out : (PortRef.cell p1Id p1Port).notIn [tgt, b, eb] := by
        simp [PortRef.notIn]
        exact ⟨hp1Ne, fun h => hbP (by simp [h]), fun h => hebP (by simp [h])⟩
      have hp2Out : p2Rung.notIn [tgt, b, eb] :=
        portNotIn_sub hp2Rung (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp)
      have hpInOut : pIn.notIn [tgt, b, eb] :=
        portNotIn_sub hpIn (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp)
      have hB' : BeadN st b eb wb pIn (.cell tgt 0) (invWord (invWord (aBlk uInPrev pInPrev qInPrev uInCur vInCur))) := by
        simpa [invWord_invWord] using hB
      obtain ⟨s1, c0, f0, e0, f1, e1, htr, hts, hF, hc0, hf0, he0, hf1, he1,
              h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
              hnc0, hwc0, hBP0, hBN1⟩ :=
        soliton_dup_lam hjb hjeb hN hB' hw1 hw2 hp1Out hp2Out hpInOut
      have hF' : FramePres st s1 [b, eb, tgt] :=
        FramePres.weaken hF (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp)
      have hwc0' : HasWire s1 pIn (.cell c0 0) (aBlk uInPrev pInPrev qInPrev uInCur vInCur) := by
        simpa [invWord_invWord] using hwc0.symm
      rw [invWord_invWord] at hBN1
      have ⟨hVal, hRed, ⟨p', hEq⟩, htau4, hMarkOut, hEval⟩ :=
        walkInN_step_aBlk hWalkN ⟨hp1, hq1, hqu, hu1, huv, hvts⟩ hAvA (hAvGe st.nextTs (Nat.le_refl _))
      have hTgtN : IsTargetN (catWord (catWord wb (aBlk uInPrev pInPrev qInPrev uInCur vInCur)) [.neg st.nextTs])
          (some (uInCur :: acc, uTop, qTop)) 3 :=
        ⟨hVal, hRed, ⟨p', st.nextTs, htau4, hEq⟩, hEval⟩
      refine ⟨s1, c0, c0, f1, e1, [c0], [f0], htr, by rw [hts]; omega, hF',
        hf1, he1, fun x hx => by simp at hx; subst hx; exact hc0,
        fun x hx => by simp at hx; subst hx; exact Or.inr hf0,
        rfl, by simp [h14.symm], by simp [h15.symm], by simp [h24.symm], by simp [h25.symm],
        hwc0', Spine.baseL hnc0 hBP0.h1.symm hBN1.h1.symm h12.symm,
        ⟨_, hBN1, hTgtN, by rw [hts]; exact hMarkOut⟩⟩
  | st, avoid, true, endIsA, top, tgt, b, eb, uTop, qTop, rMark, pIn, p2Rung, wIn, _, _, _, accAfter,
    .stepA (nextTop := nextTop) (p2Id := p2Id) (p2Port := p2Port)
      (uPrev := uEPrev) (pPrev := pEPrev) (qPrev := qEPrev) (uCur := uECur) (vCur := vECur)
      (idsRest := idsRest) (parkedRest := parkedRest) (usRest := usRest)
      hN hw1 hw2 hPar hAvA hrest htopIds htopP hp2Top hp2Ids, hEntry, hAvGe,
    hbIds, hebIds, hbP, hebP, hpIn, hp2Rung => by
      rcases hEntry with ⟨wa, uInPrev, uInCur, vInCur, rfl, h1, h2, h3, h4, hAvL, hB, hWalkP⟩
      have hbj : b ≠ top := fun h => hbIds (by simp [h])
      have hebj : eb ≠ top := fun h => hebIds (by simp [h])
      have hnextOut : (PortRef.cell nextTop 0).notIn [b, eb, top] := by
        simp [PortRef.notIn]
        exact ⟨fun h => hbIds (List.mem_cons_of_mem _ (h ▸ hrest.top_mem_ids)),
               fun h => hebIds (List.mem_cons_of_mem _ (h ▸ hrest.top_mem_ids)),
               fun h => htopIds (h ▸ hrest.top_mem_ids)⟩
      have hp2Out : (PortRef.cell p2Id p2Port).notIn [b, eb, top] := by
        simp [PortRef.notIn]
        exact ⟨fun h => hbP (by simp [h]), fun h => hebP (by simp [h]), hp2Top⟩
      have hpIn3 : pIn.notIn [b, eb, top] :=
        portNotIn_sub hpIn (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp)
      obtain ⟨s1, c0, f0, e0, f1, e1, htr1, hts1, hF1, hc0, hf0, he0, hf1, he1,
              h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
              hnc0, hwc0, hBN0, hBP1⟩ :=
        soliton_dup_app hbj hebj hB hN hw1 hw2 hpIn3 hnextOut hp2Out
      have hrestIdsLt := hrest.ids_lt
      have hrestPLt := hrest.parked_lt
      have hrestDisj3 : listDisj idsRest [b, eb, top] := fun z hz hm => by
        simp at hm; rcases hm with rfl | rfl | rfl
        · exact hbIds (by simp [hz])
        · exact hebIds (by simp [hz])
        · exact htopIds hz
      have hrestPDisj3 : listDisj parkedRest [b, eb, top] := fun z hz hm => by
        simp at hm; rcases hm with rfl | rfl | rfl
        · exact hbP (by simp [hz])
        · exact hebP (by simp [hz])
        · exact htopP hz
      have hRung3 : p2Rung.notIn [b, eb, top] :=
        portNotIn_sub hp2Rung (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp)
      have hrest1 : Spine s1 avoid false endIsA nextTop tgt p2Rung idsRest parkedRest usRest :=
        hrest.frame hF1 (by rw [hts1]; exact Nat.le_refl _) hrestDisj3 hrestPDisj3 hRung3
      have hWalkN := walkInP_step_lBlk hWalkP ⟨h1, h2, h3, h4⟩ hAvL
      have hEntry1 : SpineEntry s1 avoid false nextTop f0 e0 (.cell c0 1)
          (aBlk uEPrev pEPrev qEPrev uECur vECur) (uECur :: accAfter) uTop qTop rMark :=
        ⟨_, uEPrev, pEPrev, qEPrev, uECur, vECur, accAfter, rfl,
          hPar.1, hPar.2.1, hPar.2.2.1, hPar.2.2.2.1, hPar.2.2.2.2.1, by rw [hts1]; exact hPar.2.2.2.2.2,
          hAvA, rfl, hBN0, by rw [hts1]; exact hWalkN⟩
      have hf0NotI : f0 ∉ idsRest := fun hm => by have := hrestIdsLt f0 hm; omega
      have he0NotI : e0 ∉ idsRest := fun hm => by have := hrestIdsLt e0 hm; omega
      have hf0NotP : f0 ∉ parkedRest := fun hm => by have := hrestPLt f0 hm; omega
      have he0NotP : e0 ∉ parkedRest := fun hm => by have := hrestPLt e0 hm; omega
      have hc0NotI : c0 ∉ idsRest := fun hm => by have := hrestIdsLt c0 hm; omega
      have hRungLt : p2Rung.ltBound st.nid := hrest.rung_wire.2.2.1
      have hRungRec : p2Rung.notIn (f0 :: e0 :: idsRest) := by
        cases p2Rung with
        | root => trivial
        | cell rid _ =>
          intro hm; simp at hm
          rcases hm with rfl | rfl | hm'
          · simp [PortRef.ltBound] at hRungLt; omega
          · simp [PortRef.ltBound] at hRungLt; omega
          · exact hp2Rung (by simp [hm'])
      obtain ⟨s2, nextTop', tgt', bOut, eOut, idsR', parkedR', htr2, hts2, hF2,
              hbOut, heOut, hidsRGe, hpRGe, hlenR, hbOutI, heOutI, hbOutP, heOutP,
              hwc0_next', hrest2, hExit2⟩ :=
        walk_spine hrest1 hEntry1 (fun x hx => hAvGe x (by rw [hts1] at hx; exact hx))
          hf0NotI he0NotI hf0NotP he0NotP (by simp [PortRef.notIn, h12, h13, hc0NotI]) hRungRec
      have hFAll : FramePres st s2 (b :: eb :: top :: idsRest) :=
        FramePres.of_fresh_kills (FramePres.weaken hF1 (fun x hx => by
          simp at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp)) hF2
          (fun x hx => by
            simp at hx; rcases hx with rfl | rfl | hx'
            · exact Or.inr hf0
            · exact Or.inr he0
            · exact Or.inl (by simp [hx']))
      have hc0_lt_s1 : c0 < s1.nid := hnc0.1
      have hf1_lt_s1 : f1 < s1.nid := hBP1.hP.1
      have hc0NotK2 : c0 ∉ f0 :: e0 :: idsRest := by simp [h12, h13, hc0NotI]
      have hf1NotK2 : f1 ∉ f0 :: e0 :: idsRest := by
        have hf1NotI : f1 ∉ idsRest := fun hm => by have := hrestIdsLt f1 hm; omega
        simp [h24.symm, h34.symm, hf1NotI]
      have hpInLt : pIn.ltBound st.nid := hB.h1.2.2.1
      have hpInNotK2 : pIn.notIn (f0 :: e0 :: idsRest) := by
        cases pIn with
        | root => trivial
        | cell pid _ =>
          intro hm; simp at hm
          rcases hm with rfl | rfl | hm'
          · simp [PortRef.ltBound] at hpInLt; omega
          · simp [PortRef.ltBound] at hpInLt; omega
          · exact hpIn (by simp [hm'])
      have hc0NotIdsR' : c0 ∉ idsR' := fun hm => by have := hidsRGe c0 hm; omega
      have hc0NotPR' : c0 ∉ parkedR' := fun hm => by
        rcases hpRGe c0 hm with h | h
        · have := hrestPLt c0 h; omega
        · omega
      have hf1NotIdsR' : f1 ∉ idsR' := fun hm => by have := hidsRGe f1 hm; omega
      have hbOutGe : st.nid ≤ bOut := Nat.le_trans hF1.1 hbOut
      have heOutGe : st.nid ≤ eOut := Nat.le_trans hF1.1 heOut
      have hStepsEq : 2 * (top :: idsRest).length = 2 + 2 * idsRest.length := by simp [Nat.mul_succ]; omega
      have htrAll : NetSteps st (2 * (top :: idsRest).length) [] s2 := by
        rw [hStepsEq]; simpa using NetSteps.trans htr1 htr2
      refine ⟨s2, c0, tgt', bOut, eOut, c0 :: idsR', f1 :: parkedR', htrAll,
        by omega, hFAll, hbOutGe, heOutGe,
        fun x hx => by simp at hx; rcases hx with rfl | hx'; exact hc0; exact Nat.le_trans hF1.1 (hidsRGe x hx'),
        fun x hx => by
          simp at hx; rcases hx with rfl | hx'
          · exact Or.inr hf1
          · rcases hpRGe x hx' with h | h
            · exact Or.inl (by simp [h])
            · exact Or.inr (Nat.le_trans hF1.1 h),
        by simp [hlenR],
        by simp [hbOutI]; omega, by simp [heOutI]; omega,
        by simp [hbOutP]; omega, by simp [heOutP]; omega,
        hF2.2.2 _ _ _ hpInNotK2 (by simp [PortRef.notIn, hc0NotK2]) hwc0,
        Spine.stepA (hF2.2.1 _ _ hc0NotK2 hnc0) hwc0_next'
          (hF2.2.2 _ _ _ (by simp [PortRef.notIn, hc0NotK2]) (by simp [PortRef.notIn, hf1NotK2]) hBP1.h1.symm)
          ⟨hPar.1, hPar.2.1, hPar.2.2.1, hPar.2.2.2.1, hPar.2.2.2.2.1, by omega⟩
          hAvA hrest2 hc0NotIdsR' hc0NotPR' h14.symm hf1NotIdsR',
        by simpa [List.append_assoc] using hExit2⟩
  | st, avoid, false, endIsA, top, tgt, b, eb, uTop, qTop, rMark, pIn, p2Rung, wIn, _, _, _, accAfter,
    .stepL (nextTop := nextTop) (p2Id := p2Id) (p2Port := p2Port)
      (uPrev := uEPrev) (uCur := uECur) (vCur := vECur)
      (idsRest := idsRest) (parkedRest := parkedRest) (usRest := usRest)
      hN hw1 hw2 hPar hAvL hrest htopIds htopP hp2Top hp2Ids, hEntry, hAvGe,
    hbIds, hebIds, hbP, hebP, hpIn, hp2Rung => by
      rcases hEntry with ⟨wb, uInPrev, pInPrev, qInPrev, uInCur, vInCur, acc,
        rfl, hp1, hq1, hqu, hu1, huv, hvts, hAvA, rfl, hB, hWalkN⟩
      have hjb : top ≠ b := fun h => hbIds (by simp [h])
      have hjeb : top ≠ eb := fun h => hebIds (by simp [h])
      have hnextOut : (PortRef.cell nextTop 0).notIn [top, b, eb] := by
        simp [PortRef.notIn]
        exact ⟨fun h => htopIds (h ▸ hrest.top_mem_ids),
               fun h => hbIds (List.mem_cons_of_mem _ (h ▸ hrest.top_mem_ids)),
               fun h => hebIds (List.mem_cons_of_mem _ (h ▸ hrest.top_mem_ids))⟩
      have hp2Out : (PortRef.cell p2Id p2Port).notIn [top, b, eb] := by
        simp [PortRef.notIn]
        exact ⟨hp2Top, fun h => hbP (by simp [h]), fun h => hebP (by simp [h])⟩
      have hpIn3 : pIn.notIn [top, b, eb] :=
        portNotIn_sub hpIn (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp)
      have hB' : BeadN st b eb wb pIn (.cell top 0) (invWord (invWord (aBlk uInPrev pInPrev qInPrev uInCur vInCur))) := by
        simpa [invWord_invWord] using hB
      obtain ⟨s1, c0, f0, e0, f1, e1, htr1, hts1, hF1, hc0, hf0, he0, hf1, he1,
              h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
              hnc0, hwc0, hBP0, hBN1⟩ :=
        soliton_dup_lam hjb hjeb hN hB' hw1 hw2 hnextOut hp2Out hpIn3
      have hF1' : FramePres st s1 [b, eb, top] :=
        FramePres.weaken hF1 (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp)
      have hwc0' : HasWire s1 pIn (.cell c0 0) (aBlk uInPrev pInPrev qInPrev uInCur vInCur) := by
        simpa [invWord_invWord] using hwc0.symm
      rw [invWord_invWord] at hBP0
      have hrestIdsLt := hrest.ids_lt
      have hrestPLt := hrest.parked_lt
      have hrestDisj3 : listDisj idsRest [b, eb, top] := fun z hz hm => by
        simp at hm; rcases hm with rfl | rfl | rfl
        · exact hbIds (by simp [hz])
        · exact hebIds (by simp [hz])
        · exact htopIds hz
      have hrestPDisj3 : listDisj parkedRest [b, eb, top] := fun z hz hm => by
        simp at hm; rcases hm with rfl | rfl | rfl
        · exact hbP (by simp [hz])
        · exact hebP (by simp [hz])
        · exact htopP hz
      have hRung3 : p2Rung.notIn [b, eb, top] :=
        portNotIn_sub hp2Rung (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp)
      have hrest1 : Spine s1 avoid true endIsA nextTop tgt p2Rung idsRest parkedRest usRest :=
        hrest.frame hF1' (by rw [hts1]; omega) hrestDisj3 hrestPDisj3 hRung3
      have ⟨hVal, hRed, ⟨p', hEq⟩, htau4, hMarkOut, hEval⟩ :=
        walkInN_step_aBlk hWalkN ⟨hp1, hq1, hqu, hu1, huv, hvts⟩ hAvA (hAvGe st.nextTs (Nat.le_refl _))
      have hWalkP1 : WalkInP (catWord (catWord wb (aBlk uInPrev pInPrev qInPrev uInCur vInCur)) [.neg st.nextTs])
          uECur (uECur :: uInCur :: acc) uTop qTop rMark avoid s1.nextTs := by
        refine ⟨hVal, hRed, ⟨p', st.nextTs, by omega, hEq⟩, hWalkN.2.2.2.1, hWalkN.2.2.2.2.1, ?_,
          by rw [hts1]; exact hMarkOut, Or.inr ⟨uInCur :: acc, rfl, hEval⟩⟩
        intro u hu; simp at hu
        rcases hu with rfl | rfl | hu'
        · omega
        · omega
        · exact hWalkN.2.2.2.2.2.1 u hu'
      have hEntry1 : SpineEntry s1 avoid true nextTop f0 e0 (.cell c0 1)
          (lBlk uEPrev uECur vECur) (uECur :: uInCur :: acc) uTop qTop rMark :=
        ⟨_, uEPrev, uECur, vECur, rfl, hPar.1, hPar.2.1, hPar.2.2.1, by rw [hts1]; omega, hAvL, hBP0, hWalkP1⟩
      have hf0NotI : f0 ∉ idsRest := fun hm => by have := hrestIdsLt f0 hm; omega
      have he0NotI : e0 ∉ idsRest := fun hm => by have := hrestIdsLt e0 hm; omega
      have hf0NotP : f0 ∉ parkedRest := fun hm => by have := hrestPLt f0 hm; omega
      have he0NotP : e0 ∉ parkedRest := fun hm => by have := hrestPLt e0 hm; omega
      have hc0NotI : c0 ∉ idsRest := fun hm => by have := hrestIdsLt c0 hm; omega
      have hRungLt : p2Rung.ltBound st.nid := hrest.rung_wire.2.2.1
      have hRungRec : p2Rung.notIn (f0 :: e0 :: idsRest) := by
        cases p2Rung with
        | root => trivial
        | cell rid _ =>
          intro hm; simp at hm
          rcases hm with rfl | rfl | hm'
          · simp [PortRef.ltBound] at hRungLt; omega
          · simp [PortRef.ltBound] at hRungLt; omega
          · exact hp2Rung (by simp [hm'])
      obtain ⟨s2, nextTop', tgt', bOut, eOut, idsR', parkedR', htr2, hts2, hF2,
              hbOut, heOut, hidsRGe, hpRGe, hlenR, hbOutI, heOutI, hbOutP, heOutP,
              hwc0_next', hrest2, hExit2⟩ :=
        walk_spine hrest1 hEntry1 (fun x hx => hAvGe x (by rw [hts1] at hx; omega))
          hf0NotI he0NotI hf0NotP he0NotP (by simp [PortRef.notIn, h12, h13, hc0NotI]) hRungRec
      have hFAll : FramePres st s2 (b :: eb :: top :: idsRest) :=
        FramePres.of_fresh_kills (FramePres.weaken hF1' (fun x hx => by
          simp at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp)) hF2
          (fun x hx => by
            simp at hx; rcases hx with rfl | rfl | hx'
            · exact Or.inr hf0
            · exact Or.inr he0
            · exact Or.inl (by simp [hx']))
      have hc0_lt_s1 : c0 < s1.nid := hnc0.1
      have hf1_lt_s1 : f1 < s1.nid := hBN1.hN.1
      have hc0NotK2 : c0 ∉ f0 :: e0 :: idsRest := by simp [h12, h13, hc0NotI]
      have hf1NotK2 : f1 ∉ f0 :: e0 :: idsRest := by
        have hf1NotI : f1 ∉ idsRest := fun hm => by have := hrestIdsLt f1 hm; omega
        simp [h24.symm, h34.symm, hf1NotI]
      have hpInLt : pIn.ltBound st.nid := hB.h1.2.2.1
      have hpInNotK2 : pIn.notIn (f0 :: e0 :: idsRest) := by
        cases pIn with
        | root => trivial
        | cell pid _ =>
          intro hm; simp at hm
          rcases hm with rfl | rfl | hm'
          · simp [PortRef.ltBound] at hpInLt; omega
          · simp [PortRef.ltBound] at hpInLt; omega
          · exact hpIn (by simp [hm'])
      have hc0NotIdsR' : c0 ∉ idsR' := fun hm => by have := hidsRGe c0 hm; omega
      have hc0NotPR' : c0 ∉ parkedR' := fun hm => by
        rcases hpRGe c0 hm with h | h
        · have := hrestPLt c0 h; omega
        · omega
      have hf1NotIdsR' : f1 ∉ idsR' := fun hm => by have := hidsRGe f1 hm; omega
      have hbOutGe : st.nid ≤ bOut := Nat.le_trans hF1'.1 hbOut
      have heOutGe : st.nid ≤ eOut := Nat.le_trans hF1'.1 heOut
      have hStepsEq : 2 * (top :: idsRest).length = 2 + 2 * idsRest.length := by simp [Nat.mul_succ]; omega
      have htrAll : NetSteps st (2 * (top :: idsRest).length) [] s2 := by
        rw [hStepsEq]; simpa using NetSteps.trans htr1 htr2
      refine ⟨s2, c0, tgt', bOut, eOut, c0 :: idsR', f1 :: parkedR', htrAll,
        by omega, hFAll, hbOutGe, heOutGe,
        fun x hx => by simp at hx; rcases hx with rfl | hx'; exact hc0; exact Nat.le_trans hF1'.1 (hidsRGe x hx'),
        fun x hx => by
          simp at hx; rcases hx with rfl | hx'
          · exact Or.inr hf1
          · rcases hpRGe x hx' with h | h
            · exact Or.inl (by simp [h])
            · exact Or.inr (Nat.le_trans hF1'.1 h),
        by simp [hlenR],
        by simp [hbOutI]; omega, by simp [heOutI]; omega,
        by simp [hbOutP]; omega, by simp [heOutP]; omega,
        hF2.2.2 _ _ _ hpInNotK2 (by simp [PortRef.notIn, hc0NotK2]) hwc0',
        Spine.stepL (hF2.2.1 _ _ hc0NotK2 hnc0) hwc0_next'
          (hF2.2.2 _ _ _ (by simp [PortRef.notIn, hc0NotK2]) (by simp [PortRef.notIn, hf1NotK2]) hBN1.h1.symm)
          ⟨hPar.1, hPar.2.1, hPar.2.2.1, by omega⟩
          hAvL hrest2 hc0NotIdsR' hc0NotPR' h14.symm hf1NotIdsR',
        by simpa [List.append_assoc] using hExit2⟩

theorem TowerStack.pop_head {st : NetState} {rem topL kRoot : Nat} {botW : Word} {topP : PortRef} {remIds : List Nat}
    (hStack : TowerStack st (rem + 1) (.cell topL 0) botW topP remIds)
    (hRoot : HasWire st topP (.cell kRoot 0) [])
    (hkNotRem : kRoot ∉ remIds) (hkNeTop : kRoot ≠ topL) :
    ∃ b aConn nextOut idsRest,
      remIds = aConn :: b2SolIds b ++ idsRest ∧
      B2SolCopy st b ∧ HasNode st aConn ⟨.app, []⟩ ∧
      HasWire st (.cell aConn 0) (.cell (b + 10) 0) [] ∧
      HasWire st (.cell aConn 1) (.cell topL 0) botW ∧
      HasWire st (.cell aConn 2) nextOut [] ∧
      aConn ∉ b2SolIds b ∧ listDisj (b2SolIds b) idsRest ∧ aConn ∉ idsRest ∧
      topL ∉ aConn :: b2SolIds b ++ idsRest ∧
      nextOut.notIn (topL :: aConn :: b2SolIds b) ∧
      (∀ (st' : NetState) (newTopL u : Nat) (killed : List Nat),
        FramePres st st' killed →
        listDisj (kRoot :: idsRest) killed →
        HasWire st' (.cell newTopL 0) nextOut [.pos u] →
        newTopL ∉ kRoot :: idsRest →
        ∃ topP', TowerStack st' rem (.cell newTopL 0) [.neg u] topP' idsRest ∧
          (rem > 0 → HasWire st' topP' (.cell kRoot 0) [])) := by
  cases hStack with
  | cons hCopy hApp hw0 hw1 hrest hDA hDR hAR hBotOut hTopOut =>
    rename_i b aConn idsRest
    cases hrest with
    | nil =>
      have hkNotA : kRoot ≠ aConn := fun h => hkNotRem (by simp [h])
      have hkNotB : kRoot ∉ b2SolIds b := fun h => hkNotRem (by simp [h])
      refine ⟨b, aConn, .cell kRoot 0, [], rfl, hCopy, hApp, hw0, hw1, hRoot,
        hDA, hDR, hAR, hBotOut, by simp [PortRef.notIn, hkNeTop, hkNotA, hkNotB], ?_⟩
      intro st' newTopL u killed _ _ _ _
      exact ⟨.cell newTopL 0, TowerStack.nil, fun h => False.elim (Nat.lt_irrefl 0 h)⟩
    | cons hC2 hA2 hw0_2 hw1_2 hR2 hDA2 hDR2 hAR2 hB2 hT2 =>
      rename_i rem' b2 aConn2 idsRest2
      have hrestCons := TowerStack.cons hC2 hA2 hw0_2 hw1_2 hR2 hDA2 hDR2 hAR2 hB2 hT2
      have ha2NotTop : aConn2 ≠ topL := fun h => hBotOut (by simp [h])
      have ha2NotA : aConn2 ≠ aConn := fun h => hAR (by simp [h])
      have ha2NotB : aConn2 ∉ b2SolIds b := fun h => hDR aConn2 h (by simp)
      refine ⟨b, aConn, .cell aConn2 1, aConn2 :: b2SolIds b2 ++ idsRest2, rfl,
        hCopy, hApp, hw0, hw1, hw1_2.symm, hDA, hDR, hAR, hBotOut,
        by simp [PortRef.notIn, ha2NotTop, ha2NotA, ha2NotB], ?_⟩
      intro st' newTopL u killed hF hDK hwNew hNewOut
      have hDisjR : listDisj (aConn2 :: b2SolIds b2 ++ idsRest2) killed :=
        fun z hz => hDK z (List.mem_cons_of_mem _ hz)
      have hStack' : TowerStack st' (rem' + 1) (.cell newTopL 0) [.neg u] topP (aConn2 :: b2SolIds b2 ++ idsRest2) :=
        hrestCons.relink_bot hF hDisjR (fun a' hwa' => by
          have hEq := (HasWire.det hwa'.symm hw1_2.symm).1
          have haEq : a' = aConn2 := (PortRef.cell.inj hEq).1
          subst haEq
          simpa [invWord, SignedLetter.inv] using hwNew.symm)
          (fun h => hNewOut (List.mem_cons_of_mem _ h))
      obtain ⟨tid, tp, hTopEq, hTopMem⟩ := hrestCons.top_mem_ids
      have hTopNotK : topP.notIn killed := by
        rw [hTopEq]; simp [PortRef.notIn, hDisjR tid hTopMem]
      have hRoot' : HasWire st' topP (.cell kRoot 0) [] :=
        hF.2.2 _ _ _ hTopNotK (by simp [PortRef.notIn, hDK kRoot (by simp)]) hRoot
      exact ⟨topP, hStack', fun _ => hRoot'⟩

/-- Unified 1-stage macro (`attach_B2Sol_step` + `walk_spine`) with unique-marker propagation! -/
theorem attach_and_walk {st : NetState} {endIsA : Bool}
    {rem topL kRoot pPrev qPrev uPrev sLTop tgtL sRTop tgtR : Nat}
    {topP p2L p2R : PortRef} {remIds idsL parkedL idsR parkedR us extIds rs : List Nat}
    (hPrev : 2 ≤ pPrev ∧ qPrev = pPrev + 1 ∧ qPrev < uPrev ∧ uPrev < st.nextTs)
    (hRsLt : ∀ x ∈ rs, 4 ≤ x ∧ x < st.nextTs)
    (hPrevNotRs : pPrev ∉ rs ∧ qPrev ∉ rs ∧ uPrev ∉ rs)
    (hTopN : HasNode st topL ⟨.lam, []⟩)
    (hTopL : HasWire st (.cell topL 1) (.cell sLTop 0) [.neg 1])
    (hTopR : HasWire st (.cell topL 2) (.cell sRTop 0) [.neg qPrev, .neg pPrev, .pos 1, .pos qPrev])
    (hStack : TowerStack st (rem + 1) (.cell topL 0) [.neg uPrev] topP remIds)
    (hRoot : HasWire st topP (.cell kRoot 0) [])
    (hSL : Spine st (fun x => x ∉ rs) true endIsA sLTop tgtL p2L idsL parkedL us)
    (hSR : Spine st (fun x => x ∉ rs) false (!endIsA) sRTop tgtR p2R idsR parkedR us)
    (hkNotRem : kRoot ∉ remIds) (hkNeTop : kRoot ≠ topL)
    (hD_RemL : listDisj (kRoot :: topL :: remIds) idsL)
    (hD_RemR : listDisj (kRoot :: topL :: remIds) idsR)
    (hD_RemE : listDisj (kRoot :: topL :: remIds) extIds)
    (hD_LR : listDisj idsL idsR)
    (_hD_LE : listDisj idsL extIds)
    (hD_RE : listDisj idsR extIds)
    (hP_Disj : listDisj (parkedL ++ parkedR) ((kRoot :: topL :: remIds) ++ idsL ++ idsR ++ extIds))
    (hp2L_Out : p2L.notIn ((kRoot :: topL :: remIds) ++ idsL ++ idsR))
    (hp2R_Out : p2R.notIn ((kRoot :: topL :: remIds) ++ idsL ++ idsR))
    (hExtLt : ∀ x ∈ extIds, x < st.nid) :
    let p := st.nextTs
    let q := p + 1
    let r := p + 2
    let u := p + 3
    let avoid' : Nat → Prop := fun x => x ∉ rs ∧ x ≠ r
    ∃ st' newTopL newSLTop newSRTop tgtL' bOut eOut topP' idsRest newIdsL newParkedL newIdsR newParkedR,
      NetSteps st (6 + 2 * idsL.length) [] st' ∧
      p + 5 ≤ st'.nextTs ∧
      FramePres st st' ((topL :: remIds) ++ idsL) ∧
      (∀ x ∈ idsRest, x ∈ remIds) ∧
      newTopL ∈ remIds ∧ newTopL ∉ kRoot :: idsRest ∧
      HasNode st' newTopL ⟨.lam, []⟩ ∧
      HasWire st' (.cell newTopL 1) (.cell newSLTop 0) [.neg 1] ∧
      HasWire st' (.cell newTopL 2) (.cell newSRTop 0) [.neg q, .neg p, .pos 1, .pos q] ∧
      TowerStack st' rem (.cell newTopL 0) [.neg u] topP' idsRest ∧
      (rem > 0 → HasWire st' topP' (.cell kRoot 0) []) ∧
      Spine st' avoid' true (!endIsA) newSLTop tgtR p2R newIdsL newParkedL (us ++ [u]) ∧
      Spine st' avoid' false endIsA newSRTop tgtL' (.cell bOut 1) newIdsR newParkedR (us ++ [u]) ∧
      SpineExit st' avoid' endIsA tgtL' p2L bOut eOut us u q r ∧
      newIdsL.length = idsR.length + 1 ∧
      newIdsR.length = idsL.length + 1 ∧
      kRoot ∉ idsRest ∧ kRoot ≠ newTopL ∧
      listDisj (kRoot :: newTopL :: idsRest) newIdsL ∧
      listDisj (kRoot :: newTopL :: idsRest) newIdsR ∧
      listDisj (kRoot :: newTopL :: idsRest) extIds ∧
      listDisj newIdsL newIdsR ∧
      listDisj newIdsL extIds ∧
      listDisj newIdsR extIds ∧
      listDisj (newParkedL ++ newParkedR) ((kRoot :: newTopL :: idsRest) ++ newIdsL ++ newIdsR ++ extIds) ∧
      bOut ∉ (kRoot :: newTopL :: idsRest) ++ newIdsL ++ newIdsR ++ newParkedL ++ newParkedR ++ extIds ∧
      eOut ∉ (kRoot :: newTopL :: idsRest) ++ newIdsL ++ newIdsR ++ newParkedL ++ newParkedR ++ extIds ∧
      st.nid ≤ bOut ∧ st.nid ≤ eOut ∧
      p2R.notIn ((kRoot :: newTopL :: idsRest) ++ newIdsL ++ newIdsR) ∧
      (∀ z, z ∈ idsRest → z < st.nid) ∧
      newTopL < st.nid ∧
      (∀ z, z ∈ newIdsL → z < st'.nid) ∧
      (∀ z, z ∈ newIdsR → z < st'.nid) := by
  let p := st.nextTs
  let q := p + 1
  let r := p + 2
  let u := p + 3
  let v := p + 4
  let avoid' : Nat → Prop := fun x => x ∉ rs ∧ x ≠ r
  have h1Av : avoid' 1 := ⟨fun hm => by have := hRsLt 1 hm; omega, by omega⟩
  have hpAv : avoid' p := ⟨fun hm => by have := hRsLt p hm; omega, by omega⟩
  have hqAv : avoid' q := ⟨fun hm => by have := hRsLt q hm; omega, by omega⟩
  have huAv : avoid' u := ⟨fun hm => by have := hRsLt u hm; omega, by omega⟩
  have hvAv : avoid' v := ⟨fun hm => by have := hRsLt v hm; omega, by omega⟩
  have hpPrevAv : avoid' pPrev := ⟨hPrevNotRs.1, by omega⟩
  have hqPrevAv : avoid' qPrev := ⟨hPrevNotRs.2.1, by omega⟩
  have huPrevAv : avoid' uPrev := ⟨hPrevNotRs.2.2, by omega⟩
  have hAvNewL : WordSafe avoid' (lBlk uPrev u v) := wordSafe_lBlk h1Av huPrevAv huAv hvAv
  have hAvNewA : WordSafe avoid' (aBlk uPrev pPrev qPrev u v) :=
    wordSafe_aBlk h1Av huPrevAv hpPrevAv hqPrevAv huAv hvAv
  have hStackLt := hStack.ids_lt
  have hSLLt := hSL.ids_lt
  have hSRLt := hSR.ids_lt
  have hPLLt := hSL.parked_lt
  have hPRLt := hSR.parked_lt
  have hkLt : kRoot < st.nid := hRoot.2.2.1
  obtain ⟨b, aConn, nextOut, idsRest, hRemEq, hCopy, hApp, hw0, hw1, hw2,
          haNotB, hBDisjRest, haNotRest, hTopNotRem, hNextOut, hCont⟩ :=
    hStack.pop_head hRoot hkNotRem hkNeTop
  have hInRem : ∀ z, z ∈ aConn :: b2SolIds b ++ idsRest → z ∈ remIds := fun z hz => hRemEq ▸ hz
  have hSubRem : ∀ z, z ∈ topL :: aConn :: b2SolIds b → z ∈ kRoot :: topL :: remIds := fun z hz => by
    simp only [List.mem_cons] at hz ⊢
    rcases hz with h | h | hz'
    · exact Or.inr (Or.inl h)
    · rw [h]; exact Or.inr (Or.inr (hInRem aConn (by simp)))
    · exact Or.inr (Or.inr (hInRem z (by simp [hz'])))
  have hTopNotAB : topL ∉ aConn :: b2SolIds b := fun hm => hTopNotRem (by
    simp only [List.mem_cons] at hm
    rcases hm with h | h
    · rw [h]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have hSLOut : (PortRef.cell sLTop 0).notIn (topL :: aConn :: b2SolIds b) := by
    simp only [PortRef.notIn]; intro hm
    exact hD_RemL sLTop (hSubRem sLTop hm) hSL.top_mem_ids
  have hSROut : (PortRef.cell sRTop 0).notIn (topL :: aConn :: b2SolIds b) := by
    simp only [PortRef.notIn]; intro hm
    exact hD_RemR sRTop (hSubRem sRTop hm) hSR.top_mem_ids
  obtain ⟨s1, l7, f0, e0, f1, e1, htr1, hs1_ts, hF1, hl7, hf0, he0, hf1, he1,
          hd12, hd13, hd14, hd15, hd23, hd24, hd25, hd34, hd35, hd45,
          hn9_1, hw9_next, hw91_1, hw92_1, hn6_1, hw61_1, hnl7_1, hBP0_1, hBN1_1⟩ :=
    attach_B2Sol_step hPrev hCopy hApp hw0 hw1 hw2 hTopN hTopL hTopR
      haNotB hTopNotAB hSLOut hSROut hNextOut
  have hK1SubRem : ∀ z, z ∈ topL :: aConn :: [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 7, b + 8, b + 10] →
      z ∈ topL :: aConn :: b2SolIds b := fun z hz => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [b2SolIds]
  have hK1DisjRest : listDisj (kRoot :: idsRest)
      (topL :: aConn :: [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 7, b + 8, b + 10]) := by
    intro z hz hm
    have hm' := hK1SubRem z hm
    simp only [List.mem_cons] at hz hm'
    rcases hz with hzk | hz'
    · rw [hzk] at hm'
      rcases hm' with h | h | hb
      · exact hkNeTop h
      · exact hkNotRem (h ▸ hInRem aConn (by simp))
      · exact hkNotRem (hInRem kRoot (by simp [hb]))
    · rcases hm' with h | h | hb
      · exact hTopNotRem (by rw [← h]; simp [hz'])
      · exact haNotRest (h ▸ hz')
      · exact hBDisjRest z hb hz'
  have hK1DisjL : listDisj idsL (topL :: aConn :: [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 7, b + 8, b + 10]) :=
    fun z hz hm => hD_RemL z (hSubRem z (hK1SubRem z hm)) hz
  have hK1DisjR : listDisj idsR (topL :: aConn :: [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 7, b + 8, b + 10]) :=
    fun z hz hm => hD_RemR z (hSubRem z (hK1SubRem z hm)) hz
  have hK1DisjPL : listDisj parkedL (topL :: aConn :: [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 7, b + 8, b + 10]) :=
    fun z hz hm => hP_Disj z (List.mem_append_left _ hz)
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (hSubRem z (hK1SubRem z hm)))))
  have hK1DisjPR : listDisj parkedR (topL :: aConn :: [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 7, b + 8, b + 10]) :=
    fun z hz hm => hP_Disj z (List.mem_append_right _ hz)
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (hSubRem z (hK1SubRem z hm)))))
  have hp2L_K1 : p2L.notIn (topL :: aConn :: [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 7, b + 8, b + 10]) :=
    portNotIn_sub hp2L_Out (fun z hz => List.mem_append_left _ (List.mem_append_left _ (hSubRem z (hK1SubRem z hz))))
  have hp2R_K1 : p2R.notIn (topL :: aConn :: [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 7, b + 8, b + 10]) :=
    portNotIn_sub hp2R_Out (fun z hz => List.mem_append_left _ (List.mem_append_left _ (hSubRem z (hK1SubRem z hz))))
  -- Strengthen `SL` and `SR` to `avoid'`, then frame to `s1`:
  have hSL_av : Spine st avoid' true endIsA sLTop tgtL p2L idsL parkedL us :=
    hSL.strengthen_avoid (fun x hx hlt => ⟨hx, by omega⟩)
  have hSR_av : Spine st avoid' false (!endIsA) sRTop tgtR p2R idsR parkedR us :=
    hSR.strengthen_avoid (fun x hx hlt => ⟨hx, by omega⟩)
  have hSL1 : Spine s1 avoid' true endIsA sLTop tgtL p2L idsL parkedL us :=
    hSL_av.frame hF1 (by rw [hs1_ts]; omega) hK1DisjL hK1DisjPL hp2L_K1
  have hSR1 : Spine s1 avoid' false (!endIsA) sRTop tgtR p2R idsR parkedR us :=
    hSR_av.frame hF1 (by rw [hs1_ts]; omega) hK1DisjR hK1DisjPR hp2R_K1
  have hb6InRem : b + 6 ∈ remIds := hInRem (b + 6) (by simp [b2SolIds])
  have hb9InRem : b + 9 ∈ remIds := hInRem (b + 9) (by simp [b2SolIds])
  have hb6NotR : b + 6 ∉ idsR := fun hm => hD_RemR (b + 6) (by simp [hb6InRem]) hm
  have hb6NotPR : b + 6 ∉ parkedR := fun hm => hP_Disj (b + 6) (by simp [hm]) (by simp [hb6InRem])
  have hf1NeB6 : f1 ≠ b + 6 := by have := hCopy.n6.1; omega
  have hf1NotR : f1 ∉ idsR := fun hm => by have := hSRLt f1 hm; omega
  have hNewSL1 : Spine s1 avoid' true (!endIsA) (b + 6) tgtR p2R ((b + 6) :: idsR) (f1 :: parkedR) (us ++ [u]) :=
    Spine.stepA hn6_1 hw61_1 hBN1_1.h0.symm
      ⟨hPrev.1, hPrev.2.1, hPrev.2.2.1, by omega, by omega, by rw [hs1_ts]; omega⟩
      hAvNewA hSR1 hb6NotR hb6NotPR hf1NeB6 hf1NotR
  have hMarkIn : MarkedP [.pos q, .neg r] q r avoid' s1.nextTs :=
    ⟨[], rfl, hqAv, by rw [hs1_ts]; omega, fun _ h => nomatch h⟩
  have hWalkIn : WalkInP [.pos q, .neg r] u [] u q r avoid' s1.nextTs :=
    ⟨fun x hx => by simp at hx; rcases hx with rfl | rfl <;> simp [SignedLetter.valid] <;> omega,
     by simp [IsReduced, SignedLetter.inv]; omega,
     ⟨[.pos q], r, by omega, rfl⟩, by omega, by omega, (fun _ h => nomatch h),
     hMarkIn, Or.inl ⟨rfl, rfl, eval_init_pair (by omega)⟩⟩
  have hEntry1 : SpineEntry s1 avoid' true sLTop f0 e0 (.cell l7 1) (lBlk uPrev u v) [] u q r :=
    ⟨[.pos q, .neg r], uPrev, u, v, rfl, by omega, by omega, by omega, by rw [hs1_ts]; omega, hAvNewL, hBP0_1, hWalkIn⟩
  have hAvGe1 : ∀ x, s1.nextTs ≤ x → avoid' x := fun x hx =>
    ⟨fun hm => by have := hRsLt x hm; rw [hs1_ts] at hx; omega, by rw [hs1_ts] at hx; omega⟩
  have hf0NotL : f0 ∉ idsL := fun hm => by have := hSLLt f0 hm; omega
  have he0NotL : e0 ∉ idsL := fun hm => by have := hSLLt e0 hm; omega
  have hf0NotPL : f0 ∉ parkedL := fun hm => by have := hPLLt f0 hm; omega
  have he0NotPL : e0 ∉ parkedL := fun hm => by have := hPLLt e0 hm; omega
  have hl7NotL : l7 ∉ idsL := fun hm => by have := hSLLt l7 hm; omega
  have hp2L_Lt : p2L.ltBound st.nid := hSL.rung_wire.2.2.1
  have hp2L_NotK2 : p2L.notIn (f0 :: e0 :: idsL) := by
    cases p2L with
    | root => trivial
    | cell pid _ =>
      intro hm; simp at hm; rcases hm with rfl | rfl | hm'
      · simp [PortRef.ltBound] at hp2L_Lt; omega
      · simp [PortRef.ltBound] at hp2L_Lt; omega
      · exact hp2L_Out (by simp [hm'])
  obtain ⟨s2, sLTop', tgtL', bOut, eOut, idsL', parkedL', htr2, hs2_ts, hF2,
          hbOutGe1, heOutGe1, hidsL'Ge1, hpL'Ge1, hlenL', hbOutNotL', heOutNotL', hbOutNotPL', heOutNotPL',
          hwl7_sL', hSL2, hExit2⟩ :=
    walk_spine hSL1 hEntry1 hAvGe1 hf0NotL he0NotL hf0NotPL he0NotPL
      (by simp [PortRef.notIn, hd12, hd13, hl7NotL]) hp2L_NotK2
  have hF12 : FramePres st s2 ((topL :: remIds) ++ idsL) :=
    FramePres.of_fresh_kills
      (FramePres.weaken hF1 (fun x hx => by
        have hm := hK1SubRem x hx
        simp only [List.mem_cons] at hm
        rcases hm with h | h | hb
        · exact List.mem_append_left _ (h ▸ List.mem_cons_self ..)
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ (h ▸ hInRem aConn (by simp)))
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ (hInRem x (by simp [hb])))))
      hF2
      (fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx'
        · exact Or.inr hf0
        · exact Or.inr he0
        · exact Or.inl (List.mem_append_right _ hx'))
  have hb9NotKRest : b + 9 ∉ kRoot :: idsRest := by
    simp only [List.mem_cons]
    rintro (h | h)
    · exact hkNotRem (h ▸ hb9InRem)
    · exact hBDisjRest (b + 9) (by simp [b2SolIds]) h
  obtain ⟨topP', hStack1, hRoot1⟩ := hCont s1 (b + 9) u _ hF1 hK1DisjRest hw9_next hb9NotKRest
  have hK2Disj_kRest : listDisj (kRoot :: idsRest) (f0 :: e0 :: idsL) := fun z hz hm => by
    have hzLt : z < st.nid := by
      simp only [List.mem_cons] at hz; rcases hz with rfl | hz'
      · exact hkLt
      · exact hStackLt z (hInRem z (by simp [hz']))
    simp only [List.mem_cons] at hm; rcases hm with rfl | rfl | hm'
    · omega
    · omega
    · simp only [List.mem_cons] at hz; rcases hz with hzk | hz'
      · rw [hzk] at hm'; exact hD_RemL kRoot (by simp) hm'
      · exact hD_RemL z (by simp [hInRem z (by simp [hz'])]) hm'
  have hb9Lt : b + 9 < st.nid := hCopy.n9.1
  have hb6Lt : b + 6 < st.nid := hCopy.n6.1
  have hb9NotK2 : b + 9 ∉ f0 :: e0 :: idsL := by
    simp only [List.mem_cons]; rintro (rfl | rfl | hm)
    · omega
    · omega
    · exact hD_RemL (b + 9) (by simp [hb9InRem]) hm
  have hb6NotK2 : b + 6 ∉ f0 :: e0 :: idsL := by
    simp only [List.mem_cons]; rintro (rfl | rfl | hm)
    · omega
    · omega
    · exact hD_RemL (b + 6) (by simp [hb6InRem]) hm
  have hl7NotK2 : l7 ∉ f0 :: e0 :: idsL := by simp [hd12, hd13, hl7NotL]
  have hf1NotL : f1 ∉ idsL := fun hm => by have := hSLLt f1 hm; omega
  have hf1NotK2 : f1 ∉ f0 :: e0 :: idsL := by simp [hd24.symm, hd34.symm, hf1NotL]
  have hStack2 : TowerStack s2 rem (.cell (b + 9) 0) [.neg u] topP' idsRest :=
    hStack1.frame hF2 (fun z hz => hK2Disj_kRest z (List.mem_cons_of_mem _ hz)) (by simp [PortRef.notIn, hb9NotK2])
  have hRoot2 : rem > 0 → HasWire s2 topP' (.cell kRoot 0) [] := by
    intro hrem
    cases rem with
    | zero => exact False.elim (Nat.lt_irrefl 0 hrem)
    | succ rem' =>
      obtain ⟨tid, tp, hTopEq, hTopMem⟩ := hStack1.top_mem_ids
      have hTopNotK2 : topP'.notIn (f0 :: e0 :: idsL) := by
        rw [hTopEq]; simp [PortRef.notIn, hK2Disj_kRest tid (List.mem_cons_of_mem _ hTopMem)]
      exact hF2.2.2 _ _ _ hTopNotK2 (by simp [PortRef.notIn, hK2Disj_kRest kRoot (by simp)]) (hRoot1 hrem)
  have hK2Disj_newSL : listDisj ((b + 6) :: idsR) (f0 :: e0 :: idsL) := fun z hz hm => by
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact hb6NotK2 hm
    · have hzLt : z < st.nid := hSRLt z hz'
      simp only [List.mem_cons] at hm; rcases hm with rfl | rfl | hm'
      · omega
      · omega
      · exact hD_LR z hm' hz'
  have hK2Disj_newPL : listDisj (f1 :: parkedR) (f0 :: e0 :: idsL) := fun z hz hm => by
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact hf1NotK2 hm
    · have hzLt : z < st.nid := hPRLt z hz'
      simp only [List.mem_cons] at hm; rcases hm with rfl | rfl | hm'
      · omega
      · omega
      · exact hP_Disj z (by simp [hz']) (by simp [hm'])
  have hp2R_Lt : p2R.ltBound st.nid := hSR.rung_wire.2.2.1
  have hp2R_NotK2 : p2R.notIn (f0 :: e0 :: idsL) := by
    cases p2R with
    | root => trivial
    | cell rid _ =>
      intro hm; simp at hm; rcases hm with rfl | rfl | hm'
      · simp [PortRef.ltBound] at hp2R_Lt; omega
      · simp [PortRef.ltBound] at hp2R_Lt; omega
      · exact hp2R_Out (by simp [hm'])
  have hNewSL2 : Spine s2 avoid' true (!endIsA) (b + 6) tgtR p2R ((b + 6) :: idsR) (f1 :: parkedR) (us ++ [u]) :=
    hNewSL1.frame hF2 hs2_ts hK2Disj_newSL hK2Disj_newPL hp2R_NotK2
  have hl7_lt_s1 : l7 < s1.nid := hnl7_1.1
  have hf1_lt_s1 : f1 < s1.nid := hBN1_1.hN.1
  have hl7NotL' : l7 ∉ idsL' := fun hm => by have := hidsL'Ge1 l7 hm; omega
  have hl7NotPL' : l7 ∉ parkedL' := fun hm => by
    rcases hpL'Ge1 l7 hm with h | h
    · have := hPLLt l7 h; omega
    · omega
  have hf1NotL' : f1 ∉ idsL' := fun hm => by have := hidsL'Ge1 f1 hm; omega
  have hNewSR2 : Spine s2 avoid' false endIsA l7 tgtL' (.cell bOut 1) (l7 :: idsL') (f1 :: parkedL') (us ++ [u]) :=
    Spine.stepL (hF2.2.1 _ _ hl7NotK2 hnl7_1) hwl7_sL'
      (hF2.2.2 _ _ _ (by simp [PortRef.notIn, hl7NotK2]) (by simp [PortRef.notIn, hf1NotK2]) hBN1_1.h1.symm)
      ⟨by omega, by omega, by omega, by omega⟩
      hAvNewL hSL2 hl7NotL' hl7NotPL' hd14.symm hf1NotL'
  have hIdsRestSub : ∀ x ∈ idsRest, x ∈ remIds := fun x hx => hInRem x (by simp [hx])
  have hIdsRestLt : ∀ x ∈ idsRest, x < st.nid := fun x hx => hStackLt x (hIdsRestSub x hx)
  have hKRest_lt_st : ∀ x ∈ kRoot :: (b + 9) :: idsRest, x < st.nid := fun x hx => by
    simp only [List.mem_cons] at hx; rcases hx with rfl | rfl | hx'
    · exact hkLt
    · exact hb9Lt
    · exact hIdsRestLt x hx'
  have hNewL_lt_st : ∀ x ∈ (b + 6) :: idsR, x < st.nid := fun x hx => by
    simp only [List.mem_cons] at hx; rcases hx with rfl | hx'
    · exact hb6Lt
    · exact hSRLt x hx'
  have hNewR_ge_st : ∀ x ∈ l7 :: idsL', st.nid ≤ x := fun x hx => by
    simp only [List.mem_cons] at hx; rcases hx with rfl | hx'
    · exact hl7
    · exact Nat.le_trans hF1.1 (hidsL'Ge1 x hx')
  have hKRestSub : ∀ x ∈ kRoot :: (b + 9) :: idsRest, x ∈ kRoot :: topL :: remIds := fun x hx => by
    simp only [List.mem_cons] at hx ⊢; rcases hx with rfl | rfl | hx'
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hb9InRem)
    · exact Or.inr (Or.inr (hIdsRestSub x hx'))
  have hD_kRest_newL : listDisj (kRoot :: (b + 9) :: idsRest) ((b + 6) :: idsR) := fun z hz hm => by
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm'
    · simp only [List.mem_cons] at hz
      rcases hz with h | h | hz'
      · exact hkNotRem (h ▸ hb6InRem)
      · omega
      · exact hBDisjRest (b + 6) (by simp [b2SolIds]) hz'
    · exact hD_RemR z (hKRestSub z hz) hm'
  have hD_kRest_newR : listDisj (kRoot :: (b + 9) :: idsRest) (l7 :: idsL') := fun z hz hm => by
    have := hKRest_lt_st z hz; have := hNewR_ge_st z hm; omega
  have hD_kRest_ext : listDisj (kRoot :: (b + 9) :: idsRest) extIds := fun z hz hm =>
    hD_RemE z (hKRestSub z hz) hm
  have hD_newL_newR : listDisj ((b + 6) :: idsR) (l7 :: idsL') := fun z hz hm => by
    have := hNewL_lt_st z hz; have := hNewR_ge_st z hm; omega
  have hD_newL_ext : listDisj ((b + 6) :: idsR) extIds := fun z hz hm => by
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact hD_RemE (b + 6) (by simp [hb6InRem]) hm
    · exact hD_RE z hz' hm
  have hD_newR_ext : listDisj (l7 :: idsL') extIds := fun z hz hm => by
    have := hNewR_ge_st z hz; have := hExtLt z hm; omega
  have hNewP_disj : listDisj ((f1 :: parkedR) ++ (f1 :: parkedL'))
      ((kRoot :: (b + 9) :: idsRest) ++ ((b + 6) :: idsR) ++ (l7 :: idsL') ++ extIds) := by
    intro z hz hm
    have hInOldP : z = f1 ∨ z ∈ parkedR ∨ z ∈ parkedL ∨ s1.nid ≤ z := by
      simp only [List.mem_append, List.mem_cons] at hz
      rcases hz with (rfl | hzR) | (rfl | hzL')
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hzR)
      · exact Or.inl rfl
      · rcases hpL'Ge1 z hzL' with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    simp only [List.mem_append] at hm
    rcases hm with ((hKR | hNL) | hNR) | hE
    · have hlt := hKRest_lt_st z hKR
      rcases hInOldP with rfl | hPR | hPL | hge
      · omega
      · exact hP_Disj z (List.mem_append_right _ hPR)
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (hKRestSub z hKR))))
      · exact hP_Disj z (List.mem_append_left _ hPL)
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (hKRestSub z hKR))))
      · have := hF1.1; omega
    · have hlt := hNewL_lt_st z hNL
      rcases hInOldP with rfl | hPR | hPL | hge
      · omega
      · simp only [List.mem_cons] at hNL; rcases hNL with rfl | hR'
        · exact hb6NotPR hPR
        · exact hP_Disj z (by simp [hPR]) (by simp [hR'])
      · simp only [List.mem_cons] at hNL; rcases hNL with rfl | hR'
        · exact hP_Disj (b + 6) (by simp [hPL]) (by simp [hb6InRem])
        · exact hP_Disj z (by simp [hPL]) (by simp [hR'])
      · have := hF1.1; omega
    · simp only [List.mem_cons] at hNR
      rcases hNR with hzl7 | hL'
      · rw [hzl7] at hInOldP
        rcases hInOldP with h | hPR | hPL | hge
        · exact hd14 h
        · have := hPRLt l7 hPR; omega
        · have := hPLLt l7 hPL; omega
        · omega
      · have hL'ge := hidsL'Ge1 z hL'
        rcases hInOldP with rfl | hPR | hPL | hge
        · omega
        · have := hPRLt z hPR; have := hF1.1; omega
        · have := hPLLt z hPL; have := hF1.1; omega
        · exact hSL2.disj_ids_parked z hL' (by
            simp only [List.mem_append, List.mem_cons] at hz
            rcases hz with (rfl | hPR) | (rfl | hPL')
            · omega
            · have := hPRLt z hPR; have := hF1.1; omega
            · omega
            · exact hPL')
    · have hlt := hExtLt z hE
      rcases hInOldP with rfl | hPR | hPL | hge
      · omega
      · exact hP_Disj z (by simp [hPR]) (by simp [hE])
      · exact hP_Disj z (by simp [hPL]) (by simp [hE])
      · have := hF1.1; omega
  have hbOutNotAll : bOut ∉ (kRoot :: (b + 9) :: idsRest) ++ ((b + 6) :: idsR) ++ (l7 :: idsL') ++
      (f1 :: parkedR) ++ (f1 :: parkedL') ++ extIds := by
    have hbOutGeSt : st.nid ≤ bOut := Nat.le_trans hF1.1 hbOutGe1
    intro hm; simp only [List.mem_append, List.mem_cons] at hm
    rcases hm with (((((hKR | hNL) | (rfl | hL')) | (rfl | hPR)) | (rfl | hPL')) | hE)
    · have := hKRest_lt_st bOut (by simpa using hKR); omega
    · have := hNewL_lt_st bOut (by simpa using hNL); omega
    · omega
    · exact hbOutNotL' hL'
    · omega
    · have := hPRLt bOut hPR; omega
    · omega
    · exact hbOutNotPL' hPL'
    · have := hExtLt bOut hE; omega
  have heOutNotAll : eOut ∉ (kRoot :: (b + 9) :: idsRest) ++ ((b + 6) :: idsR) ++ (l7 :: idsL') ++
      (f1 :: parkedR) ++ (f1 :: parkedL') ++ extIds := by
    have heOutGeSt : st.nid ≤ eOut := Nat.le_trans hF1.1 heOutGe1
    intro hm; simp only [List.mem_append, List.mem_cons] at hm
    rcases hm with (((((hKR | hNL) | (rfl | hL')) | (rfl | hPR)) | (rfl | hPL')) | hE)
    · have := hKRest_lt_st eOut (by simpa using hKR); omega
    · have := hNewL_lt_st eOut (by simpa using hNL); omega
    · omega
    · exact heOutNotL' hL'
    · omega
    · have := hPRLt eOut hPR; omega
    · omega
    · exact heOutNotPL' hPL'
    · have := hExtLt eOut hE; omega
  have hp2R_Final : p2R.notIn ((kRoot :: (b + 9) :: idsRest) ++ ((b + 6) :: idsR) ++ (l7 :: idsL')) := by
    cases p2R with
    | root => trivial
    | cell rid _ =>
      intro hm; simp only [List.mem_append] at hm
      rcases hm with (hKR | hNL) | hNR
      · exact hp2R_Out (List.mem_append_left _ (List.mem_append_left _ (hKRestSub rid hKR)))
      · simp only [List.mem_cons] at hNL; rcases hNL with rfl | hR'
        · exact hp2R_Out (by simp [hb6InRem])
        · exact hp2R_Out (by simp [hR'])
      · have := hNewR_ge_st rid hNR; simp [PortRef.ltBound] at hp2R_Lt; omega
  refine ⟨s2, b + 9, b + 6, l7, tgtL', bOut, eOut, topP', idsRest,
    (b + 6) :: idsR, f1 :: parkedR, l7 :: idsL', f1 :: parkedL',
    by simpa using NetSteps.trans htr1 htr2,
    by omega, hF12, hIdsRestSub, hb9InRem, hb9NotKRest,
    hF2.2.1 _ _ hb9NotK2 hn9_1,
    hF2.2.2 _ _ _ (by simp [PortRef.notIn, hb9NotK2]) (by simp [PortRef.notIn, hb6NotK2]) hw91_1,
    hF2.2.2 _ _ _ (by simp [PortRef.notIn, hb9NotK2]) (by simp [PortRef.notIn, hl7NotK2]) hw92_1,
    hStack2, hRoot2, hNewSL2, hNewSR2, by simpa using hExit2,
    by simp, by simp [hlenL'],
    fun hm => hkNotRem (hIdsRestSub kRoot hm), fun h => hkNotRem (h ▸ hb9InRem),
    hD_kRest_newL, hD_kRest_newR, hD_kRest_ext, hD_newL_newR, hD_newL_ext, hD_newR_ext,
    hNewP_disj, hbOutNotAll, heOutNotAll,
    Nat.le_trans hF1.1 hbOutGe1, Nat.le_trans hF1.1 heOutGe1,
    hp2R_Final, hIdsRestLt, hb9Lt,
    hNewSL2.ids_lt, hNewSR2.ids_lt⟩

/-- Target-Rung invariant with exact unique-marker lists `rNs`, `rPs`! -/
structure LadderState (st : NetState) (rem k : Nat) (isEven : Bool) (tr : List Word) where
  topL : Nat
  kRoot : Nat
  pPrev : Nat
  qPrev : Nat
  uPrev : Nat
  topP : PortRef
  remIds : List Nat
  sLTop : Nat
  sRTop : Nat
  targetA : Nat
  targetL : Nat
  p2A : PortRef
  p2L : PortRef
  idsL : List Nat
  parkedL : List Nat
  idsR : List Nat
  parkedR : List Nat
  us : List Nat
  midL : PortRef
  midR : PortRef
  ns : List Word
  idsN : List Nat
  ps : List Word
  idsP : List Nat
  rNs : List Nat
  rPs : List Nat
  hPrev : 2 ≤ pPrev ∧ qPrev = pPrev + 1 ∧ qPrev < uPrev ∧ uPrev < st.nextTs
  hRsLt : ∀ x ∈ rNs ++ rPs, 4 ≤ x ∧ x < st.nextTs
  hRsNodup : (rNs ++ rPs).Nodup
  hPrevNotRs : pPrev ∉ rNs ++ rPs ∧ qPrev ∉ rNs ++ rPs ∧ uPrev ∉ rNs ++ rPs
  hTopN : HasNode st topL ⟨.lam, []⟩
  hTopL : HasWire st (.cell topL 1) (.cell sLTop 0) [.neg 1]
  hTopR : HasWire st (.cell topL 2) (.cell sRTop 0) [.neg qPrev, .neg pPrev, .pos 1, .pos qPrev]
  hStack : TowerStack st rem (.cell topL 0) [.neg uPrev] topP remIds
  hRoot : rem > 0 → HasWire st topP (.cell kRoot 0) []
  hSL : Spine st (fun x => x ∉ rNs ++ rPs) true isEven sLTop (if isEven then targetA else targetL)
          (if isEven then p2A else p2L) idsL parkedL us
  hSR : Spine st (fun x => x ∉ rNs ++ rPs) false (!isEven) sRTop (if isEven then targetL else targetA)
          (if isEven then p2L else p2A) idsR parkedR us
  hLenL : idsL.length = if isEven then 2 * k + 1 else 2 * k + 2
  hLenR : idsR.length = if isEven then 2 * k + 1 else 2 * k + 2
  hNChain : NChain st (.cell targetA 2) midR ns idsN
  hPChain : PChain st midL (.cell targetL 2) ps idsP
  hMidWire : HasWire st midL midR []
  hMidLOut : midL.notIn idsP
  hMidROut : midR.notIn idsN
  hPsNilMid : ps = [] → midR = .cell targetL 2
  hNsLen : ns.length = k + 1
  hPsLen : ps.length = if isEven then k else k + 1
  hRNsLen : rNs.length = k
  hRPsLen : rPs.length = if isEven then k else k + 1
  hTrLen : tr.length = if isEven then k * (k + 1) else (k + 1) * (k + 1)
  hNsShape : ∀ w ∈ ns, ∃ stOpt, IsTargetN w stOpt 3 ∧ IsEarlierEval us (evalWord w [0])
  hPsShape : ∀ w ∈ ps, ∃ pref uOld qOld, IsTargetP w pref uOld qOld ∧ IsEarlierEval us (evalWord w [0])
  hNsMark : ∀ (i : Nat) (hi1 : i + 1 < ns.length) (hi2 : i < rNs.length),
              ∃ q, MarkedP (ns[i + 1]'hi1) q (rNs[i]'hi2) (fun x => x ∉ rNs ++ rPs) st.nextTs
  hPsMark : ∀ (j : Nat) (hj1 : j < ps.length) (hj2 : j < rPs.length),
              ∃ q, MarkedP (ps[j]'hj1) q (rPs[j]'hj2) (fun x => x ∉ rNs ++ rPs) st.nextTs
  hDiag : ∀ (i : Nat) (hi1 : i + 1 < ns.length) (hi2 : i < ps.length),
            ns[i + 1]'hi1 ++ invWord (ps[i]'hi2) ∈ tr
  hUpper : ∀ (i j : Nat), i < j → ∀ (hi1 : i + 1 < ns.length) (hj : j < ps.length),
             ps[j]'hj ++ invWord (ns[i + 1]'hi1) ∈ tr
  hkNotRem : kRoot ∉ remIds
  hkNeTop : kRoot ≠ topL
  hD_RemL : listDisj (kRoot :: topL :: remIds) idsL
  hD_RemR : listDisj (kRoot :: topL :: remIds) idsR
  hD_RemN : listDisj (kRoot :: topL :: remIds) idsN
  hD_RemP : listDisj (kRoot :: topL :: remIds) idsP
  hD_LR : listDisj idsL idsR
  hD_LN : listDisj idsL idsN
  hD_LP : listDisj idsL idsP
  hD_RN : listDisj idsR idsN
  hD_RP : listDisj idsR idsP
  hD_NP : listDisj idsN idsP
  hP_Disj : listDisj (parkedL ++ parkedR) ((kRoot :: topL :: remIds) ++ idsL ++ idsR ++ idsN ++ idsP)
  hp2A_Out : p2A.notIn ((kRoot :: topL :: remIds) ++ idsL ++ idsR)
  hp2L_Out : p2L.notIn ((kRoot :: topL :: remIds) ++ idsL ++ idsR)

theorem list_nodup_append_singleton {α : Type} {xs : List α} {x : α}
    (hnd : xs.Nodup) (hnot : x ∉ xs) : (xs ++ [x]).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have hna : x ≠ a := fun h => hnot (by simp [h])
    have hnr : x ∉ rest := fun h => hnot (by simp [h])
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hnd.2 hnr⟩
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact hnd.1 h1
    · simp at h2; exact hna h2.symm

theorem list_nodup_insert_mid {α : Type} {xs ys : List α} {x : α}
    (hnd : (xs ++ ys).Nodup) (hnot : x ∉ xs ++ ys) : ((xs ++ [x]) ++ ys).Nodup := by
  induction xs with
  | nil =>
    simpa [List.nodup_cons] using ⟨hnot, hnd⟩
  | cons a rest ih =>
    rw [List.cons_append, List.nodup_cons] at hnd
    have hna : x ≠ a := fun h => hnot (by simp [h])
    have hnr : x ∉ rest ++ ys := fun h => hnot (by simp [h])
    rw [List.cons_append, List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hnd.2 hnr⟩
    intro hm
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with (h1 | rfl) | h2
    · exact hnd.1 (List.mem_append_left ys h1)
    · exact hna rfl
    · exact hnd.1 (List.mem_append_right rest h2)

theorem stage_base_init (rem : Nat) :
    ∃ (st' : NetState) (_ : LadderState st' rem 0 true []),
      NetSteps (compileUTerm (utTowerB2Sol (rem + 1))) 6 [] st' := by
  let st0 := compileUTerm (utTowerB2Sol (rem + 1))
  obtain ⟨bBot, topP0, kRoot, ids0, hts0, hBot0, hStack0, hRoot0, hDisjBot0, hkNotBot, hkNot0⟩ :=
    compileUTerm_utTowerB2Sol_spec (rem + 1)
  have hBot10Not0 : (bBot + 10) ∉ ids0 := hDisjBot0 (bBot + 10) (by simp [b2SolIds])
  obtain ⟨b, aConn, nextOut, idsRest, hIdsEq, hCopy, hApp, hw0, hw1, hw2,
          haNotB, hBDisjRest, haNotRest, _, hNextOut0, hCont⟩ :=
    hStack0.pop_head hRoot0 hkNot0 (fun h => hkNotBot (h ▸ by simp [b2SolIds]))
  have hIn0 : ∀ z, z ∈ aConn :: b2SolIds b ++ idsRest → z ∈ ids0 := fun z hz => hIdsEq ▸ hz
  have hDisjBotB : listDisj (b2SolIds bBot) (b2SolIds b) :=
    fun z hz hm => hDisjBot0 z hz (hIn0 z (by simp [hm]))
  have haNotBot : aConn ∉ b2SolIds bBot := fun hm => hDisjBot0 aConn hm (hIn0 aConn (by simp))
  have hNextOut : nextOut.notIn (aConn :: b2SolIds b ++ b2SolIds bBot) := by
    cases nextOut with
    | root => trivial
    | cell nid _ =>
      intro hm; simp only [List.mem_cons, List.mem_append] at hm
      rcases hm with (rfl | hb) | hbot
      · exact hNextOut0 (by simp)
      · exact hNextOut0 (by simp [hb])
      · -- nextOut is either kRoot or aConn2 ∈ idsRest; in both cases not in b2SolIds bBot!
        have hnNotBot : nid ∉ b2SolIds bBot := by
          cases hStack0 with
          | cons _ _ _ _ hrest _ _ _ _ _ =>
            cases hIdsEq
            cases hrest with
            | nil =>
              have hEq := (HasWire.det hw2 hRoot0).1
              have : nid = kRoot := (PortRef.cell.inj hEq).1
              exact this ▸ hkNotBot
            | cons _ _ _ hw1_2 _ _ _ _ _ _ =>
              have hEq := (HasWire.det hw2 hw1_2.symm).1
              have hnidEq := (PortRef.cell.inj hEq).1
              rw [hnidEq]
              exact fun hm2 => hDisjBot0 _ hm2 (by simp)
        exact hnNotBot hbot
  obtain ⟨s1, l7, f0, e0, f1, e1, wA6Below, htr1, hs1_ts, hF1, hl7, hf0, he0, hf1, he1,
          hd12, hd13, hd14, hd15, hd23, hd24, hd25, hd34, hd35, hd45,
          hn9, hw9_next, hw91, hw92, hn6, hw61, hnl7, hwl7_1, hBN⟩ :=
    attach_B2Sol_base hts0 hBot0 hCopy hApp hw0 hw1 hw2 hDisjBotB haNotBot haNotB hNextOut
  have hK1DisjRest : listDisj (kRoot :: idsRest)
      (aConn :: (bBot + 10) :: [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 7, b + 8, b + 10]) := by
    intro z hz hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hm
    rcases hz with hzk | hz'
    · rw [hzk] at hm
      rcases hm with h | h | h | h | h | h | h | h | h | h | h
      · exact hkNot0 (h ▸ hIn0 aConn (by simp))
      · exact hkNotBot (h ▸ by simp [b2SolIds])
      · exact hkNot0 (h ▸ hIn0 b (by simp [b2SolIds]))
      · exact hkNot0 (h ▸ hIn0 (b + 1) (by simp [b2SolIds]))
      · exact hkNot0 (h ▸ hIn0 (b + 2) (by simp [b2SolIds]))
      · exact hkNot0 (h ▸ hIn0 (b + 3) (by simp [b2SolIds]))
      · exact hkNot0 (h ▸ hIn0 (b + 4) (by simp [b2SolIds]))
      · exact hkNot0 (h ▸ hIn0 (b + 5) (by simp [b2SolIds]))
      · exact hkNot0 (h ▸ hIn0 (b + 7) (by simp [b2SolIds]))
      · exact hkNot0 (h ▸ hIn0 (b + 8) (by simp [b2SolIds]))
      · exact hkNot0 (h ▸ hIn0 (b + 10) (by simp [b2SolIds]))
    · rcases hm with h | h | h | h | h | h | h | h | h | h | h
      · exact haNotRest (h ▸ hz')
      · exact hDisjBot0 (bBot + 10) (by simp [b2SolIds]) (hIn0 _ (by rw [← h]; simp [hz']))
      · exact hBDisjRest b (by simp [b2SolIds]) (h ▸ hz')
      · exact hBDisjRest (b + 1) (by simp [b2SolIds]) (h ▸ hz')
      · exact hBDisjRest (b + 2) (by simp [b2SolIds]) (h ▸ hz')
      · exact hBDisjRest (b + 3) (by simp [b2SolIds]) (h ▸ hz')
      · exact hBDisjRest (b + 4) (by simp [b2SolIds]) (h ▸ hz')
      · exact hBDisjRest (b + 5) (by simp [b2SolIds]) (h ▸ hz')
      · exact hBDisjRest (b + 7) (by simp [b2SolIds]) (h ▸ hz')
      · exact hBDisjRest (b + 8) (by simp [b2SolIds]) (h ▸ hz')
      · exact hBDisjRest (b + 10) (by simp [b2SolIds]) (h ▸ hz')
  have hb9NotKRest : b + 9 ∉ kRoot :: idsRest := by
    simp only [List.mem_cons]; rintro (h | h)
    · exact hkNot0 (h ▸ hIn0 (b + 9) (by simp [b2SolIds]))
    · exact hBDisjRest (b + 9) (by simp [b2SolIds]) h
  obtain ⟨topP', hStack1, hRoot1⟩ := hCont s1 (b + 9) 5 _ hF1 hK1DisjRest hw9_next hb9NotKRest
  have hkLt : kRoot < st0.nid := hRoot0.2.2.1
  have hStackLt := hStack0.ids_lt
  have hb9Lt : b + 9 < st0.nid := hCopy.n9.1
  have hb6Lt : b + 6 < st0.nid := hCopy.n6.1
  have hBot9Lt : bBot + 9 < st0.nid := hBot0.n9.1
  have hBot9NeB6 : bBot + 9 ≠ b + 6 := fun h => hDisjBotB (bBot + 9) (by simp [b2SolIds]) (h ▸ by simp [b2SolIds])
  have hSL : Spine s1 (fun x => x ∉ ([] ++ [])) true true (b + 6) (b + 6) (.cell f1 0) [b + 6] [bBot + 9] [] :=
    Spine.baseA hn6 hw61 hBN.h0.symm hBot9NeB6
  have hSR : Spine s1 (fun x => x ∉ ([] ++ [])) false false l7 l7 (.cell f1 1) [l7] [f0] [] :=
    Spine.baseL hnl7 hwl7_1 hBN.h1.symm hd12.symm
  have hN0 : NChain s1 (.cell (b + 6) 2) (.cell l7 2) [[.pos 3, .neg 4]] [f1, e1] :=
    NChain.cons hBN (NChain.nil hBN.h1)
      (by simp [PortRef.notIn]; dsimp [st0] at hb6Lt hf1 he1; omega) (by simp [PortRef.notIn, hd14, hd15]) (by simp) (by simp)
  have hP0 : PChain s1 (.cell f1 1) (.cell l7 2) [] [] := PChain.nil hBN.h1
  have hN0Shape : IsTargetN [.pos 3, .neg 4] none 3 ∧ IsEarlierEval [] (evalWord [.pos 3, .neg 4] [0]) := by
    refine ⟨⟨fun x hx => by simp at hx; rcases hx with rfl | rfl <;> simp [SignedLetter.valid],
      by simp [IsReduced, SignedLetter.inv], ⟨[.pos 3], 4, by omega, rfl⟩,
      eval_init_pair (by omega)⟩, Or.inl ⟨3, by omega, eval_init_pair (by omega)⟩⟩
  have hKRestLt : ∀ x ∈ kRoot :: (b + 9) :: idsRest, x < st0.nid := fun x hx => by
    simp only [List.mem_cons] at hx; rcases hx with rfl | rfl | hx'
    · exact hkLt
    · exact hb9Lt
    · exact hStackLt x (hIn0 x (by simp [hx']))
  have hb6NotKRest : b + 6 ∉ kRoot :: (b + 9) :: idsRest := by
    simp only [List.mem_cons]; rintro (h | h | h)
    · exact hkNot0 (h ▸ hIn0 (b + 6) (by simp [b2SolIds]))
    · omega
    · exact hBDisjRest (b + 6) (by simp [b2SolIds]) h
  have hBot9NotKRest : bBot + 9 ∉ kRoot :: (b + 9) :: idsRest := by
    simp only [List.mem_cons]; rintro (h | h | h)
    · exact hkNotBot (h ▸ by simp [b2SolIds])
    · exact hDisjBotB (bBot + 9) (by simp [b2SolIds]) (h ▸ by simp [b2SolIds])
    · exact hDisjBot0 (bBot + 9) (by simp [b2SolIds]) (hIn0 _ (by simp [h]))
  refine ⟨s1, {
    topL := b + 9, kRoot := kRoot, pPrev := 2, qPrev := 3, uPrev := 5,
    topP := topP', remIds := idsRest, sLTop := b + 6, sRTop := l7,
    targetA := b + 6, targetL := l7, p2A := .cell f1 0, p2L := .cell f1 1,
    idsL := [b + 6], parkedL := [bBot + 9], idsR := [l7], parkedR := [f0], us := [],
    midL := .cell f1 1, midR := .cell l7 2, ns := [[.pos 3, .neg 4]], idsN := [f1, e1], ps := [], idsP := [], rNs := [], rPs := [],
    hPrev := ⟨by omega, rfl, by omega, by rw [hs1_ts]; omega⟩,
    hRsLt := (fun _ h => nomatch h), hRsNodup := List.nodup_nil,
    hPrevNotRs := ⟨by simp, by simp, by simp⟩,
    hTopN := hn9, hTopL := hw91, hTopR := hw92, hStack := hStack1, hRoot := hRoot1,
    hSL := hSL, hSR := hSR, hLenL := rfl, hLenR := rfl,
    hNChain := hN0, hPChain := hP0, hMidWire := hBN.h1,
    hMidLOut := by simp [PortRef.notIn], hMidROut := by simp [PortRef.notIn, hd14, hd15],
    hPsNilMid := fun _ => rfl, hNsLen := rfl, hPsLen := rfl, hRNsLen := rfl, hRPsLen := rfl, hTrLen := rfl,
    hNsShape := fun w hw => by simp at hw; subst hw; exact ⟨none, hN0Shape⟩,
    hPsShape := (fun _ h => nomatch h),
    hNsMark := (fun _ _ h => nomatch h), hPsMark := (fun _ _ h => nomatch h),
    hDiag := (fun _ _ h => nomatch h), hUpper := (fun _ _ _ _ h => nomatch h),
    hkNotRem := fun hm => hkNot0 (hIn0 kRoot (by simp [hm])),
    hkNeTop := fun h => hkNot0 (h ▸ hIn0 (b + 9) (by simp [b2SolIds])),
    hD_RemL := fun z hz hm => by simp at hm; subst hm; exact hb6NotKRest hz,
    hD_RemR := fun z hz hm => by simp at hm; subst hm; have := hKRestLt z hz; dsimp [st0] at this; omega,
    hD_RemN := fun z hz hm => by simp at hm; rcases hm with rfl | rfl <;> (have := hKRestLt z hz; dsimp [st0] at this; omega),
    hD_RemP := (fun _ _ h => nomatch h),
    hD_LR := fun z hz hm => by simp at hz hm; subst hz; subst hm; have := hCopy.n6.1; omega,
    hD_LN := fun z hz hm => by simp at hz hm; subst hz; rcases hm with rfl | rfl <;> (have := hCopy.n6.1; omega),
    hD_LP := (fun _ _ h => nomatch h),
    hD_RN := fun z hz hm => by simp at hz hm; subst hz; rcases hm with rfl | rfl; exact hd14 rfl; exact hd15 rfl,
    hD_RP := (fun _ _ h => nomatch h),
    hD_NP := (fun _ _ h => nomatch h),
    hP_Disj := fun z hz hm => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz hm
      rcases hz with hBotEq | hF0Eq
      · rw [hBotEq] at hm
        rcases hm with (((hKR | hB6) | hL7) | (hF1 | hE1))
        · exact hBot9NotKRest (by simpa using hKR)
        · exact hBot9NeB6 hB6
        · have := hBot0.n9.1; omega
        · have := hBot0.n9.1; omega
        · have := hBot0.n9.1; omega
      · rw [hF0Eq] at hm
        rcases hm with (((hKR | hB6) | hL7) | (hF1 | hE1))
        · have := hKRestLt f0 (by simpa using hKR); dsimp [st0] at this; omega
        · have := hCopy.n6.1; omega
        · exact hd12 hL7.symm
        · exact hd24 hF1
        · exact hd25 hE1,
    hp2A_Out := by
      simp only [PortRef.notIn, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro ((hKR | rfl) | rfl)
      · have := hKRestLt f1 (by simpa using hKR); dsimp [st0] at this; omega
      · have := hCopy.n6.1; omega
      · exact hd14 rfl,
    hp2L_Out := by
      simp only [PortRef.notIn, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro ((hKR | rfl) | rfl)
      · have := hKRestLt f1 (by simpa using hKR); dsimp [st0] at this; omega
      · have := hCopy.n6.1; omega
      · exact hd14 rfl }, htr1⟩
theorem stage_even_to_odd {st : NetState} {rem k : Nat} {tr : List Word}
    (hL : LadderState st (rem + 1) k true tr) :
    ∃ (st' : NetState) (trNew : List Word) (_ : LadderState st' rem k false (tr ++ trNew)),
      NetSteps st (8 * k + 12) trNew st' ∧
      trNew.length = k + 1 := by
  have hExtLt : ∀ x ∈ hL.idsN ++ hL.idsP, x < st.nid := fun x hx => by
    simp only [List.mem_append] at hx
    rcases hx with hN | hP
    · exact hL.hNChain.ids_lt x hN
    · exact hL.hPChain.ids_lt x hP
  have hP_Disj_ext : listDisj (hL.parkedL ++ hL.parkedR)
      ((hL.kRoot :: hL.topL :: hL.remIds) ++ hL.idsL ++ hL.idsR ++ (hL.idsN ++ hL.idsP)) :=
    fun z hz hm => hL.hP_Disj z hz (by simpa [List.append_assoc] using hm)
  -- Step 1+2: `attach_and_walk` (`6 + 2 * (2k + 1) = 4k + 8` steps, 0 COMMs):
  obtain ⟨s1, newTopL, newSLTop, newSRTop, targetA', bOut, eOut, topP', idsRest,
          newIdsL, newParkedL, newIdsR, newParkedR,
          htr1, hs1_ts, hF1, hRestSub, hNewTopRem, hNewTopNotKRest,
          hnTop1, hwTopL1, hwTopR1, hStack1, hRoot1, hSL1, hSR1, hExit1,
          hlenL1, hlenR1, hkNotRest, hkNeNewTop,
          hD_KR_NL, hD_KR_NR, hD_KR_E, hD_NL_NR, hD_NL_E, hD_NR_E, hNewP_Disj,
          hbOutNotAll, heOutNotAll, hbOutGe, heOutGe, hp2L_Final,
          hRestLt, hNewTopLt, hNewLLt, hNewRLt⟩ :=
    attach_and_walk (endIsA := true) hL.hPrev hL.hRsLt hL.hPrevNotRs hL.hTopN hL.hTopL hL.hTopR hL.hStack
      (hL.hRoot (Nat.zero_lt_succ rem)) hL.hSL hL.hSR hL.hkNotRem hL.hkNeTop
      hL.hD_RemL hL.hD_RemR
      (fun z hz hm => by simp at hm; rcases hm with h | h; exact hL.hD_RemN z hz h; exact hL.hD_RemP z hz h)
      hL.hD_LR
      (fun z hz hm => by simp at hm; rcases hm with h | h; exact hL.hD_LN z hz h; exact hL.hD_LP z hz h)
      (fun z hz hm => by simp at hm; rcases hm with h | h; exact hL.hD_RN z hz h; exact hL.hD_RP z hz h)
      hP_Disj_ext hL.hp2A_Out hL.hp2L_Out hExtLt
  rcases hExit1 with ⟨wPNew, hBPOut, hTgtPNew, hMarkPNew⟩
  -- Relink `NChain` left from `targetA.2` to `bOut.0`, and frame `PChain` + `midWire` to `s1`:
  have hK1DisjN : listDisj hL.idsN ((hL.topL :: hL.remIds) ++ hL.idsL) := fun z hz hm => by
    simp only [List.mem_append, List.mem_cons] at hm
    rcases hm with (rfl | hR) | hL'
    · exact hL.hD_RemN hL.topL (by simp) hz
    · exact hL.hD_RemN z (by simp [hR]) hz
    · exact hL.hD_LN z hL' hz
  have hK1DisjP : listDisj hL.idsP ((hL.topL :: hL.remIds) ++ hL.idsL) := fun z hz hm => by
    simp only [List.mem_append, List.mem_cons] at hm
    rcases hm with (rfl | hR) | hL'
    · exact hL.hD_RemP hL.topL (by simp) hz
    · exact hL.hD_RemP z (by simp [hR]) hz
    · exact hL.hD_LP z hL' hz
  have hMidRNotK1 : hL.midR.notIn ((hL.topL :: hL.remIds) ++ hL.idsL) := by
    cases hps : hL.ps with
    | nil =>
      rw [hL.hPsNilMid hps]
      simp only [PortRef.notIn, List.mem_append, List.mem_cons]
      rintro ((h | h) | h)
      · exact hL.hD_RemR hL.targetL (by simp [h]) hL.hSR.tgt_mem_ids
      · exact hL.hD_RemR hL.targetL (by simp [h]) hL.hSR.tgt_mem_ids
      · exact hL.hD_LR hL.targetL h hL.hSR.tgt_mem_ids
    | cons wP0 wsP =>
      have hPC := hL.hPChain; rw [hps] at hPC
      obtain ⟨x, hxP, hxEq⟩ := hPC.left_mate_in_ids hL.hMidWire
      rw [hxEq]; exact hK1DisjP x hxP
  have hMidLNotK1 : hL.midL.notIn ((hL.topL :: hL.remIds) ++ hL.idsL) := by
    cases hns : hL.ns with
    | nil => have := hL.hNsLen; rw [hns] at this; simp at this
    | cons wN0 wsN =>
      have hNC := hL.hNChain; rw [hns] at hNC
      obtain ⟨x, hxN, hxEq⟩ := hNC.right_mate_in_ids hL.hMidWire
      rw [hxEq]; exact hK1DisjN x hxN
  have hTgtLNotK1 : (PortRef.cell hL.targetL 2).notIn ((hL.topL :: hL.remIds) ++ hL.idsL) := by
    simp only [PortRef.notIn, List.mem_append, List.mem_cons]
    rintro ((h | h) | h)
    · exact hL.hD_RemR hL.targetL (by simp [h]) hL.hSR.tgt_mem_ids
    · exact hL.hD_RemR hL.targetL (by simp [h]) hL.hSR.tgt_mem_ids
    · exact hL.hD_LR hL.targetL h hL.hSR.tgt_mem_ids
  have hbOutNotN : bOut ∉ hL.idsN := fun hm => hbOutNotAll (by simp [hm])
  have heOutNotN : eOut ∉ hL.idsN := fun hm => heOutNotAll (by simp [hm])
  have hNChain1 : NChain s1 (.cell bOut 0) hL.midR hL.ns hL.idsN :=
    hL.hNChain.relink_left hF1 hK1DisjN hMidRNotK1 hL.hSL.rung_wire hBPOut.h0 (by simp [PortRef.notIn, hbOutNotN])
  have hPChain1 : PChain s1 hL.midL (.cell hL.targetL 2) hL.ps hL.idsP :=
    hL.hPChain.frame hF1 hK1DisjP hMidLNotK1 hTgtLNotK1
  have hMidWire1 : HasWire s1 hL.midL hL.midR [] := hF1.2.2 _ _ _ hMidLNotK1 hMidRNotK1 hL.hMidWire
  -- Step 3: `soliton_pass_Nchain` (`4 * (k + 1)` steps, `k + 1` COMM words):
  have hAllLt : ∀ wN ∈ hL.ns, ValidWord wN ∧ ptLt (evalWord wN [0]) (evalWord wPNew [0]) := by
    intro wN hwN
    obtain ⟨stOpt, hTN, hEar⟩ := hL.hNsShape wN hwN
    refine ⟨hTN.1, ?_⟩
    rw [hTgtPNew.2.2.2]
    exact ptLt_of_isEarlierEval hEar
  have hTgtA'NotK3 : (PortRef.cell targetA' 2).notIn (bOut :: eOut :: hL.idsN) := by
    simp only [PortRef.notIn, List.mem_cons]
    rintro (rfl | rfl | hm)
    · exact hbOutNotAll (by simp [hSR1.tgt_mem_ids])
    · exact heOutNotAll (by simp [hSR1.tgt_mem_ids])
    · exact hD_NR_E targetA' hSR1.tgt_mem_ids (by simp [hm])
  have hMidRLt : hL.midR.ltBound st.nid := hL.hMidWire.2.2.1
  have hMidRNotK3 : hL.midR.notIn (bOut :: eOut :: hL.idsN) := by
    cases hMR : hL.midR with
    | root => trivial
    | cell rid _ =>
      rw [hMR] at hMidRLt
      have hMRO := hL.hMidROut; rw [hMR] at hMRO
      intro hm; simp at hm; rcases hm with rfl | rfl | hm'
      · simp [PortRef.ltBound] at hMidRLt; omega
      · simp [PortRef.ltBound] at hMidRLt; omega
      · exact hMRO hm'
  obtain ⟨s2, bPark, ePark, idsN', midBack, htr2, hs2_ts, hF2, hbParkOr, heParkOr,
          hidsN'Ge1, hbParkNotN', heParkNotN', hNChain2, hBPark, _⟩ :=
    soliton_pass_Nchain hTgtPNew.1 hAllLt hBPOut hNChain1 hbOutNotN heOutNotN hTgtA'NotK3 hMidRNotK3
  -- Relink `PChain1` left from `midL` to `bPark.0`, then `PChain.snoc` to append `wPNew`!
  have hK3DisjP : listDisj hL.idsP (bOut :: eOut :: hL.idsN) := fun z hz hm => by
    simp only [List.mem_cons] at hm
    rcases hm with rfl | rfl | hm'
    · exact hbOutNotAll (by simp [hz])
    · exact heOutNotAll (by simp [hz])
    · exact hL.hD_NP z hm' hz
  have hTgtLNotK3 : (PortRef.cell hL.targetL 2).notIn (bOut :: eOut :: hL.idsN) := by
    simp only [PortRef.notIn, List.mem_cons]
    rintro (h | h | hm)
    · exact hbOutNotAll (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (h ▸ hSL1.tgt_mem_ids))))))
    · exact heOutNotAll (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (h ▸ hSL1.tgt_mem_ids))))))
    · exact hD_NL_E hL.targetL hSL1.tgt_mem_ids (by simp [hm])
  have hbParkGeSt : st.nid ≤ bPark := hbParkOr.elim (fun h => h ▸ hbOutGe) (Nat.le_trans hF1.1)
  have heParkGeSt : st.nid ≤ ePark := heParkOr.elim (fun h => h ▸ heOutGe) (Nat.le_trans hF1.1)
  have hbParkNotP : bPark ∉ hL.idsP := fun hm => by have := hL.hPChain.ids_lt bPark hm; omega
  have heParkNotP : ePark ∉ hL.idsP := fun hm => by have := hL.hPChain.ids_lt ePark hm; omega
  have hPChain2a : PChain s2 (.cell bPark 0) (.cell hL.targetL 2) hL.ps hL.idsP :=
    hPChain1.relink_left hF2 hK3DisjP hTgtLNotK3 hMidWire1 hBPark.h0 (by simp [PortRef.notIn, hbParkNotP])
  have hMidBackInN' : ∃ x ∈ idsN', midBack = .cell x 1 := by
    cases hns : hL.ns with
    | nil => have := hL.hNsLen; rw [hns] at this; simp at this
    | cons wN0 wsN =>
      rw [hns] at hNChain2
      exact hNChain2.right_mate_in_ids hBPark.h1.symm
  have hMidBackNotPNew : midBack.notIn (hL.idsP ++ [bPark, ePark]) := by
    obtain ⟨x, hxN', hEq⟩ := hMidBackInN'
    rw [hEq]; simp only [PortRef.notIn, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro (hP | rfl | rfl)
    · have := hL.hPChain.ids_lt x hP; have := hidsN'Ge1 x hxN'; have := hF1.1; omega
    · exact hbParkNotN' hxN'
    · exact heParkNotN' hxN'
  have hTgtLNotPark : (PortRef.cell hL.targetL 2).notIn [bPark, ePark] := by
    simp only [PortRef.notIn, List.mem_cons, List.not_mem_nil, or_false]
    have hlt : hL.targetL < st.nid := hL.hSR.ids_lt hL.targetL hL.hSR.tgt_mem_ids
    rintro (rfl | rfl) <;> omega
  have hPChain2 : PChain s2 midBack (.cell hL.targetL 2) (hL.ps ++ [wPNew]) (hL.idsP ++ [bPark, ePark]) :=
    hPChain2a.snoc hBPark (fun hnil => hL.hPsNilMid hnil) hTgtLNotPark hMidBackNotPNew hbParkNotP heParkNotP
  -- Frame `topL`, `TowerStack`, `hSL1`, `hSR1` across `hF2`:
  have hK3Disj_KR : listDisj (hL.kRoot :: newTopL :: idsRest) (bOut :: eOut :: hL.idsN) := fun z hz hm => by
    simp only [List.mem_cons] at hm; rcases hm with rfl | rfl | hm'
    · exact hbOutNotAll (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hz)))))
    · exact heOutNotAll (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hz)))))
    · exact hD_KR_E z hz (by simp [hm'])
  have hK3Disj_NL : listDisj newIdsL (bOut :: eOut :: hL.idsN) := fun z hz hm => by
    simp only [List.mem_cons] at hm; rcases hm with rfl | rfl | hm'
    · exact hbOutNotAll (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz)))))
    · exact heOutNotAll (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz)))))
    · exact hD_NL_E z hz (by simp [hm'])
  have hK3Disj_NR : listDisj newIdsR (bOut :: eOut :: hL.idsN) := fun z hz hm => by
    simp only [List.mem_cons] at hm; rcases hm with rfl | rfl | hm'
    · exact hbOutNotAll (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz))))
    · exact heOutNotAll (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz))))
    · exact hD_NR_E z hz (by simp [hm'])
  have hK3Disj_PL : listDisj newParkedL (bOut :: eOut :: hL.idsN) := fun z hz hm => by
    simp only [List.mem_cons] at hm; rcases hm with rfl | rfl | hm'
    · exact hbOutNotAll (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz)))
    · exact heOutNotAll (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz)))
    · exact hNewP_Disj z (by simp [hz]) (by simp [hm'])
  have hK3Disj_PR : listDisj newParkedR (bOut :: eOut :: hL.idsN) := fun z hz hm => by
    simp only [List.mem_cons] at hm; rcases hm with rfl | rfl | hm'
    · exact hbOutNotAll (List.mem_append_left _ (List.mem_append_right _ hz))
    · exact heOutNotAll (List.mem_append_left _ (List.mem_append_right _ hz))
    · exact hNewP_Disj z (by simp [hz]) (by simp [hm'])
  have hStack2 : TowerStack s2 rem (.cell newTopL 0) [.neg (st.nextTs + 3)] topP' idsRest :=
    hStack1.frame hF2 (fun z hz => hK3Disj_KR z (by simp [hz])) (by simp [PortRef.notIn, hK3Disj_KR newTopL (by simp)])
  have hRoot2 : rem > 0 → HasWire s2 topP' (.cell hL.kRoot 0) [] := by
    intro hrem
    cases rem with
    | zero => exact False.elim (Nat.lt_irrefl 0 hrem)
    | succ rem' =>
      obtain ⟨tid, tp, hTopEq, hTopMem⟩ := hStack1.top_mem_ids
      have hTopNotK3 : topP'.notIn (bOut :: eOut :: hL.idsN) := by
        rw [hTopEq]; simp [PortRef.notIn, hK3Disj_KR tid (by simp [hTopMem])]
      exact hF2.2.2 _ _ _ hTopNotK3 (by simp [PortRef.notIn, hK3Disj_KR hL.kRoot (by simp)]) (hRoot1 hrem)
  obtain ⟨p2A', hp2A'⟩ := hNChain2.left_wire
  obtain ⟨p2L', hp2L'⟩ := hPChain2.right_wire
  have hAvEq : ∀ x, (x ∉ hL.rNs ++ hL.rPs ∧ x ≠ st.nextTs + 2) → x < s2.nextTs → x ∉ hL.rNs ++ (hL.rPs ++ [st.nextTs + 2]) := fun x hx _ hm => by
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with h1 | h2 | h3
    · exact hx.1 (List.mem_append_left _ h1)
    · exact hx.1 (List.mem_append_right _ h2)
    · exact hx.2 h3
  have hSL2 : Spine s2 (fun x => x ∉ hL.rNs ++ (hL.rPs ++ [st.nextTs + 2])) true false newSLTop hL.targetL p2L' newIdsL newParkedL (hL.us ++ [st.nextTs + 3]) :=
    (hSL1.relink_rung hF2 (by rw [hs2_ts]; exact Nat.le_refl _) hK3Disj_NL hK3Disj_PL hp2L').strengthen_avoid hAvEq
  have hSR2 : Spine s2 (fun x => x ∉ hL.rNs ++ (hL.rPs ++ [st.nextTs + 2])) false true newSRTop targetA' p2A' newIdsR newParkedR (hL.us ++ [st.nextTs + 3]) :=
    (hSR1.relink_rung hF2 (by rw [hs2_ts]; exact Nat.le_refl _) hK3Disj_NR hK3Disj_PR hp2A').strengthen_avoid hAvEq
  -- Verify `p2A'`, `p2L'` outside active spine/tower lists:
  have hNsNeNil : hL.ns ≠ [] := by intro h; have := hL.hNsLen; rw [h] at this; simp at this
  have hp2A'InN' : ∃ x ∈ idsN', p2A' = .cell x 0 := hNChain2.left_mate_in_ids hNsNeNil hp2A'
  have hp2L'InP' : ∃ x ∈ hL.idsP ++ [bPark, ePark], p2L' = .cell x 0 :=
    hPChain2.right_mate_in_ids (by simp) hp2L'
  -- Freshness bounds for `idsN'` (`≥ s1.nid`) and `idsP ++ [bPark, ePark]`:
  have hkLtSt : hL.kRoot < st.nid := (hL.hRoot (Nat.zero_lt_succ rem)).2.2.1
  have hD_All_N' : listDisj ((hL.kRoot :: newTopL :: idsRest) ++ newIdsL ++ newIdsR ++ newParkedL ++ newParkedR) idsN' := by
    intro z hz hm
    have hzGe := hidsN'Ge1 z hm
    simp only [List.mem_append] at hz
    rcases hz with (((hKR | hNL) | hNR) | hPL) | hPR
    · have := hF1.1; simp only [List.mem_cons] at hKR
      rcases hKR with rfl | rfl | hr
      · omega
      · omega
      · have := hRestLt z hr; omega
    · have := hNewLLt z hNL; omega
    · have := hNewRLt z hNR; omega
    · have := hSL1.parked_lt z hPL; omega
    · have := hSR1.parked_lt z hPR; omega
  have hParkNotS1Active : ∀ q, (q = bPark ∨ q = ePark) →
      q ∉ (hL.kRoot :: newTopL :: idsRest) ++ newIdsL ++ newIdsR ++ newParkedL ++ newParkedR := by
    intro q hq hm
    have hqNotB : q = bOut ∨ q = eOut ∨ s1.nid ≤ q := by
      rcases hq with rfl | rfl
      · rcases hbParkOr with rfl | h; exact Or.inl rfl; exact Or.inr (Or.inr h)
      · rcases heParkOr with rfl | h; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr h)
    rcases hqNotB with rfl | rfl | hge
    · exact hbOutNotAll (List.mem_append_left _ hm)
    · exact heOutNotAll (List.mem_append_left _ hm)
    · simp only [List.mem_append] at hm
      rcases hm with (((hKR | hNL) | hNR) | hPL) | hPR
      · have := hF1.1; simp only [List.mem_cons] at hKR
        rcases hKR with rfl | rfl | hr
        · omega
        · omega
        · have := hRestLt q hr; omega
      · have := hNewLLt q hNL; omega
      · have := hNewRLt q hNR; omega
      · have := hSL1.parked_lt q hPL; omega
      · have := hSR1.parked_lt q hPR; omega
  have hD_N'_P' : listDisj idsN' (hL.idsP ++ [bPark, ePark]) := fun z hz hm => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hP | rfl | rfl
    · have := hL.hPChain.ids_lt z hP; have := hidsN'Ge1 z hz; have := hF1.1; omega
    · exact hbParkNotN' hz
    · exact heParkNotN' hz
  -- Emitted trace words:
  let trNew := hL.ns.map (fun wN => catWord wPNew (invWord wN))
  have hStepsEq : 8 * k + 12 = (6 + 2 * hL.idsL.length) + 4 * hL.ns.length := by
    rw [hL.hLenL, hL.hNsLen]; simp; omega
  have htrAll : NetSteps st (8 * k + 12) trNew s2 := by
    rw [hStepsEq]
    simpa [trNew] using NetSteps.trans htr1 htr2
  have hDiag2 : ∀ (i : Nat) (hi1 : i + 1 < hL.ns.length) (hi2 : i < (hL.ps ++ [wPNew]).length),
      hL.ns[i + 1]'hi1 ++ invWord ((hL.ps ++ [wPNew])[i]'hi2) ∈ tr ++ trNew := by
    intro i hi1 hi2
    have hik : i < k := by have := hL.hNsLen; omega
    have hiP : i < hL.ps.length := by rw [hL.hPsLen]; exact hik
    rw [List.getElem_append_left hiP]
    exact List.mem_append_left trNew (hL.hDiag i hi1 hiP)
  have hUpper2 : ∀ (i j : Nat) (hij : i < j) (hi1 : i + 1 < hL.ns.length) (hj : j < (hL.ps ++ [wPNew]).length),
      (hL.ps ++ [wPNew])[j]'hj ++ invWord (hL.ns[i + 1]'hi1) ∈ tr ++ trNew := by
    intro i j hij hi1 hj
    by_cases hjP : j < hL.ps.length
    · rw [List.getElem_append_left hjP]
      exact List.mem_append_left trNew (hL.hUpper i j hij hi1 hjP)
    · have hjEq : j = hL.ps.length := by simp at hj; omega
      have hget : (hL.ps ++ [wPNew])[j]'hj = wPNew := by subst hjEq; simp
      rw [hget]
      have hwNMem : hL.ns[i + 1]'hi1 ∈ hL.ns := List.getElem_mem hi1
      obtain ⟨_, hTN, _⟩ := hL.hNsShape _ hwNMem
      rcases hTgtPNew with ⟨_, hRedP, ⟨uP, heqP⟩, _⟩
      rcases hTN with ⟨_, hRedN, ⟨uN, tau, htau, heqN⟩, _⟩
      have hcat := (catWord_P_invN hRedP hRedN heqP heqN htau).1
      exact List.mem_append_right tr (List.mem_map.mpr ⟨hL.ns[i + 1]'hi1, hwNMem, hcat⟩)
  refine ⟨s2, trNew, {
    topL := newTopL, kRoot := hL.kRoot, pPrev := st.nextTs, qPrev := st.nextTs + 1, uPrev := st.nextTs + 3,
    topP := topP', remIds := idsRest, sLTop := newSLTop, sRTop := newSRTop,
    targetA := targetA', targetL := hL.targetL, p2A := p2A', p2L := p2L',
    idsL := newIdsL, parkedL := newParkedL, idsR := newIdsR, parkedR := newParkedR,
    us := hL.us ++ [st.nextTs + 3], midL := midBack, midR := .cell bPark 1,
    ns := hL.ns, idsN := idsN', ps := hL.ps ++ [wPNew], idsP := hL.idsP ++ [bPark, ePark],
    rNs := hL.rNs, rPs := hL.rPs ++ [st.nextTs + 2],
    hPrev := ⟨by have := hL.hPrev; omega, rfl, by omega, by rw [hs2_ts]; omega⟩,
    hRsLt := fun x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with h1 | h2 | rfl
      · have := hL.hRsLt x (List.mem_append_left _ h1); rw [hs2_ts]; omega
      · have := hL.hRsLt x (List.mem_append_right _ h2); rw [hs2_ts]; omega
      · have := hL.hPrev; rw [hs2_ts]; omega,
    hRsNodup := by
      rw [← List.append_assoc]
      exact list_nodup_append_singleton hL.hRsNodup (fun hm => by have := hL.hRsLt _ hm; omega),
    hPrevNotRs := ⟨
      fun hm => by simp only [List.mem_append, List.mem_singleton] at hm; rcases hm with h1 | h2 | h3; exact absurd (hL.hRsLt _ (List.mem_append_left _ h1)) (by omega); exact absurd (hL.hRsLt _ (List.mem_append_right _ h2)) (by omega); omega,
      fun hm => by simp only [List.mem_append, List.mem_singleton] at hm; rcases hm with h1 | h2 | h3; exact absurd (hL.hRsLt _ (List.mem_append_left _ h1)) (by omega); exact absurd (hL.hRsLt _ (List.mem_append_right _ h2)) (by omega); omega,
      fun hm => by simp only [List.mem_append, List.mem_singleton] at hm; rcases hm with h1 | h2 | h3; exact absurd (hL.hRsLt _ (List.mem_append_left _ h1)) (by omega); exact absurd (hL.hRsLt _ (List.mem_append_right _ h2)) (by omega); omega⟩,
    hTopN := hF2.2.1 _ _ (hK3Disj_KR newTopL (by simp)) hnTop1,
    hTopL := hF2.2.2 _ _ _ (by simp [PortRef.notIn, hK3Disj_KR newTopL (by simp)])
               (by simp [PortRef.notIn, hK3Disj_NL newSLTop hSL1.top_mem_ids]) hwTopL1,
    hTopR := hF2.2.2 _ _ _ (by simp [PortRef.notIn, hK3Disj_KR newTopL (by simp)])
               (by simp [PortRef.notIn, hK3Disj_NR newSRTop hSR1.top_mem_ids]) hwTopR1,
    hStack := hStack2, hRoot := hRoot2, hSL := hSL2, hSR := hSR2,
    hLenL := by rw [hlenL1, hL.hLenR]; simp,
    hLenR := by rw [hlenR1, hL.hLenL]; simp,
    hNChain := hNChain2, hPChain := hPChain2, hMidWire := hBPark.h1.symm,
    hMidLOut := hMidBackNotPNew, hMidROut := by simp [PortRef.notIn, hbParkNotN'],
    hPsNilMid := fun h => by simp at h,
    hNsLen := hL.hNsLen, hPsLen := by simp [hL.hPsLen], hRNsLen := hL.hRNsLen, hRPsLen := by simp [hL.hRPsLen],
    hTrLen := by
      simp [trNew, hL.hTrLen, hL.hNsLen]
      have hmul : k * (k + 1) + (k + 1) = (k + 1) * (k + 1) := by rw [Nat.succ_mul]
      exact hmul,
    hNsShape := fun w hw => by
      obtain ⟨stOpt, hTN, hEar⟩ := hL.hNsShape w hw
      exact ⟨stOpt, hTN, isEarlierEval_append hEar⟩,
    hPsShape := fun w hw => by
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with hOld | rfl
      · obtain ⟨pref, uO, qO, hTP, hEar⟩ := hL.hPsShape w hOld
        exact ⟨pref, uO, qO, hTP, isEarlierEval_append hEar⟩
      · exact ⟨hL.us, st.nextTs + 3, st.nextTs + 1, hTgtPNew,
          by rw [hTgtPNew.2.2.2]; exact isEarlierEval_new⟩,
    hNsMark := fun i hi1 hi2 => by
      obtain ⟨q, suf, heq, hqAv, hqLt, hsuf⟩ := hL.hNsMark i hi1 hi2
      refine ⟨q, suf, heq, ?_, by rw [hs2_ts]; omega, fun a ha => ⟨?_, by have := (hsuf a ha).2; rw [hs2_ts]; omega⟩⟩
      · exact hAvEq q ⟨hqAv, by omega⟩ (by rw [hs2_ts]; omega)
      · exact hAvEq a.idx ⟨(hsuf a ha).1, by have := (hsuf a ha).2; omega⟩ (by have := (hsuf a ha).2; rw [hs2_ts]; omega),
    hPsMark := fun j hj1 hj2 => by
      by_cases hjP : j < hL.ps.length
      · have hjR : j < hL.rPs.length := by have := hL.hPsLen; have := hL.hRPsLen; omega
        rw [List.getElem_append_left hjP, List.getElem_append_left hjR]
        obtain ⟨q, suf, heq, hqAv, hqLt, hsuf⟩ := hL.hPsMark j hjP hjR
        refine ⟨q, suf, heq, ?_, by rw [hs2_ts]; omega, fun a ha => ⟨?_, by have := (hsuf a ha).2; rw [hs2_ts]; omega⟩⟩
        · exact hAvEq q ⟨hqAv, by omega⟩ (by rw [hs2_ts]; omega)
        · exact hAvEq a.idx ⟨(hsuf a ha).1, by have := (hsuf a ha).2; omega⟩ (by have := (hsuf a ha).2; rw [hs2_ts]; omega)
      · have hjEqP : j = hL.ps.length := by simp at hj1; omega
        have hjEqR : j = hL.rPs.length := by have := hL.hPsLen; have := hL.hRPsLen; omega
        have hgP : (hL.ps ++ [wPNew])[j]'hj1 = wPNew := by subst hjEqP; simp
        have hgR : (hL.rPs ++ [st.nextTs + 2])[j]'hj2 = st.nextTs + 2 := by subst hjEqR; simp
        rw [hgP, hgR]
        rcases hMarkPNew with ⟨suf, heq, hqAv, hqLt, hsuf⟩
        exact ⟨st.nextTs + 1, suf, heq, hAvEq _ hqAv (by rw [hs2_ts]; exact hqLt), by rw [hs2_ts]; exact hqLt,
          fun a ha => ⟨hAvEq _ (hsuf a ha).1 (by rw [hs2_ts]; exact (hsuf a ha).2), by rw [hs2_ts]; exact (hsuf a ha).2⟩⟩,
    hDiag := hDiag2, hUpper := hUpper2,
    hkNotRem := hkNotRest, hkNeTop := hkNeNewTop,
    hD_RemL := hD_KR_NL, hD_RemR := hD_KR_NR,
    hD_RemN := fun z hz hm => hD_All_N' z (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hz)))) hm,
    hD_RemP := fun z hz hm => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hP | hb | he
      · exact hD_KR_E z hz (by simp [hP])
      · rw [hb] at hz; exact hParkNotS1Active bPark (Or.inl rfl) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hz))))
      · rw [he] at hz; exact hParkNotS1Active ePark (Or.inr rfl) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hz)))),
    hD_LR := hD_NL_NR,
    hD_LN := fun z hz hm => hD_All_N' z (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz)))) hm,
    hD_LP := fun z hz hm => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hP | hb | he
      · exact hD_NL_E z hz (by simp [hP])
      · rw [hb] at hz; exact hParkNotS1Active bPark (Or.inl rfl) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz))))
      · rw [he] at hz; exact hParkNotS1Active ePark (Or.inr rfl) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz)))),
    hD_RN := fun z hz hm => hD_All_N' z (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz))) hm,
    hD_RP := fun z hz hm => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hP | hb | he
      · exact hD_NR_E z hz (by simp [hP])
      · rw [hb] at hz; exact hParkNotS1Active bPark (Or.inl rfl) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz)))
      · rw [he] at hz; exact hParkNotS1Active ePark (Or.inr rfl) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz))),
    hD_NP := hD_N'_P',
    hP_Disj := fun z hz hm => by
      simp only [List.mem_append] at hm
      rcases hm with (((hKR | hNL) | hNR) | hN') | hP'
      · exact hNewP_Disj z hz (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hKR)))
      · exact hNewP_Disj z hz (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hNL)))
      · exact hNewP_Disj z hz (List.mem_append_left _ (List.mem_append_right _ hNR))
      · exact hD_All_N' z (by simp only [List.mem_append] at hz; rcases hz with h | h; exact List.mem_append_left _ (List.mem_append_right _ h); exact List.mem_append_right _ h) hN'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP'
        rcases hP' with hP | hb | he
        · exact hNewP_Disj z hz (List.mem_append_right _ (List.mem_append_right _ hP))
        · rw [hb] at hz; exact hParkNotS1Active bPark (Or.inl rfl) (by simp only [List.mem_append] at hz; rcases hz with h | h; exact List.mem_append_left _ (List.mem_append_right _ h); exact List.mem_append_right _ h)
        · rw [he] at hz; exact hParkNotS1Active ePark (Or.inr rfl) (by simp only [List.mem_append] at hz; rcases hz with h | h; exact List.mem_append_left _ (List.mem_append_right _ h); exact List.mem_append_right _ h),
    hp2A_Out := by
      obtain ⟨x, hxN', hEq⟩ := hp2A'InN'
      rw [hEq]; simp only [PortRef.notIn, List.mem_append]
      rintro ((hKR | hNL) | hNR)
      · exact hD_All_N' x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hKR)))) hxN'
      · exact hD_All_N' x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hNL)))) hxN'
      · exact hD_All_N' x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hNR))) hxN',
    hp2L_Out := by
      obtain ⟨x, hxP', hEq⟩ := hp2L'InP'
      rw [hEq]; simp only [PortRef.notIn, List.mem_append]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hxP'
      rintro ((hKR | hNL) | hNR)
      · rcases hxP' with hP | hb | he
        · exact hD_KR_E x hKR (by simp [hP])
        · rw [hb] at hKR; exact hParkNotS1Active bPark (Or.inl rfl) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hKR))))
        · rw [he] at hKR; exact hParkNotS1Active ePark (Or.inr rfl) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hKR))))
      · rcases hxP' with hP | hb | he
        · exact hD_NL_E x hNL (by simp [hP])
        · rw [hb] at hNL; exact hParkNotS1Active bPark (Or.inl rfl) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hNL))))
        · rw [he] at hNL; exact hParkNotS1Active ePark (Or.inr rfl) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hNL))))
      · rcases hxP' with hP | hb | he
        · exact hD_NR_E x hNR (by simp [hP])
        · rw [hb] at hNR; exact hParkNotS1Active bPark (Or.inl rfl) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hNR)))
        · rw [he] at hNR; exact hParkNotS1Active ePark (Or.inr rfl) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hNR))) }, htrAll, by simp [trNew, hL.hNsLen]⟩
theorem stage_odd_to_even {st : NetState} {rem k : Nat} {tr : List Word}
    (hL : LadderState st (rem + 1) k false tr) :
    ∃ (st' : NetState) (trNew : List Word) (_ : LadderState st' rem (k + 1) true (tr ++ trNew)),
      NetSteps st (8 * k + 14) trNew st' ∧
      trNew.length = k + 1 := by
  have hExtLt : ∀ x ∈ hL.idsN ++ hL.idsP, x < st.nid := fun x hx => by
    simp only [List.mem_append] at hx
    rcases hx with hN | hP
    · exact hL.hNChain.ids_lt x hN
    · exact hL.hPChain.ids_lt x hP
  have hP_Disj_ext : listDisj (hL.parkedL ++ hL.parkedR)
      ((hL.kRoot :: hL.topL :: hL.remIds) ++ hL.idsL ++ hL.idsR ++ (hL.idsN ++ hL.idsP)) :=
    fun z hz hm => hL.hP_Disj z hz (by simpa [List.append_assoc] using hm)
  -- Step 1+2: `attach_and_walk` (`6 + 2 * (2k + 2) = 4k + 10` steps, 0 COMMs):
  obtain ⟨s1, newTopL, newSLTop, newSRTop, targetL', bOut, eOut, topP', idsRest,
          newIdsL, newParkedL, newIdsR, newParkedR,
          htr1, hs1_ts, hF1, hRestSub, hNewTopRem, hNewTopNotKRest,
          hnTop1, hwTopL1, hwTopR1, hStack1, hRoot1, hSL1, hSR1, hExit1,
          hlenL1, hlenR1, hkNotRest, hkNeNewTop,
          hD_KR_NL, hD_KR_NR, hD_KR_E, hD_NL_NR, hD_NL_E, hD_NR_E, hNewP_Disj,
          hbOutNotAll, heOutNotAll, hbOutGe, heOutGe, hp2A_Final,
          hRestLt, hNewTopLt, hNewLLt, hNewRLt⟩ :=
    attach_and_walk (endIsA := false) hL.hPrev hL.hRsLt hL.hPrevNotRs hL.hTopN hL.hTopL hL.hTopR hL.hStack
      (hL.hRoot (Nat.zero_lt_succ rem)) hL.hSL hL.hSR hL.hkNotRem hL.hkNeTop
      hL.hD_RemL hL.hD_RemR
      (fun z hz hm => by simp at hm; rcases hm with h | h; exact hL.hD_RemN z hz h; exact hL.hD_RemP z hz h)
      hL.hD_LR
      (fun z hz hm => by simp at hm; rcases hm with h | h; exact hL.hD_LN z hz h; exact hL.hD_LP z hz h)
      (fun z hz hm => by simp at hm; rcases hm with h | h; exact hL.hD_RN z hz h; exact hL.hD_RP z hz h)
      hP_Disj_ext hL.hp2L_Out hL.hp2A_Out hExtLt
  rcases hExit1 with ⟨wNNew, hBNOut, hTgtNNew, hMarkNNew⟩
  -- Relink `PChain` right from `targetL.2` to `bOut.0`, and frame `NChain` + `midWire` to `s1`:
  have hK1DisjN : listDisj hL.idsN ((hL.topL :: hL.remIds) ++ hL.idsL) := fun z hz hm => by
    simp only [List.mem_append, List.mem_cons] at hm
    rcases hm with (rfl | hR) | hL'
    · exact hL.hD_RemN hL.topL (by simp) hz
    · exact hL.hD_RemN z (by simp [hR]) hz
    · exact hL.hD_LN z hL' hz
  have hK1DisjP : listDisj hL.idsP ((hL.topL :: hL.remIds) ++ hL.idsL) := fun z hz hm => by
    simp only [List.mem_append, List.mem_cons] at hm
    rcases hm with (rfl | hR) | hL'
    · exact hL.hD_RemP hL.topL (by simp) hz
    · exact hL.hD_RemP z (by simp [hR]) hz
    · exact hL.hD_LP z hL' hz
  have hMidRNotK1 : hL.midR.notIn ((hL.topL :: hL.remIds) ++ hL.idsL) := by
    cases hps : hL.ps with
    | nil => have := hL.hPsLen; rw [hps] at this; simp at this
    | cons wP0 wsP =>
      have hPC := hL.hPChain; rw [hps] at hPC
      obtain ⟨x, hxP, hxEq⟩ := hPC.left_mate_in_ids hL.hMidWire
      rw [hxEq]; exact hK1DisjP x hxP
  have hMidLNotK1 : hL.midL.notIn ((hL.topL :: hL.remIds) ++ hL.idsL) := by
    cases hns : hL.ns with
    | nil => have := hL.hNsLen; rw [hns] at this; simp at this
    | cons wN0 wsN =>
      have hNC := hL.hNChain; rw [hns] at hNC
      obtain ⟨x, hxN, hxEq⟩ := hNC.right_mate_in_ids hL.hMidWire
      rw [hxEq]; exact hK1DisjN x hxN
  have hTgtANotK1 : (PortRef.cell hL.targetA 2).notIn ((hL.topL :: hL.remIds) ++ hL.idsL) := by
    simp only [PortRef.notIn, List.mem_append, List.mem_cons]
    rintro ((h | h) | h)
    · exact hL.hD_RemR hL.targetA (by simp [h]) hL.hSR.tgt_mem_ids
    · exact hL.hD_RemR hL.targetA (by simp [h]) hL.hSR.tgt_mem_ids
    · exact hL.hD_LR hL.targetA h hL.hSR.tgt_mem_ids
  have hbOutNotP : bOut ∉ hL.idsP := fun hm => hbOutNotAll (by simp [hm])
  have heOutNotP : eOut ∉ hL.idsP := fun hm => heOutNotAll (by simp [hm])
  have hPChain1 : PChain s1 hL.midL (.cell bOut 0) hL.ps hL.idsP :=
    hL.hPChain.relink_right hF1 hK1DisjP hMidLNotK1 hL.hSL.rung_wire hBNOut.h0 (by simp [PortRef.notIn, hbOutNotP])
  have hNChain1 : NChain s1 (.cell hL.targetA 2) hL.midR hL.ns hL.idsN :=
    hL.hNChain.frame hF1 hK1DisjN hTgtANotK1 hMidRNotK1
  have hMidWire1 : HasWire s1 hL.midL hL.midR [] := hF1.2.2 _ _ _ hMidLNotK1 hMidRNotK1 hL.hMidWire
  -- Step 3: `soliton_pass_Pchain` (`4 * (k + 1)` steps, `k + 1` COMM words):
  have hAllLt : ∀ wP ∈ hL.ps, ValidWord wP ∧ ptLt (evalWord wP [0]) (evalWord wNNew [0]) := by
    intro wP hwP
    obtain ⟨pref, uO, qO, hTP, hEar⟩ := hL.hPsShape wP hwP
    refine ⟨hTP.1, ?_⟩
    rw [hTgtNNew.2.2.2]
    exact ptLt_of_isEarlierEval hEar
  have hTgtL'NotK3 : (PortRef.cell targetL' 2).notIn (bOut :: eOut :: hL.idsP) := by
    simp only [PortRef.notIn, List.mem_cons]
    rintro (rfl | rfl | hm)
    · exact hbOutNotAll (by simp [hSR1.tgt_mem_ids])
    · exact heOutNotAll (by simp [hSR1.tgt_mem_ids])
    · exact hD_NR_E targetL' hSR1.tgt_mem_ids (by simp [hm])
  have hMidLLt : hL.midL.ltBound st.nid := hL.hMidWire.2.1
  have hMidLNotK3 : hL.midL.notIn (bOut :: eOut :: hL.idsP) := by
    cases hML : hL.midL with
    | root => trivial
    | cell lid _ =>
      rw [hML] at hMidLLt
      have hMLO := hL.hMidLOut; rw [hML] at hMLO
      intro hm; simp at hm; rcases hm with rfl | rfl | hm'
      · simp [PortRef.ltBound] at hMidLLt; omega
      · simp [PortRef.ltBound] at hMidLLt; omega
      · exact hMLO hm'
  obtain ⟨s2, bPark, ePark, idsP', midBack, htr2, hs2_ts, hF2, hbParkOr, heParkOr,
          hidsP'Ge1, hbParkNotP', heParkNotP', hPChain2, hBNPark, _⟩ :=
    soliton_pass_Pchain hTgtNNew.1 hAllLt hBNOut hPChain1 hbOutNotP heOutNotP hMidLNotK3 hTgtL'NotK3
  -- Relink `NChain1` right from `midR` to `bPark.0`, then `NChain.snoc` to append `wNNew`!
  have hK3DisjN : listDisj hL.idsN (bOut :: eOut :: hL.idsP) := fun z hz hm => by
    simp only [List.mem_cons] at hm
    rcases hm with rfl | rfl | hm'
    · exact hbOutNotAll (by simp [hz])
    · exact heOutNotAll (by simp [hz])
    · exact hL.hD_NP z hz hm'
  have hTgtANotK3 : (PortRef.cell hL.targetA 2).notIn (bOut :: eOut :: hL.idsP) := by
    simp only [PortRef.notIn, List.mem_cons]
    rintro (h | h | hm)
    · exact hbOutNotAll (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (h ▸ hSL1.tgt_mem_ids))))))
    · exact heOutNotAll (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (h ▸ hSL1.tgt_mem_ids))))))
    · exact hD_NL_E hL.targetA hSL1.tgt_mem_ids (by simp [hm])
  have hbParkGeSt : st.nid ≤ bPark := hbParkOr.elim (fun h => h ▸ hbOutGe) (Nat.le_trans hF1.1)
  have heParkGeSt : st.nid ≤ ePark := heParkOr.elim (fun h => h ▸ heOutGe) (Nat.le_trans hF1.1)
  have hbParkNotN : bPark ∉ hL.idsN := fun hm => by have := hL.hNChain.ids_lt bPark hm; omega
  have heParkNotN : ePark ∉ hL.idsN := fun hm => by have := hL.hNChain.ids_lt ePark hm; omega
  have hNChain2a : NChain s2 (.cell hL.targetA 2) (.cell bPark 0) hL.ns hL.idsN :=
    hNChain1.relink_right hF2 hK3DisjN hTgtANotK3 hMidWire1 hBNPark.h0.symm (by simp [PortRef.notIn, hbParkNotN])
  have hMidBackInP' : ∃ x ∈ idsP', midBack = .cell x 1 := by
    cases hps : hL.ps with
    | nil => have := hL.hPsLen; rw [hps] at this; simp at this
    | cons wP0 wsP =>
      rw [hps] at hPChain2
      exact hPChain2.left_mate_in_ids hBNPark.h1
  have hMidBackNotNNew : midBack.notIn (hL.idsN ++ [bPark, ePark]) := by
    obtain ⟨x, hxP', hEq⟩ := hMidBackInP'
    rw [hEq]; simp only [PortRef.notIn, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro (hN | rfl | rfl)
    · have := hL.hNChain.ids_lt x hN; have := hidsP'Ge1 x hxP'; have := hF1.1; omega
    · exact hbParkNotP' hxP'
    · exact heParkNotP' hxP'
  have hTgtANotPark : (PortRef.cell hL.targetA 2).notIn [bPark, ePark] := by
    simp only [PortRef.notIn, List.mem_cons, List.not_mem_nil, or_false]
    have hlt : hL.targetA < st.nid := hL.hSR.ids_lt hL.targetA hL.hSR.tgt_mem_ids
    rintro (rfl | rfl) <;> omega
  have hNsNeNil : hL.ns ≠ [] := by intro h; have := hL.hNsLen; rw [h] at this; simp at this
  have hNChain2 : NChain s2 (.cell hL.targetA 2) midBack (hL.ns ++ [wNNew]) (hL.idsN ++ [bPark, ePark]) :=
    hNChain2a.snoc hBNPark (fun hnil => False.elim (hNsNeNil hnil)) hTgtANotPark hMidBackNotNNew hbParkNotN heParkNotN
  -- Frame `topL`, `TowerStack`, `hSL1`, `hSR1` across `hF2`:
  have hK3Disj_KR : listDisj (hL.kRoot :: newTopL :: idsRest) (bOut :: eOut :: hL.idsP) := fun z hz hm => by
    simp only [List.mem_cons] at hm; rcases hm with rfl | rfl | hm'
    · exact hbOutNotAll (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hz)))))
    · exact heOutNotAll (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hz)))))
    · exact hD_KR_E z hz (by simp [hm'])
  have hK3Disj_NL : listDisj newIdsL (bOut :: eOut :: hL.idsP) := fun z hz hm => by
    simp only [List.mem_cons] at hm; rcases hm with rfl | rfl | hm'
    · exact hbOutNotAll (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz)))))
    · exact heOutNotAll (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz)))))
    · exact hD_NL_E z hz (by simp [hm'])
  have hK3Disj_NR : listDisj newIdsR (bOut :: eOut :: hL.idsP) := fun z hz hm => by
    simp only [List.mem_cons] at hm; rcases hm with rfl | rfl | hm'
    · exact hbOutNotAll (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz))))
    · exact heOutNotAll (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz))))
    · exact hD_NR_E z hz (by simp [hm'])
  have hK3Disj_PL : listDisj newParkedL (bOut :: eOut :: hL.idsP) := fun z hz hm => by
    simp only [List.mem_cons] at hm; rcases hm with rfl | rfl | hm'
    · exact hbOutNotAll (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz)))
    · exact heOutNotAll (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz)))
    · exact hNewP_Disj z (by simp [hz]) (by simp [hm'])
  have hK3Disj_PR : listDisj newParkedR (bOut :: eOut :: hL.idsP) := fun z hz hm => by
    simp only [List.mem_cons] at hm; rcases hm with rfl | rfl | hm'
    · exact hbOutNotAll (List.mem_append_left _ (List.mem_append_right _ hz))
    · exact heOutNotAll (List.mem_append_left _ (List.mem_append_right _ hz))
    · exact hNewP_Disj z (by simp [hz]) (by simp [hm'])
  have hStack2 : TowerStack s2 rem (.cell newTopL 0) [.neg (st.nextTs + 3)] topP' idsRest :=
    hStack1.frame hF2 (fun z hz => hK3Disj_KR z (by simp [hz])) (by simp [PortRef.notIn, hK3Disj_KR newTopL (by simp)])
  have hRoot2 : rem > 0 → HasWire s2 topP' (.cell hL.kRoot 0) [] := by
    intro hrem
    cases rem with
    | zero => exact False.elim (Nat.lt_irrefl 0 hrem)
    | succ rem' =>
      obtain ⟨tid, tp, hTopEq, hTopMem⟩ := hStack1.top_mem_ids
      have hTopNotK3 : topP'.notIn (bOut :: eOut :: hL.idsP) := by
        rw [hTopEq]; simp [PortRef.notIn, hK3Disj_KR tid (by simp [hTopMem])]
      exact hF2.2.2 _ _ _ hTopNotK3 (by simp [PortRef.notIn, hK3Disj_KR hL.kRoot (by simp)]) (hRoot1 hrem)
  obtain ⟨p2A', hp2A'⟩ := hNChain2.left_wire
  obtain ⟨p2L', hp2L'⟩ := hPChain2.right_wire
  have hAvEq : ∀ x, (x ∉ hL.rNs ++ hL.rPs ∧ x ≠ st.nextTs + 2) → x < s2.nextTs → x ∉ (hL.rNs ++ [st.nextTs + 2]) ++ hL.rPs := fun x hx _ hm => by
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with (h1 | h3) | h2
    · exact hx.1 (List.mem_append_left _ h1)
    · exact hx.2 h3
    · exact hx.1 (List.mem_append_right _ h2)
  have hSL2 : Spine s2 (fun x => x ∉ (hL.rNs ++ [st.nextTs + 2]) ++ hL.rPs) true true newSLTop hL.targetA p2A' newIdsL newParkedL (hL.us ++ [st.nextTs + 3]) :=
    (hSL1.relink_rung hF2 (by rw [hs2_ts]; exact Nat.le_refl _) hK3Disj_NL hK3Disj_PL hp2A').strengthen_avoid hAvEq
  have hSR2 : Spine s2 (fun x => x ∉ (hL.rNs ++ [st.nextTs + 2]) ++ hL.rPs) false false newSRTop targetL' p2L' newIdsR newParkedR (hL.us ++ [st.nextTs + 3]) :=
    (hSR1.relink_rung hF2 (by rw [hs2_ts]; exact Nat.le_refl _) hK3Disj_NR hK3Disj_PR hp2L').strengthen_avoid hAvEq
  have hPsNeNil : hL.ps ≠ [] := by intro h; have := hL.hPsLen; rw [h] at this; simp at this
  have hp2A'InN' : ∃ x ∈ hL.idsN ++ [bPark, ePark], p2A' = .cell x 0 :=
    hNChain2.left_mate_in_ids (by simp) hp2A'
  have hp2L'InP' : ∃ x ∈ idsP', p2L' = .cell x 0 := hPChain2.right_mate_in_ids hPsNeNil hp2L'
  have hkLtSt : hL.kRoot < st.nid := (hL.hRoot (Nat.zero_lt_succ rem)).2.2.1
  have hD_All_P' : listDisj ((hL.kRoot :: newTopL :: idsRest) ++ newIdsL ++ newIdsR ++ newParkedL ++ newParkedR) idsP' := by
    intro z hz hm
    have hzGe := hidsP'Ge1 z hm
    simp only [List.mem_append] at hz
    rcases hz with (((hKR | hNL) | hNR) | hPL) | hPR
    · have := hF1.1; simp only [List.mem_cons] at hKR
      rcases hKR with rfl | rfl | hr
      · omega
      · omega
      · have := hRestLt z hr; omega
    · have := hNewLLt z hNL; omega
    · have := hNewRLt z hNR; omega
    · have := hSL1.parked_lt z hPL; omega
    · have := hSR1.parked_lt z hPR; omega
  have hParkNotS1Active : ∀ q, (q = bPark ∨ q = ePark) →
      q ∉ (hL.kRoot :: newTopL :: idsRest) ++ newIdsL ++ newIdsR ++ newParkedL ++ newParkedR := by
    intro q hq hm
    have hqNotB : q = bOut ∨ q = eOut ∨ s1.nid ≤ q := by
      rcases hq with rfl | rfl
      · rcases hbParkOr with rfl | h; exact Or.inl rfl; exact Or.inr (Or.inr h)
      · rcases heParkOr with rfl | h; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr h)
    rcases hqNotB with rfl | rfl | hge
    · exact hbOutNotAll (List.mem_append_left _ hm)
    · exact heOutNotAll (List.mem_append_left _ hm)
    · simp only [List.mem_append] at hm
      rcases hm with (((hKR | hNL) | hNR) | hPL) | hPR
      · have := hF1.1; simp only [List.mem_cons] at hKR
        rcases hKR with rfl | rfl | hr
        · omega
        · omega
        · have := hRestLt q hr; omega
      · have := hNewLLt q hNL; omega
      · have := hNewRLt q hNR; omega
      · have := hSL1.parked_lt q hPL; omega
      · have := hSR1.parked_lt q hPR; omega
  have hD_N'_P' : listDisj (hL.idsN ++ [bPark, ePark]) idsP' := fun z hz hm => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with hN | rfl | rfl
    · have := hL.hNChain.ids_lt z hN; have := hidsP'Ge1 z hm; have := hF1.1; omega
    · exact hbParkNotP' hm
    · exact heParkNotP' hm
  let trNew := hL.ps.map (fun wP => invWord (catWord wP (invWord wNNew)))
  have hStepsEq : 8 * k + 14 = (6 + 2 * hL.idsL.length) + 4 * hL.ps.length := by
    rw [hL.hLenL, hL.hPsLen]; simp; omega
  have htrAll : NetSteps st (8 * k + 14) trNew s2 := by
    rw [hStepsEq]
    simpa [trNew] using NetSteps.trans htr1 htr2
  have hDiag2 : ∀ (i : Nat) (hi1 : i + 1 < (hL.ns ++ [wNNew]).length) (hi2 : i < hL.ps.length),
      (hL.ns ++ [wNNew])[i + 1]'hi1 ++ invWord (hL.ps[i]'hi2) ∈ tr ++ trNew := by
    intro i hi1 hi2
    by_cases hiN : i + 1 < hL.ns.length
    · rw [List.getElem_append_left hiN]
      exact List.mem_append_left trNew (hL.hDiag i hiN hi2)
    · have hiEq : i + 1 = hL.ns.length := by simp at hi1; omega
      have hget : (hL.ns ++ [wNNew])[i + 1]'hi1 = wNNew := by
        rw [List.getElem_append_right (by omega : hL.ns.length ≤ i + 1)]
        simp [hiEq]
      rw [hget]
      have hwPMem : hL.ps[i]'hi2 ∈ hL.ps := List.getElem_mem hi2
      obtain ⟨_, _, _, hTP, _⟩ := hL.hPsShape _ hwPMem
      rcases hTP with ⟨_, hRedP, ⟨uP, heqP⟩, _⟩
      rcases hTgtNNew with ⟨_, hRedN, ⟨uN, tau, htau, heqN⟩, _⟩
      have hcat := (catWord_P_invN hRedP hRedN heqP heqN htau).2
      exact List.mem_append_right tr (List.mem_map.mpr ⟨hL.ps[i]'hi2, hwPMem, hcat⟩)
  have hUpper2 : ∀ (i j : Nat) (hij : i < j) (hi1 : i + 1 < (hL.ns ++ [wNNew]).length) (hj : j < hL.ps.length),
      hL.ps[j]'hj ++ invWord ((hL.ns ++ [wNNew])[i + 1]'hi1) ∈ tr ++ trNew := by
    intro i j hij hi1 hj
    have hiN : i + 1 < hL.ns.length := by
      have h1 := hL.hNsLen; have h2 := hL.hPsLen; simp at h2; omega
    rw [List.getElem_append_left hiN]
    exact List.mem_append_left trNew (hL.hUpper i j hij hiN hj)
  have hTrLen2 : (tr ++ trNew).length = (k + 1) * (k + 1 + 1) := by
    rw [List.length_append, List.length_map, hL.hTrLen, hL.hPsLen]
    simp only [Bool.false_eq_true, ite_false, Nat.mul_succ, Nat.add_assoc]
  refine ⟨s2, trNew, {
    topL := newTopL, kRoot := hL.kRoot, pPrev := st.nextTs, qPrev := st.nextTs + 1, uPrev := st.nextTs + 3,
    topP := topP', remIds := idsRest, sLTop := newSLTop, sRTop := newSRTop,
    targetA := hL.targetA, targetL := targetL', p2A := p2A', p2L := p2L',
    idsL := newIdsL, parkedL := newParkedL, idsR := newIdsR, parkedR := newParkedR,
    us := hL.us ++ [st.nextTs + 3], midL := .cell bPark 1, midR := midBack,
    ns := hL.ns ++ [wNNew], idsN := hL.idsN ++ [bPark, ePark], ps := hL.ps, idsP := idsP',
    rNs := hL.rNs ++ [st.nextTs + 2], rPs := hL.rPs,
    hPrev := ⟨by have := hL.hPrev; omega, rfl, by omega, by rw [hs2_ts]; omega⟩,
    hRsLt := fun x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (h1 | rfl) | h2
      · have := hL.hRsLt x (List.mem_append_left _ h1); rw [hs2_ts]; omega
      · have := hL.hPrev; rw [hs2_ts]; omega
      · have := hL.hRsLt x (List.mem_append_right _ h2); rw [hs2_ts]; omega,
    hRsNodup := list_nodup_insert_mid hL.hRsNodup (fun hm => by have := hL.hRsLt _ hm; omega),
    hPrevNotRs := ⟨
      fun hm => by simp only [List.mem_append, List.mem_singleton] at hm; rcases hm with (h1 | h3) | h2; exact absurd (hL.hRsLt _ (List.mem_append_left _ h1)) (by omega); omega; exact absurd (hL.hRsLt _ (List.mem_append_right _ h2)) (by omega),
      fun hm => by simp only [List.mem_append, List.mem_singleton] at hm; rcases hm with (h1 | h3) | h2; exact absurd (hL.hRsLt _ (List.mem_append_left _ h1)) (by omega); omega; exact absurd (hL.hRsLt _ (List.mem_append_right _ h2)) (by omega),
      fun hm => by simp only [List.mem_append, List.mem_singleton] at hm; rcases hm with (h1 | h3) | h2; exact absurd (hL.hRsLt _ (List.mem_append_left _ h1)) (by omega); omega; exact absurd (hL.hRsLt _ (List.mem_append_right _ h2)) (by omega)⟩,
    hTopN := hF2.2.1 _ _ (hK3Disj_KR newTopL (by simp)) hnTop1,
    hTopL := hF2.2.2 _ _ _ (by simp [PortRef.notIn, hK3Disj_KR newTopL (by simp)])
               (by simp [PortRef.notIn, hK3Disj_NL newSLTop hSL1.top_mem_ids]) hwTopL1,
    hTopR := hF2.2.2 _ _ _ (by simp [PortRef.notIn, hK3Disj_KR newTopL (by simp)])
               (by simp [PortRef.notIn, hK3Disj_NR newSRTop hSR1.top_mem_ids]) hwTopR1,
    hStack := hStack2, hRoot := hRoot2, hSL := hSL2, hSR := hSR2,
    hLenL := by rw [hlenL1, hL.hLenR]; simp; omega,
    hLenR := by rw [hlenR1, hL.hLenL]; simp; omega,
    hNChain := hNChain2, hPChain := hPChain2, hMidWire := hBNPark.h1,
    hMidLOut := by simp [PortRef.notIn, hbParkNotP'], hMidROut := hMidBackNotNNew,
    hPsNilMid := fun h => by have := hL.hPsLen; rw [h] at this; simp at this,
    hNsLen := by simp [hL.hNsLen], hPsLen := by simpa using hL.hPsLen,
    hRNsLen := by simp [hL.hRNsLen], hRPsLen := by simpa using hL.hRPsLen,
    hTrLen := hTrLen2,
    hNsShape := fun w hw => by
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with hOld | rfl
      · obtain ⟨stOpt, hTN, hEar⟩ := hL.hNsShape w hOld
        exact ⟨stOpt, hTN, isEarlierEval_append hEar⟩
      · exact ⟨some (hL.us, st.nextTs + 3, st.nextTs + 1), hTgtNNew,
          by rw [hTgtNNew.2.2.2]; exact isEarlierEval_new⟩,
    hPsShape := fun w hw => by
      obtain ⟨pref, uO, qO, hTP, hEar⟩ := hL.hPsShape w hw
      exact ⟨pref, uO, qO, hTP, isEarlierEval_append hEar⟩,
    hNsMark := fun i hi1 hi2 => by
      by_cases hiN : i + 1 < hL.ns.length
      · have hiR : i < hL.rNs.length := by have := hL.hNsLen; have := hL.hRNsLen; omega
        rw [List.getElem_append_left hiN, List.getElem_append_left hiR]
        obtain ⟨q, suf, heq, hqAv, hqLt, hsuf⟩ := hL.hNsMark i hiN hiR
        refine ⟨q, suf, heq, ?_, by rw [hs2_ts]; omega, fun a ha => ⟨?_, by have := (hsuf a ha).2; rw [hs2_ts]; omega⟩⟩
        · exact hAvEq q ⟨hqAv, by omega⟩ (by rw [hs2_ts]; omega)
        · exact hAvEq a.idx ⟨(hsuf a ha).1, by have := (hsuf a ha).2; omega⟩ (by have := (hsuf a ha).2; rw [hs2_ts]; omega)
      · have hiEqN : i + 1 = hL.ns.length := by simp at hi1; omega
        have hiEqR : i = hL.rNs.length := by have := hL.hNsLen; have := hL.hRNsLen; omega
        have hgN : (hL.ns ++ [wNNew])[i + 1]'hi1 = wNNew := by
          rw [List.getElem_append_right (by omega : hL.ns.length ≤ i + 1)]; simp [hiEqN]
        have hgR : (hL.rNs ++ [st.nextTs + 2])[i]'hi2 = st.nextTs + 2 := by subst hiEqR; simp
        rw [hgN, hgR]
        rcases hMarkNNew with ⟨suf, heq, hqAv, hqLt, hsuf⟩
        exact ⟨st.nextTs + 1, suf, heq, hAvEq _ hqAv (by rw [hs2_ts]; exact hqLt), by rw [hs2_ts]; exact hqLt,
          fun a ha => ⟨hAvEq _ (hsuf a ha).1 (by rw [hs2_ts]; exact (hsuf a ha).2), by rw [hs2_ts]; exact (hsuf a ha).2⟩⟩,
    hPsMark := fun j hj1 hj2 => by
      obtain ⟨q, suf, heq, hqAv, hqLt, hsuf⟩ := hL.hPsMark j hj1 hj2
      refine ⟨q, suf, heq, ?_, by rw [hs2_ts]; omega, fun a ha => ⟨?_, by have := (hsuf a ha).2; rw [hs2_ts]; omega⟩⟩
      · exact hAvEq q ⟨hqAv, by omega⟩ (by rw [hs2_ts]; omega)
      · exact hAvEq a.idx ⟨(hsuf a ha).1, by have := (hsuf a ha).2; omega⟩ (by have := (hsuf a ha).2; rw [hs2_ts]; omega),
    hDiag := hDiag2, hUpper := hUpper2,
    hkNotRem := hkNotRest, hkNeTop := hkNeNewTop,
    hD_RemL := hD_KR_NL, hD_RemR := hD_KR_NR,
    hD_RemN := fun z hz hm => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hN | hb | he
      · exact hD_KR_E z hz (by simp [hN])
      · rw [hb] at hz; exact hParkNotS1Active bPark (Or.inl rfl) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hz))))
      · rw [he] at hz; exact hParkNotS1Active ePark (Or.inr rfl) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hz)))),
    hD_RemP := fun z hz hm => hD_All_P' z (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hz)))) hm,
    hD_LR := hD_NL_NR,
    hD_LN := fun z hz hm => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hN | hb | he
      · exact hD_NL_E z hz (by simp [hN])
      · rw [hb] at hz; exact hParkNotS1Active bPark (Or.inl rfl) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz))))
      · rw [he] at hz; exact hParkNotS1Active ePark (Or.inr rfl) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz)))),
    hD_LP := fun z hz hm => hD_All_P' z (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz)))) hm,
    hD_RN := fun z hz hm => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hN | hb | he
      · exact hD_NR_E z hz (by simp [hN])
      · rw [hb] at hz; exact hParkNotS1Active bPark (Or.inl rfl) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz)))
      · rw [he] at hz; exact hParkNotS1Active ePark (Or.inr rfl) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz))),
    hD_RP := fun z hz hm => hD_All_P' z (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz))) hm,
    hD_NP := hD_N'_P',
    hP_Disj := fun z hz hm => by
      simp only [List.mem_append] at hm
      rcases hm with (((hKR | hNL) | hNR) | hN') | hP'
      · exact hNewP_Disj z hz (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hKR)))
      · exact hNewP_Disj z hz (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hNL)))
      · exact hNewP_Disj z hz (List.mem_append_left _ (List.mem_append_right _ hNR))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hN'
        rcases hN' with hN | hb | he
        · exact hNewP_Disj z hz (List.mem_append_right _ (List.mem_append_left _ hN))
        · rw [hb] at hz; exact hParkNotS1Active bPark (Or.inl rfl) (by simp only [List.mem_append] at hz; rcases hz with h | h; exact List.mem_append_left _ (List.mem_append_right _ h); exact List.mem_append_right _ h)
        · rw [he] at hz; exact hParkNotS1Active ePark (Or.inr rfl) (by simp only [List.mem_append] at hz; rcases hz with h | h; exact List.mem_append_left _ (List.mem_append_right _ h); exact List.mem_append_right _ h)
      · exact hD_All_P' z (by simp only [List.mem_append] at hz; rcases hz with h | h; exact List.mem_append_left _ (List.mem_append_right _ h); exact List.mem_append_right _ h) hP',
    hp2A_Out := by
      obtain ⟨x, hxN', hEq⟩ := hp2A'InN'
      rw [hEq]; simp only [PortRef.notIn, List.mem_append]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hxN'
      rintro ((hKR | hNL) | hNR)
      · rcases hxN' with hN | hb | he
        · exact hD_KR_E x hKR (by simp [hN])
        · rw [hb] at hKR; exact hParkNotS1Active bPark (Or.inl rfl) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hKR))))
        · rw [he] at hKR; exact hParkNotS1Active ePark (Or.inr rfl) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hKR))))
      · rcases hxN' with hN | hb | he
        · exact hD_NL_E x hNL (by simp [hN])
        · rw [hb] at hNL; exact hParkNotS1Active bPark (Or.inl rfl) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hNL))))
        · rw [he] at hNL; exact hParkNotS1Active ePark (Or.inr rfl) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hNL))))
      · rcases hxN' with hN | hb | he
        · exact hD_NR_E x hNR (by simp [hN])
        · rw [hb] at hNR; exact hParkNotS1Active bPark (Or.inl rfl) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hNR)))
        · rw [he] at hNR; exact hParkNotS1Active ePark (Or.inr rfl) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hNR))),
    hp2L_Out := by
      obtain ⟨x, hxP', hEq⟩ := hp2L'InP'
      rw [hEq]; simp only [PortRef.notIn, List.mem_append]
      rintro ((hKR | hNL) | hNR)
      · exact hD_All_P' x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hKR)))) hxP'
      · exact hD_All_P' x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hNL)))) hxP'
      · exact hD_All_P' x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hNR))) hxP' }, htrAll, by simp [trNew, hL.hPsLen]⟩
theorem tower_round_induction :
    ∀ (r rem k : Nat) {st : NetState} {tr : List Word},
      LadderState st (rem + 2 * r) k true tr →
      ∃ (st' : NetState) (trAdd : List Word) (_ : LadderState st' rem (k + r) true (tr ++ trAdd)),
        NetSteps st (8 * r * r + 16 * k * r + 18 * r) trAdd st'
  | 0, rem, k, st, tr, hL => ⟨st, [], by simpa using hL, NetSteps.refl st⟩
  | r + 1, rem, k, st, tr, hL => by
      have hL0 : LadderState st ((rem + 2 * r + 1) + 1) k true tr := by
        have heq : rem + 2 * (r + 1) = (rem + 2 * r + 1) + 1 := by omega
        exact heq ▸ hL
      obtain ⟨s1, tr1, hL1, htr1, _⟩ := stage_even_to_odd hL0
      obtain ⟨s2, tr2, hL2, htr2, _⟩ := stage_odd_to_even hL1
      obtain ⟨s3, tr3, hL3, htr3⟩ := tower_round_induction r rem (k + 1) hL2
      have hStepsEq : (8 * k + 12) + (8 * k + 14) + (8 * r * r + 16 * (k + 1) * r + 18 * r) =
          8 * (r + 1) * (r + 1) + 16 * k * (r + 1) + 18 * (r + 1) := by
        have h1 : 8 * (r + 1) * (r + 1) = 8 * r * r + 16 * r + 8 := by
          simp [Nat.mul_add, Nat.add_mul]; omega
        have h2 : 16 * (k + 1) * r = 16 * k * r + 16 * r := by
          simp [Nat.mul_add, Nat.add_mul]
        have h3 : 16 * k * (r + 1) = 16 * k * r + 16 * k := by
          simp [Nat.mul_add]
        omega
      have hcomb := NetSteps.trans (NetSteps.trans htr1 htr2) htr3
      rw [hStepsEq] at hcomb
      have hkEq : k + 1 + r = k + (r + 1) := by omega
      exact ⟨s3, tr1 ++ tr2 ++ tr3, by rw [← hkEq]; simpa [List.append_assoc] using hL3, hcomb⟩

/-- Helper: extract pairwise distinctness from `(xs ++ ys).Nodup`! -/
theorem nodup_append_getElem_ne {α : Type} {xs ys : List α} (hnd : (xs ++ ys).Nodup) :
    (∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i ≠ j → xs[i]'hi ≠ xs[j]'hj) ∧
    (∀ (i j : Nat) (hi : i < ys.length) (hj : j < ys.length), i ≠ j → ys[i]'hi ≠ ys[j]'hj) ∧
    (∀ (i j : Nat) (hi : i < xs.length) (hj : j < ys.length), xs[i]'hi ≠ ys[j]'hj) := by
  have h1 : ∀ (l : List α), l.Nodup → ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length),
      i ≠ j → l[i]'hi ≠ l[j]'hj := by
    intro l
    induction l with
    | nil => intro _ _ _ hi; simp at hi
    | cons a rest ih =>
      intro h i j hi hj hne
      rw [List.nodup_cons] at h
      cases i with
      | zero =>
        cases j with
        | zero => exact False.elim (hne rfl)
        | succ j' =>
          intro heq
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          exact h.1 (heq ▸ List.getElem_mem (by simp at hj; omega : j' < rest.length))
      | succ i' =>
        cases j with
        | zero =>
          intro heq
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          exact h.1 (heq.symm ▸ List.getElem_mem (by simp at hi; omega : i' < rest.length))
        | succ j' =>
          exact ih h.2 i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)
  have hAll := h1 (xs ++ ys) hnd
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj hne
    have hEq := hAll i j (by simp; omega) (by simp; omega) hne
    simpa [List.getElem_append_left hi, List.getElem_append_left hj] using hEq
  · intro i j hi hj hne
    have hEq := hAll (xs.length + i) (xs.length + j) (by simp; omega) (by simp; omega) (by omega)
    simpa [List.getElem_append_right (Nat.le_add_right xs.length i),
           List.getElem_append_right (Nat.le_add_right xs.length j)] using hEq
  · intro i j hi hj
    have hEq := hAll i (xs.length + j) (by simp; omega) (by simp; omega) (by omega)
    simpa [List.getElem_append_left hi,
           List.getElem_append_right (Nat.le_add_right xs.length j)] using hEq

/-- `[机证]` MARKED DYNAMIC TRACE THEOREM: For EVERY `m : Nat`, the closed UTLC term
    `utTowerB2Sol (2 * m + 1)` executes `8 * m^2 + 18 * m + 6` steps (`m * (m + 1)` COMMs)
    emitting Target-Rung words `(u, v : Fin m → Word)` with pairwise-distinct unique
    stage-marker timestamps `(rN, rP : Fin m → Nat)` such that:
      * every `u i` contains `.neg (rN i)` once and avoids ALL markers in `rN, rP` elsewhere,
      * every `v j` contains `.pos (rP j)` once and avoids ALL markers in `rN, rP` elsewhere,
      * `u i ++ v i ∈ W_reach tr` (all `i`) and `u i ++ v j ∈ B_reach tr` (all `i < j`)! -/
theorem theorem_tower_B2Sol_marked_trace (m : Nat) :
    ∃ (tr : List Word) (stEnd : NetState) (u v : Fin m → Word) (rN rP : Fin m → Nat),
      NetSteps (compileUTerm (utTowerB2Sol (2 * m + 1))) (8 * m * m + 18 * m + 6) tr stEnd ∧
      tr.length = m * (m + 1) ∧
      (∀ i j : Fin m, i ≠ j → rN i ≠ rN j) ∧
      (∀ i j : Fin m, i ≠ j → rP i ≠ rP j) ∧
      (∀ i j : Fin m, rN i ≠ rP j) ∧
      (∀ i : Fin m, ∃ pre suf, u i = pre ++ [.neg (rN i)] ++ suf ∧
        (∀ a ∈ pre, ∀ t : Fin m, a.idx ≠ rN t ∧ a.idx ≠ rP t) ∧
        (∀ a ∈ suf, ∀ t : Fin m, a.idx ≠ rN t ∧ a.idx ≠ rP t)) ∧
      (∀ j : Fin m, ∃ pre suf, v j = pre ++ [.pos (rP j)] ++ suf ∧
        (∀ a ∈ pre, ∀ t : Fin m, a.idx ≠ rN t ∧ a.idx ≠ rP t) ∧
        (∀ a ∈ suf, ∀ t : Fin m, a.idx ≠ rN t ∧ a.idx ≠ rP t)) ∧
      (∀ i : Fin m, W_reach tr (u i ++ v i)) ∧
      (∀ i j : Fin m, i.val < j.val → B_reach tr (u i ++ v j)) := by
  obtain ⟨s1, hL1, htr1⟩ := stage_base_init (2 * m)
  have hL1' : LadderState s1 (0 + 2 * m) 0 true [] := by simpa using hL1
  obtain ⟨s2, trAdd, hL2, htr2⟩ := tower_round_induction m 0 0 hL1'
  have hL2' : LadderState s2 0 m true trAdd := by simpa using hL2
  have hStepsEq : 6 + (8 * m * m + 16 * 0 * m + 18 * m) = 8 * m * m + 18 * m + 6 := by omega
  have htrAll : NetSteps (compileUTerm (utTowerB2Sol (2 * m + 1))) (8 * m * m + 18 * m + 6) trAdd s2 := by
    rw [← hStepsEq]
    simpa using NetSteps.trans htr1 htr2
  let u : Fin m → Word := fun i => hL2'.ns[i.val + 1]'(by rw [hL2'.hNsLen]; omega)
  let v : Fin m → Word := fun j => invWord (hL2'.ps[j.val]'(by rw [hL2'.hPsLen]; exact j.isLt))
  let rN : Fin m → Nat := fun i => hL2'.rNs[i.val]'(by rw [hL2'.hRNsLen]; exact i.isLt)
  let rP : Fin m → Nat := fun j => hL2'.rPs[j.val]'(by rw [hL2'.hRPsLen]; exact j.isLt)
  have hNd := nodup_append_getElem_ne hL2'.hRsNodup
  have hNotAll : ∀ x, x ∉ hL2'.rNs ++ hL2'.rPs → ∀ t : Fin m, x ≠ rN t ∧ x ≠ rP t := fun x hx t =>
    ⟨fun heq => hx (List.mem_append_left _ (heq ▸ List.getElem_mem _)),
     fun heq => hx (List.mem_append_right _ (heq ▸ List.getElem_mem _))⟩
  refine ⟨trAdd, s2, u, v, rN, rP, htrAll, by simpa using hL2'.hTrLen, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hne; exact hNd.1 i.val j.val _ _ (fun h => hne (Fin.ext h))
  · intro i j hne; exact hNd.2.1 i.val j.val _ _ (fun h => hne (Fin.ext h))
  · intro i j; exact hNd.2.2 i.val j.val _ _
  · intro i
    obtain ⟨q, suf, heq, hqAv, _, hsuf⟩ := hL2'.hNsMark i.val (by rw [hL2'.hNsLen]; omega) (by rw [hL2'.hRNsLen]; exact i.isLt)
    refine ⟨[.pos q], suf, by simpa [u, rN, List.append_assoc] using heq, ?_, ?_⟩
    · intro a ha; simp at ha; subst ha; exact hNotAll q hqAv
    · intro a ha; exact hNotAll a.idx (hsuf a ha).1
  · intro j
    obtain ⟨q, suf, heq, hqAv, _, hsuf⟩ := hL2'.hPsMark j.val (by rw [hL2'.hPsLen]; exact j.isLt) (by rw [hL2'.hRPsLen]; exact j.isLt)
    refine ⟨invWord suf, [.neg q], ?_, ?_, ?_⟩
    · change invWord (hL2'.ps[j.val]'_) = invWord suf ++ [.pos (rP j)] ++ [.neg q]
      rw [heq, invWord_append]
      simp [rP, invWord, SignedLetter.inv, List.append_assoc]
    · intro a ha
      unfold invWord at ha; rw [List.mem_reverse, List.mem_map] at ha
      rcases ha with ⟨b, hb, rfl⟩
      rw [SignedLetter.idx_inv]
      exact hNotAll b.idx (hsuf b hb).1
    · intro a ha; simp at ha; subst ha; exact hNotAll q hqAv
  · intro i
    exact hL2'.hDiag i.val (by rw [hL2'.hNsLen]; omega) (by rw [hL2'.hPsLen]; exact i.isLt)
  · intro i j hij
    change invWord (u i ++ v j) ∈ trAdd
    have hinv : invWord (u i ++ v j) =
        hL2'.ps[j.val]'(by rw [hL2'.hPsLen]; exact j.isLt) ++
        invWord (hL2'.ns[i.val + 1]'(by rw [hL2'.hNsLen]; omega)) := by
      simp [u, v, invWord_append, invWord_invWord]
    rw [hinv]
    exact hL2'.hUpper i.val j.val hij (by rw [hL2'.hNsLen]; omega) (by rw [hL2'.hPsLen]; exact j.isLt)

-- ============================================================================
-- SECTION 5: PILLAR 1A — ParNestL(k) CLOSEDNESS & DISJOINT-UNION COLLAPSE THEOREM
-- ============================================================================

theorem UTerm.isClosed_mono : ∀ {t : UTerm} {d1 d2 : Nat}, t.isClosed d1 = true → d1 ≤ d2 → t.isClosed d2 = true
  | .var i, d1, d2, h, hle => by
      simp only [UTerm.isClosed, Nat.blt_eq] at h ⊢; omega
  | .lam b, d1, d2, h, hle => UTerm.isClosed_mono (t := b) h (Nat.succ_le_succ hle)
  | .app f a, d1, d2, h, hle => by
      simp only [UTerm.isClosed] at h ⊢
      cases hf : f.isClosed d1
      · rw [hf] at h; cases h
      · rw [hf] at h
        rw [UTerm.isClosed_mono hf hle, UTerm.isClosed_mono h hle]

def utDriverL : Nat → UTerm
  | 0 => .lam (.var 0)
  | n + 1 =>
      let rec go : Nat → UTerm
        | 0 => .var 0
        | k + 1 => .app (go k) (.var 0)
      .lam (go (n + 1))

def utNestLK3D4 : UTerm := .app (utDriverL 4) utB3

def utPair (a b : UTerm) : UTerm := .lam (.app (.app (.var 0) a) b)

/-- Parallel nested-pair composition of `k + 1` closed copies of `nest_L_k3_d4`. -/
def utParNestL : Nat → UTerm
  | 0 => utNestLK3D4
  | k + 1 => utPair utNestLK3D4 (utParNestL k)

theorem utNestLK3D4_isClosed : utNestLK3D4.isClosed 0 = true := rfl

theorem utParNestL_isClosed : ∀ k : Nat, (utParNestL k).isClosed 0 = true
  | 0 => utNestLK3D4_isClosed
  | k + 1 => by
      have ha : utNestLK3D4.isClosed 1 = true := UTerm.isClosed_mono utNestLK3D4_isClosed (by omega)
      have hb : (utParNestL k).isClosed 1 = true := UTerm.isClosed_mono (utParNestL_isClosed k) (by omega)
      simp [utParNestL, utPair, UTerm.isClosed, ha, hb]; rfl

def vec2 {α : Type} (a b : α) : Fin 2 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

theorem FieldK.dot2_eq {K : Type} [FieldK K] (u v : Fin 2 → K) :
    FieldK.dot u v = FieldK.add (FieldK.mul (u 0) (v 0)) (FieldK.mul (u 1) (v 1)) := by
  change FieldK.add (FieldK.mul (u 0) (v 0))
    (FieldK.add (FieldK.mul (u 1) (v 1)) FieldK.zero) = _
  rw [FieldK.add_zero]

def parikhSumAux (wt : SignedLetter → Int) : Word → Int → Int
  | [], acc => acc
  | a :: rest, acc => parikhSumAux wt rest (acc + wt a)

def parikhSum (wt : SignedLetter → Int) (w : Word) : Int := parikhSumAux wt w 0

theorem OrderedFieldK.intCast_add {K : Type} [OrderedFieldK K] (x y : Int) :
    OrderedFieldK.intCast K (x + y) = FieldK.add (OrderedFieldK.intCast K x) (OrderedFieldK.intCast K y) := by
  cases y with
  | ofNat n =>
    induction n with
    | zero =>
      change OrderedFieldK.intCast K (x + 0) = FieldK.add (OrderedFieldK.intCast K x) FieldK.zero
      rw [Int.add_zero, FieldK.add_zero]
    | succ k ih =>
      have h1 : x + Int.ofNat (k + 1) = (x + Int.ofNat k) + 1 := (Int.add_assoc x (Int.ofNat k) 1).symm
      rw [h1, OrderedFieldK.intCast_add_one, ih]
      change FieldK.add (FieldK.add (OrderedFieldK.intCast K x) (OrderedFieldK.natCast K k)) FieldK.one =
             FieldK.add (OrderedFieldK.intCast K x) (FieldK.add (OrderedFieldK.natCast K k) FieldK.one)
      rw [FieldK.add_assoc]
  | negSucc n =>
    induction n with
    | zero =>
      have h1 : x + Int.negSucc 0 = x - 1 := by omega
      rw [h1, OrderedFieldK.intCast_sub_one]
      change FieldK.add (OrderedFieldK.intCast K x) (FieldK.neg FieldK.one) =
             FieldK.add (OrderedFieldK.intCast K x) (FieldK.neg (FieldK.add FieldK.zero FieldK.one))
      rw [FieldK.zero_add]
    | succ k ih =>
      have h1 : x + Int.negSucc (k + 1) = (x + Int.negSucc k) - 1 := by omega
      rw [h1, OrderedFieldK.intCast_sub_one, ih, FieldK.add_assoc]
      congr 1
      change FieldK.add (FieldK.neg (OrderedFieldK.natCast K (k + 1))) (FieldK.neg FieldK.one) =
             FieldK.neg (FieldK.add (OrderedFieldK.natCast K (k + 1)) FieldK.one)
      apply FieldK.eq_neg_of_add_eq_zero
      rw [FieldK.add_assoc, ← FieldK.add_assoc (FieldK.neg FieldK.one), FieldK.add_comm (FieldK.neg FieldK.one),
          FieldK.add_assoc (OrderedFieldK.natCast K (k + 1)), FieldK.neg_add, FieldK.add_zero, FieldK.neg_add]

def parikhRep2Gen (K : Type) [OrderedFieldK K] (wt : SignedLetter → Int) : LinearRep K 2 where
  alpha := vec2 FieldK.one FieldK.zero
  mat := fun a =>
    vec2 (vec2 FieldK.one (OrderedFieldK.intCast K (wt a)))
         (vec2 FieldK.zero FieldK.one)
  omega := vec2 FieldK.zero FieldK.one

theorem parikhRep2Gen_eval (K : Type) [OrderedFieldK K] (wt : SignedLetter → Int) (w : Word) :
    evalRep (parikhRep2Gen K wt) w = OrderedFieldK.intCast K (parikhSum wt w) := by
  have haux : ∀ (u : Word) (acc : Int),
      fwdVec { parikhRep2Gen K wt with alpha := vec2 FieldK.one (OrderedFieldK.intCast K acc) } u =
      vec2 FieldK.one (OrderedFieldK.intCast K (parikhSumAux wt u acc)) := by
    intro u
    induction u with
    | nil => intro _; rfl
    | cons a rest ih =>
      intro acc
      have hstep : FieldK.vecMat (vec2 FieldK.one (OrderedFieldK.intCast K acc)) ((parikhRep2Gen K wt).mat a) =
                   vec2 FieldK.one (OrderedFieldK.intCast K (acc + wt a)) := by
        funext j
        cases j with
        | mk val hlt =>
          cases val with
          | zero =>
            change FieldK.add (FieldK.mul FieldK.one FieldK.one)
                     (FieldK.add (FieldK.mul (OrderedFieldK.intCast K acc) FieldK.zero) FieldK.zero) = FieldK.one
            rw [FieldK.mul_one, FieldK.mul_zero, FieldK.zero_add, FieldK.add_zero]
          | succ m =>
            have hm : m = 0 := by omega
            subst hm
            change FieldK.add (FieldK.mul FieldK.one (OrderedFieldK.intCast K (wt a)))
                     (FieldK.add (FieldK.mul (OrderedFieldK.intCast K acc) FieldK.one) FieldK.zero) =
                   OrderedFieldK.intCast K (acc + wt a)
            rw [FieldK.one_mul, FieldK.mul_one, FieldK.add_zero, FieldK.add_comm, OrderedFieldK.intCast_add]
      change fwdVec { parikhRep2Gen K wt with alpha := FieldK.vecMat (vec2 FieldK.one (OrderedFieldK.intCast K acc)) ((parikhRep2Gen K wt).mat a) } rest = _
      rw [hstep]
      exact ih (acc + wt a)
  unfold evalRep parikhSum
  have hf := haux w 0
  change FieldK.dot (fwdVec { parikhRep2Gen K wt with alpha := vec2 FieldK.one (OrderedFieldK.intCast K 0) } w) (vec2 FieldK.zero FieldK.one) = _
  rw [hf, FieldK.dot2_eq]
  simp [vec2, FieldK.mul_zero, FieldK.mul_one, FieldK.zero_add]

theorem parikhSumAux_congr {wt1 wt2 : SignedLetter → Int} {w : Word}
    (h : ∀ a ∈ w, wt1 a = wt2 a) : ∀ acc, parikhSumAux wt1 w acc = parikhSumAux wt2 w acc := by
  induction w with
  | nil => intro _; rfl
  | cons a rest ih =>
    intro acc
    simp only [parikhSumAux, h a (List.mem_cons_self ..)]
    exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) (acc + wt2 a)

def sumFinInt : ∀ (n : Nat), (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + sumFinInt n (fun i => f i.succ)

theorem sumFinInt_single : ∀ (n : Nat) (j : Fin n) (f : Fin n → Int),
    (∀ i, i ≠ j → f i = 0) → sumFinInt n f = f j
  | 0, j, _, _ => False.elim (Nat.not_lt_zero _ j.isLt)
  | n + 1, ⟨0, _⟩, f, hz => by
      have hrest : sumFinInt n (fun i => f i.succ) = 0 := by
        have h0 : ∀ m (g : Fin m → Int), (∀ i, g i = 0) → sumFinInt m g = 0 := by
          intro m; induction m with
          | zero => intro _ _; rfl
          | succ m' ih => intro g hg; simp [sumFinInt, hg, ih]
        exact h0 n _ (fun i => hz i.succ (fun h => by cases h))
      change f ⟨0, Nat.zero_lt_succ n⟩ + sumFinInt n (fun i => f i.succ) = f ⟨0, Nat.zero_lt_succ n⟩
      rw [hrest, Int.add_zero]
  | n + 1, ⟨j + 1, hj⟩, f, hz => by
      have hz0 : f ⟨0, Nat.zero_lt_succ n⟩ = 0 := hz ⟨0, Nat.zero_lt_succ n⟩ (fun h => by cases h)
      change f ⟨0, Nat.zero_lt_succ n⟩ + sumFinInt n (fun i => f i.succ) = f ⟨j + 1, hj⟩
      rw [hz0, Int.zero_add]
      exact sumFinInt_single n ⟨j, by omega⟩ (fun i => f i.succ) (fun i hi => hz i.succ (fun h => hi (Fin.ext (Nat.succ.inj (by simpa using congrArg Fin.val h)))))

/-- `[机证]` PILLAR 1A — DISJOINT-UNION CONSTANT-RANK COLLAPSE THEOREM (`[证伪]` of naive parallel lifting!):
    For ANY `k >= 1` disjoint promises `(W_blk j, B_blk j)` living on pairwise-disjoint non-`1`
    timestamp alphabets `InBlk j` (with ZERO cross-block negative words, as in `ParNestL(k)`):
      * If each block `j` is certified by a 2D signed Parikh WFA supported on `InBlk j`,
        then a SINGLE 2D `LinearRep K 2` certifies the ENTIRE disjoint union `(W_union, B_union)`!
      * If each block `j` is certified by a 3-state `PromiseSafeNFA 3` whose `±1` transitions
        are universal self-loops (`q = q'`, sharing `init`/`accept`, as in `nfa3_NestL873`),
        then a SINGLE 3-state `PromiseSafeNFA 3` (and `NonNegLinearRep K 3`) certifies the ENTIRE
        disjoint union `(W_union, B_union)`!
    Hence naive parallel pairing collapses to constant `r_K <= 2 < 3 >= r_+ = r_NFA` for ALL `k >= 1`! -/
theorem theorem_disjoint_union_collapses_to_constant_rank (K : Type) [OrderedFieldK K]
    (k : Nat) (InBlk : Fin k → Nat → Prop)
    (hNo1 : ∀ j, ¬ InBlk j 1)
    (hDisj : ∀ i j e, i ≠ j → InBlk i e → ¬ InBlk j e)
    (W_blk B_blk : Fin k → Word → Prop)
    (hW_supp : ∀ j w, W_blk j w → ∀ a ∈ w, a.idx = 1 ∨ InBlk j a.idx)
    (hB_supp : ∀ j w, B_blk j w → ∀ a ∈ w, a.idx = 1 ∨ InBlk j a.idx)
    (wt_blk : Fin k → SignedLetter → Int)
    (hWt_supp : ∀ j a, ¬ InBlk j a.idx → wt_blk j a = 0)
    (hWt_cert : ∀ j, SignedPromiseCertifies (parikhRep2Gen K (wt_blk j)) (W_blk j) (B_blk j))
    (init3 accept3 : Fin 3 → Prop)
    (A_blk : Fin k → PromiseSafeNFA 3)
    (hA_init : ∀ j, (A_blk j).init = init3)
    (hA_acc : ∀ j, (A_blk j).accept = accept3)
    (hA_one : ∀ j a q q', a.idx = 1 → ((A_blk j).trans q a q' ↔ q = q'))
    (hA_cert : ∀ j, NFAPromiseCertifies (A_blk j) (W_blk j) (B_blk j)) :
    let W_union : Word → Prop := fun w => ∃ j, W_blk j w
    let B_union : Word → Prop := fun w => ∃ j, B_blk j w
    (∃ rep : LinearRep K 2, SignedPromiseCertifies rep W_union B_union) ∧
    (∃ A : PromiseSafeNFA 3, NFAPromiseCertifies A W_union B_union ∧
      NonNegPromiseCertifies (nfaToNonNeg K A) W_union B_union) := by
  let W_union : Word → Prop := fun w => ∃ j, W_blk j w
  let B_union : Word → Prop := fun w => ∃ j, B_blk j w
  let wt_all : SignedLetter → Int := fun a => sumFinInt k (fun j => wt_blk j a)
  have hwt_on : ∀ j a, (a.idx = 1 ∨ InBlk j a.idx) → wt_all a = wt_blk j a := by
    intro j a ha
    rcases ha with h1 | hblk
    · have hzero : ∀ i, wt_blk i a = 0 := fun i => hWt_supp i a (by rw [h1]; exact hNo1 i)
      have hsum : sumFinInt k (fun i => wt_blk i a) = 0 := by
        have h0 : ∀ m (g : Fin m → Int), (∀ i, g i = 0) → sumFinInt m g = 0 := by
          intro m; induction m with
          | zero => intro _ _; rfl
          | succ m' ih => intro g hg; simp [sumFinInt, hg, ih]
        exact h0 k _ hzero
      rw [show wt_all a = 0 from hsum, hzero j]
    · exact sumFinInt_single k j (fun i => wt_blk i a) (fun i hi => hWt_supp i a (hDisj j i a.idx hi.symm hblk))
  have hRep2 : SignedPromiseCertifies (parikhRep2Gen K wt_all) W_union B_union := by
    constructor
    · rintro w ⟨j, hw⟩
      rw [parikhRep2Gen_eval, show parikhSum wt_all w = parikhSum (wt_blk j) w from
        parikhSumAux_congr (fun a ha => hwt_on j a (hW_supp j w hw a ha)) 0, ← parikhRep2Gen_eval]
      exact (hWt_cert j).1 w hw
    · rintro w ⟨j, hb⟩
      rw [parikhRep2Gen_eval, show parikhSum wt_all w = parikhSum (wt_blk j) w from
        parikhSumAux_congr (fun a ha => hwt_on j a (hB_supp j w hb a ha)) 0, ← parikhRep2Gen_eval]
      exact (hWt_cert j).2 w hb
  let A_all : PromiseSafeNFA 3 := {
    init := init3
    accept := accept3
    trans := fun q a q' => (a.idx = 1 ∧ q = q') ∨ (∃ j, InBlk j a.idx ∧ (A_blk j).trans q a q')
  }
  have hRun_on : ∀ j w, (∀ a ∈ w, a.idx = 1 ∨ InBlk j a.idx) →
      ∀ q0 qf, nfaRun A_all q0 w qf ↔ nfaRun (A_blk j) q0 w qf := by
    intro j w hsupp
    induction w with
    | nil => intro _ _; exact Iff.rfl
    | cons a rest ih =>
      intro q0 qf
      have htr : ∀ q1, A_all.trans q0 a q1 ↔ (A_blk j).trans q0 a q1 := by
        intro q1
        rcases hsupp a (List.mem_cons_self ..) with h1 | hblk
        · constructor
          · rintro (⟨_, rfl⟩ | ⟨j', hj', _⟩)
            · exact (hA_one j a q0 q0 h1).mpr rfl
            · exact False.elim (hNo1 j' (h1 ▸ hj'))
          · intro ht; exact Or.inl ⟨h1, (hA_one j a q0 q1 h1).mp ht⟩
        · constructor
          · rintro (⟨h1, _⟩ | ⟨j', hj', ht⟩)
            · exact False.elim (hNo1 j (h1 ▸ hblk))
            · have heq : j' = j := Classical.byContradiction (fun hne => hDisj j' j a.idx hne hj' hblk)
              exact heq ▸ ht
          · intro ht; exact Or.inr ⟨j, hblk, ht⟩
      constructor
      · rintro ⟨q1, ht, hr⟩
        exact ⟨q1, (htr q1).mp ht, (ih (fun b hb => hsupp b (List.mem_cons_of_mem _ hb)) q1 qf).mp hr⟩
      · rintro ⟨q1, ht, hr⟩
        exact ⟨q1, (htr q1).mpr ht, (ih (fun b hb => hsupp b (List.mem_cons_of_mem _ hb)) q1 qf).mpr hr⟩
  have hNFA3 : NFAPromiseCertifies A_all W_union B_union := by
    constructor
    · rintro w ⟨j, hw⟩
      rcases (hA_cert j).1 w hw with ⟨q0, qf, hi, hr, ha⟩
      rw [hA_init j] at hi; rw [hA_acc j] at ha
      exact ⟨q0, qf, hi, (hRun_on j w (hW_supp j w hw) q0 qf).mpr hr, ha⟩
    · rintro w ⟨j, hb⟩ ⟨q0, qf, hi, hr, ha⟩
      apply (hA_cert j).2 w hb
      exact ⟨q0, qf, by rw [hA_init j]; exact hi, (hRun_on j w (hB_supp j w hb) q0 qf).mp hr, by rw [hA_acc j]; exact ha⟩
  exact ⟨⟨parikhRep2Gen K wt_all, hRep2⟩, ⟨A_all, hNFA3, theorem_nfa_compiles_to_nonneg K A_all W_union B_union hNFA3⟩⟩

-- ============================================================================
-- SECTION 6: PILLAR 1B — MARKED-WORD JOIN `Join^k C_5` ENGINE & UNIVERSAL
--            ALL-`k` REAL CLOSED-UTLC `r_K = 2*k < 3*k = r_+ = r_NFA` THEOREM!
-- ============================================================================

/-- Acyclic 5-cycle edge relation on `Fin 5`: `0-1-3-4-2-0` (all edges strictly `i < j`). -/
def C5Edge (i j : Fin 5) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4)

/-- Edge relation of the `k`-fold join `Join^k C_5` on `Fin (5 * k)` (every edge has `i.val < j.val`). -/
def JoinC5Edge (k : Nat) (i j : Fin (5 * k)) : Prop :=
  (i.val / 5 < j.val / 5) ∨
  (i.val / 5 = j.val / 5 ∧
    C5Edge ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩ ⟨j.val % 5, Nat.mod_lt _ (by decide)⟩)

theorem joinC5Edge_lt {k : Nat} {i j : Fin (5 * k)} (h : JoinC5Edge k i j) : i.val < j.val := by
  rcases h with hblk | ⟨hblk, hc5⟩
  · omega
  · rcases hc5 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hi0 : i.val % 5 = 0 := congrArg Fin.val h1; have hj1 : j.val % 5 = 1 := congrArg Fin.val h2; omega
    · have hi0 : i.val % 5 = 0 := congrArg Fin.val h1; have hj2 : j.val % 5 = 2 := congrArg Fin.val h2; omega
    · have hi1 : i.val % 5 = 1 := congrArg Fin.val h1; have hj3 : j.val % 5 = 3 := congrArg Fin.val h2; omega
    · have hi2 : i.val % 5 = 2 := congrArg Fin.val h1; have hj4 : j.val % 5 = 4 := congrArg Fin.val h2; omega
    · have hi3 : i.val % 5 = 3 := congrArg Fin.val h1; have hj4 : j.val % 5 = 4 := congrArg Fin.val h2; omega

theorem joinC5_chromatic_lb : ∀ (k r : Nat) (c : Fin (5 * k) → Fin r),
    (∀ i j, JoinC5Edge k i j → c i ≠ c j) → 3 * k ≤ r := by
  have hnodup : ∀ (k r : Nat) (bad : List (Fin r)),
      bad.Nodup →
      (∀ c : Fin (5 * k) → Fin r,
        (∀ i j, JoinC5Edge k i j → c i ≠ c j) →
        (∀ i, c i ∉ bad) →
        3 * k + bad.length ≤ r) := by
    intro k
    induction k with
    | zero =>
      intro r bad hnd _ _ _
      have hlen : ∀ (l : List (Fin r)), l.Nodup → l.length ≤ r := by
        intro l hl
        have hnat : ∀ (a b : List Nat), a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length := by
          intro a
          induction a with
          | nil => intro _ _ _; exact Nat.zero_le _
          | cons hd tl iha =>
            intro b hnd' hinc
            rw [List.nodup_cons] at hnd'
            have hhd_in : hd ∈ b := hinc hd (List.mem_cons_self ..)
            have htl_in : ∀ x ∈ tl, x ∈ b.erase hd := by
              intro x hx
              have hne : x ≠ hd := fun heq => hnd'.1 (heq ▸ hx)
              exact (List.mem_erase_of_ne hne).mpr (hinc x (List.mem_cons_of_mem _ hx))
            have h1 := iha (b.erase hd) hnd'.2 htl_in
            have h2 : (b.erase hd).length = b.length - 1 := List.length_erase_of_mem hhd_in
            have hpos : 0 < b.length := List.length_pos_of_mem hhd_in
            simp only [List.length_cons]; omega
        have hnd_map : (l.map Fin.val).Nodup := by
          clear hnat
          induction l with
          | nil => exact List.nodup_nil
          | cons hd tl ihl =>
            rw [List.nodup_cons] at hl
            rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, ihl hl.2⟩
            intro hmem
            rcases List.mem_map.mp hmem with ⟨y, hy, hyeq⟩
            exact hl.1 (Fin.ext hyeq ▸ hy)
        have hinc_range : ∀ x ∈ l.map Fin.val, x ∈ List.range r := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
          exact List.mem_range.mpr y.isLt
        have hle := hnat (l.map Fin.val) (List.range r) hnd_map hinc_range
        simpa only [List.length_map, List.length_range] using hle
      have := hlen bad hnd
      omega
    | succ k' ih =>
      intro r bad hnd c hc hnotbad
      let b : Fin 5 → Fin r := fun t => c ⟨5 * k' + t.val, by have := t.isLt; omega⟩
      have hb_edge : ∀ t1 t2 : Fin 5, C5Edge t1 t2 → b t1 ≠ b t2 := by
        intro t1 t2 ht
        apply hc ⟨5 * k' + t1.val, by have := t1.isLt; omega⟩ ⟨5 * k' + t2.val, by have := t2.isLt; omega⟩
        right
        dsimp only
        have ht1 := t1.isLt; have ht2 := t2.isLt
        have hm1 : (5 * k' + t1.val) % 5 = t1.val := by omega
        have hm2 : (5 * k' + t2.val) % 5 = t2.val := by omega
        refine ⟨by omega, ?_⟩
        have hf1 : (⟨(5 * k' + t1.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = t1 := Fin.ext hm1
        have hf2 : (⟨(5 * k' + t2.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = t2 := Fin.ext hm2
        rw [hf1, hf2]; exact ht
      have h3distinct : ∃ t1 t2 t3 : Fin 5, b t1 ≠ b t2 ∧ b t1 ≠ b t3 ∧ b t2 ≠ b t3 := by
        have h01 : b 0 ≠ b 1 := hb_edge 0 1 (Or.inl ⟨rfl, rfl⟩)
        have h02 : b 0 ≠ b 2 := hb_edge 0 2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have h13 : b 1 ≠ b 3 := hb_edge 1 3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have h24 : b 2 ≠ b 4 := hb_edge 2 4 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        have h34 : b 3 ≠ b 4 := hb_edge 3 4 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
        by_cases h12 : b 1 = b 2
        · by_cases h03 : b 0 = b 3
          · exact ⟨0, 1, 4, h01, fun heq => h34 (h03.symm.trans heq), fun heq => h24 (h12.symm.trans heq)⟩
          · exact ⟨0, 1, 3, h01, h03, h13⟩
        · exact ⟨0, 1, 2, h01, h02, h12⟩
      rcases h3distinct with ⟨t1, t2, t3, h12, h13, h23⟩
      let bad' : List (Fin r) := b t1 :: b t2 :: b t3 :: bad
      have hnb : ∀ t : Fin 5, b t ∉ bad := fun t => hnotbad ⟨5 * k' + t.val, by have := t.isLt; omega⟩
      have hnd' : bad'.Nodup := by
        rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, hnb t3, hnd⟩
        · simp [h12, h13, hnb t1]
        · simp [h23, hnb t2]
      let c' : Fin (5 * k') → Fin r := fun i => c ⟨i.val, by have := i.isLt; omega⟩
      have hc' : ∀ i j, JoinC5Edge k' i j → c' i ≠ c' j := fun i j hij =>
        hc ⟨i.val, by have := i.isLt; omega⟩ ⟨j.val, by have := j.isLt; omega⟩ hij
      have hnotbad' : ∀ i : Fin (5 * k'), c' i ∉ bad' := by
        intro i hmem
        have hlt_blk : ∀ t : Fin 5, c' i ≠ b t := fun t => by
          apply hc ⟨i.val, by have := i.isLt; omega⟩ ⟨5 * k' + t.val, by have := t.isLt; omega⟩
          left; dsimp only; have := i.isLt; have := t.isLt; omega
        simp only [bad', List.mem_cons] at hmem
        rcases hmem with h | h | h | h
        · exact hlt_blk t1 h
        · exact hlt_blk t2 h
        · exact hlt_blk t3 h
        · exact hnotbad ⟨i.val, by have := i.isLt; omega⟩ h
      have hrec := ih r bad' hnd' c' hc' hnotbad'
      simp only [bad', List.length_cons] at hrec
      omega
  intro k r c hc
  have := hnodup k r [] List.nodup_nil c hc (fun _ h => nomatch h)
  simpa using this

/-- Computable lookup `findFin f x` returning `some i` if `f i = x`. -/
def findFinAux : ∀ (n : Nat), (Fin n → Nat) → Nat → Option (Fin n)
  | 0, _, _ => none
  | n + 1, f, x =>
      if f ⟨0, Nat.zero_lt_succ n⟩ = x then some ⟨0, Nat.zero_lt_succ n⟩
      else match findFinAux n (fun i => f i.succ) x with
        | none => none
        | some i => some i.succ

theorem findFinAux_eq_some : ∀ {n : Nat} {f : Fin n → Nat} {x : Nat} {i : Fin n},
    (∀ a b, a ≠ b → f a ≠ f b) → f i = x → findFinAux n f x = some i
  | 0, _, _, i, _, _ => False.elim (Nat.not_lt_zero _ i.isLt)
  | n + 1, f, x, ⟨0, _⟩, _, hfx => by
      unfold findFinAux; rw [if_pos hfx]
  | n + 1, f, x, ⟨k + 1, hk⟩, hinj, hfx => by
      have hne0 : f ⟨0, Nat.zero_lt_succ n⟩ ≠ x := by
        intro h0
        have := hinj ⟨0, Nat.zero_lt_succ n⟩ ⟨k + 1, hk⟩ (fun h => by cases h)
        exact this (h0.trans hfx.symm)
      simp only [findFinAux, hne0, ite_false]
      have hrec := findFinAux_eq_some (n := n) (f := fun j => f j.succ) (x := x) (i := ⟨k, by omega⟩)
        (fun a b hab => hinj a.succ b.succ (fun h => hab (Fin.ext (by have := congrArg Fin.val h; dsimp [Fin.succ] at this; omega))))
        hfx
      rw [hrec]; rfl

theorem findFinAux_eq_none : ∀ {n : Nat} {f : Fin n → Nat} {x : Nat},
    (∀ i : Fin n, f i ≠ x) → findFinAux n f x = none
  | 0, _, _, _ => rfl
  | n + 1, f, x, hne => by
      simp only [findFinAux, hne ⟨0, Nat.zero_lt_succ n⟩, ite_false]
      rw [findFinAux_eq_none (n := n) (f := fun j => f j.succ) (fun i => hne i.succ)]

def c5Row2 (K : Type) [FieldK K] (r b : Nat) : K :=
  match r, b with
  | 0, 0 => FieldK.one
  | 1, 0 => FieldK.one
  | 1, 1 => FieldK.one
  | 2, 1 => FieldK.one
  | 3, 1 => FieldK.one
  | 4, 0 => FieldK.one
  | _, _ => FieldK.zero

def c5Col2 (K : Type) [FieldK K] (r b : Nat) : K :=
  match r, b with
  | 0, 0 => FieldK.one
  | 1, 1 => FieldK.one
  | 2, 1 => FieldK.one
  | 3, 0 => FieldK.neg FieldK.one
  | 3, 1 => FieldK.one
  | 4, 0 => FieldK.one
  | _, _ => FieldK.zero

def rowJoinIdx (K : Type) [FieldK K] (k : Nat) (i : Fin (5 * k)) (c : Fin (2 * k)) : K :=
  if c.val / 2 = i.val / 5 then c5Row2 K (i.val % 5) (c.val % 2) else FieldK.zero

def colJoinIdx (K : Type) [FieldK K] (k : Nat) (j : Fin (5 * k)) (c : Fin (2 * k)) : K :=
  if c.val / 2 = j.val / 5 then c5Col2 K (j.val % 5) (c.val % 2) else FieldK.zero

def idMat (K : Type) [FieldK K] (r : Nat) : Fin r → Fin r → K :=
  fun i j => if i = j then FieldK.one else FieldK.zero

theorem FieldK.sumFin_single {K : Type} [FieldK K] :
    ∀ (n : Nat) (j : Fin n) (f : Fin n → K), (∀ i, i ≠ j → f i = FieldK.zero) → FieldK.sumFin n f = f j
  | 0, j, _, _ => False.elim (Nat.not_lt_zero _ j.isLt)
  | n + 1, ⟨0, _⟩, f, hz => by
      have hrest : FieldK.sumFin n (fun i => f i.succ) = FieldK.zero := by
        rw [FieldK.sumFin_ext n (fun i => f i.succ) (fun _ => FieldK.zero) (fun i => hz i.succ (fun h => by cases h))]
        exact FieldK.sumFin_zero n
      change FieldK.add (f ⟨0, Nat.zero_lt_succ n⟩) (FieldK.sumFin n (fun i => f i.succ)) = f ⟨0, Nat.zero_lt_succ n⟩
      rw [hrest, FieldK.add_zero]
  | n + 1, ⟨j + 1, hj⟩, f, hz => by
      have hz0 : f ⟨0, Nat.zero_lt_succ n⟩ = FieldK.zero := hz ⟨0, Nat.zero_lt_succ n⟩ (fun h => by cases h)
      change FieldK.add (f ⟨0, Nat.zero_lt_succ n⟩) (FieldK.sumFin n (fun i => f i.succ)) = f ⟨j + 1, hj⟩
      rw [hz0, FieldK.zero_add]
      exact FieldK.sumFin_single n ⟨j, by omega⟩ (fun i => f i.succ)
        (fun i hi => hz i.succ (fun h => hi (Fin.ext (Nat.succ.inj (by simpa using congrArg Fin.val h)))))

theorem vecMat_idMat {K : Type} [FieldK K] {r : Nat} (v : Fin r → K) :
    FieldK.vecMat v (idMat K r) = v := by
  funext j
  change FieldK.sumFin r (fun i => FieldK.mul (v i) (idMat K r i j)) = v j
  rw [FieldK.sumFin_single r j]
  · simp [idMat, FieldK.mul_one]
  · intro i hi; simp [idMat, hi, FieldK.mul_zero]

theorem fwdVec_id_word {K : Type} [FieldK K] {r : Nat} (rep : LinearRep K r)
    (w : Word) (hid : ∀ a ∈ w, rep.mat a = idMat K r) (v : Fin r → K) :
    fwdVec { rep with alpha := v } w = v := by
  induction w generalizing v with
  | nil => rfl
  | cons a rest ih =>
    change fwdVec { rep with alpha := FieldK.vecMat v (rep.mat a) } rest = v
    rw [hid a (List.mem_cons_self ..), vecMat_idMat]
    exact ih (fun b hb => hid b (List.mem_cons_of_mem _ hb)) v

/-- Explicit `2*k`-dimensional signed `LinearRep K (2 * k)` certifying `Join^k C_5`
    directly on marked Target-Rung words over EVERY field `K` (`[FieldK K]`)! -/
def repJoinMarked (K : Type) [FieldK K] (k : Nat) (rN rP : Fin (5 * k) → Nat) : LinearRep K (2 * k) where
  alpha := fun c => if c.val = 0 then FieldK.one else FieldK.zero
  omega := fun c => if c.val = 0 then FieldK.one else FieldK.zero
  mat := fun a =>
    match a with
    | .neg x =>
        match findFinAux (5 * k) rN x with
        | some i => fun r c => if r.val = 0 then rowJoinIdx K k i c else FieldK.zero
        | none => idMat K (2 * k)
    | .pos x =>
        match findFinAux (5 * k) rP x with
        | some j => fun r c => if c.val = 0 then colJoinIdx K k j r else FieldK.zero
        | none => idMat K (2 * k)

theorem sumFin_2k_block {K : Type} [FieldK K] (k : Nat) (blk : Nat) (hblk : blk < k)
    (f : Fin (2 * k) → K) (hzero : ∀ c : Fin (2 * k), c.val / 2 ≠ blk → f c = FieldK.zero) :
    FieldK.sumFin (2 * k) f =
    FieldK.add (f ⟨2 * blk, by omega⟩) (f ⟨2 * blk + 1, by omega⟩) := by
  induction k generalizing blk with
  | zero => omega
  | succ k' ih =>
    have hstep : ∀ (n : Nat) (g : Fin (n + 2) → K),
        FieldK.sumFin (n + 2) g =
        FieldK.add (FieldK.add (g ⟨0, by omega⟩) (g ⟨1, by omega⟩))
                   (FieldK.sumFin n (fun i => g ⟨i.val + 2, by have := i.isLt; omega⟩)) := by
      intro n g; simp only [FieldK.sumFin, FieldK.add_assoc]; rfl
    change FieldK.sumFin (2 * k' + 2) f = _
    rw [hstep (2 * k') f]
    cases blk with
    | zero =>
      have hrest : FieldK.sumFin (2 * k') (fun i => f ⟨i.val + 2, by have := i.isLt; omega⟩) = FieldK.zero := by
        rw [FieldK.sumFin_ext (2 * k') _ (fun _ => FieldK.zero)
          (fun i => hzero ⟨i.val + 2, by have := i.isLt; omega⟩ (by dsimp only; omega))]
        exact FieldK.sumFin_zero (2 * k')
      rw [hrest, FieldK.add_zero]
    | succ blk' =>
      have h0 : f ⟨0, by omega⟩ = FieldK.zero := hzero ⟨0, by omega⟩ (by dsimp only; omega)
      have h1 : f ⟨1, by omega⟩ = FieldK.zero := hzero ⟨1, by omega⟩ (by dsimp only; omega)
      rw [h0, h1, FieldK.zero_add, FieldK.zero_add]
      have hrec := ih blk' (by omega) (fun i => f ⟨i.val + 2, by have := i.isLt; omega⟩)
        (fun c hc => hzero ⟨c.val + 2, by have := c.isLt; omega⟩ (by dsimp only; omega))
      rw [hrec]; congr 1

theorem rowJoinIdx_dot_diag (K : Type) [FieldK K] {k : Nat} (i : Fin (5 * k)) :
    FieldK.dot (rowJoinIdx K k i) (colJoinIdx K k i) = FieldK.one := by
  have hi := i.isLt
  unfold FieldK.dot
  rw [sumFin_2k_block k (i.val / 5) (by omega)]
  · simp only [rowJoinIdx, colJoinIdx]
    have hd0 : (2 * (i.val / 5)) / 2 = i.val / 5 := by omega
    have hd1 : (2 * (i.val / 5) + 1) / 2 = i.val / 5 := by omega
    have hm0 : (2 * (i.val / 5)) % 2 = 0 := by omega
    have hm1 : (2 * (i.val / 5) + 1) % 2 = 1 := by omega
    simp only [hd0, hd1, hm0, hm1, ite_true]
    have hr5 : i.val % 5 = 0 ∨ i.val % 5 = 1 ∨ i.val % 5 = 2 ∨ i.val % 5 = 3 ∨ i.val % 5 = 4 := by omega
    rcases hr5 with h | h | h | h | h <;>
    simp [h, c5Row2, c5Col2, FieldK.mul_zero, FieldK.zero_mul, FieldK.mul_one, FieldK.zero_add, FieldK.add_zero]
  · intro c hc; simp only [rowJoinIdx, hc, ite_false, FieldK.zero_mul]

theorem rowJoinIdx_dot_edge (K : Type) [FieldK K] {k : Nat} {i j : Fin (5 * k)}
    (h : JoinC5Edge k i j) :
    FieldK.dot (rowJoinIdx K k i) (colJoinIdx K k j) = FieldK.zero := by
  have hi := i.isLt; have hj := j.isLt
  unfold FieldK.dot
  rcases h with hblk_lt | ⟨hblk_eq, hc5⟩
  · rw [FieldK.sumFin_ext (2 * k) _ (fun _ => FieldK.zero)]
    · exact FieldK.sumFin_zero (2 * k)
    · intro c
      simp only [rowJoinIdx, colJoinIdx]
      by_cases hci : c.val / 2 = i.val / 5
      · have hij_ne : i.val / 5 ≠ j.val / 5 := by omega
        simp [hci, hij_ne, FieldK.mul_zero]
      · simp [hci, FieldK.zero_mul]
  · rw [sumFin_2k_block k (i.val / 5) (by omega)]
    · simp only [rowJoinIdx, colJoinIdx]
      rw [hblk_eq]
      have hd0j : (2 * (j.val / 5)) / 2 = j.val / 5 := by omega
      have hd1j : (2 * (j.val / 5) + 1) / 2 = j.val / 5 := by omega
      have hm0j : (2 * (j.val / 5)) % 2 = 0 := by omega
      have hm1j : (2 * (j.val / 5) + 1) % 2 = 1 := by omega
      simp only [hd0j, hd1j, hm0j, hm1j, ite_true]
      rcases hc5 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hi0 : i.val % 5 = 0 := congrArg Fin.val h1; have hj1 : j.val % 5 = 1 := congrArg Fin.val h2
        simp [hi0, hj1, c5Row2, c5Col2, FieldK.mul_zero, FieldK.zero_mul, FieldK.zero_add]
      · have hi0 : i.val % 5 = 0 := congrArg Fin.val h1; have hj2 : j.val % 5 = 2 := congrArg Fin.val h2
        simp [hi0, hj2, c5Row2, c5Col2, FieldK.mul_zero, FieldK.zero_mul, FieldK.zero_add]
      · have hi1 : i.val % 5 = 1 := congrArg Fin.val h1; have hj3 : j.val % 5 = 3 := congrArg Fin.val h2
        simp [hi1, hj3, c5Row2, c5Col2, FieldK.one_mul, FieldK.neg_add]
      · have hi2 : i.val % 5 = 2 := congrArg Fin.val h1; have hj4 : j.val % 5 = 4 := congrArg Fin.val h2
        simp [hi2, hj4, c5Row2, c5Col2, FieldK.mul_zero, FieldK.zero_mul, FieldK.zero_add]
      · have hi3 : i.val % 5 = 3 := congrArg Fin.val h1; have hj4 : j.val % 5 = 4 := congrArg Fin.val h2
        simp [hi3, hj4, c5Row2, c5Col2, FieldK.mul_zero, FieldK.zero_mul, FieldK.zero_add]
    · intro c hc; simp only [rowJoinIdx, hc, ite_false, FieldK.zero_mul]

theorem repJoinMarked_eval_marked (K : Type) [FieldK K] {k : Nat} (hk : 1 ≤ k)
    (rN rP : Fin (5 * k) → Nat)
    (hNInj : ∀ a b, a ≠ b → rN a ≠ rN b) (hPInj : ∀ a b, a ≠ b → rP a ≠ rP b)
    (i j : Fin (5 * k)) (preU sufU preV sufV : Word)
    (hPreU : ∀ a ∈ preU, ∀ t, a.idx ≠ rN t ∧ a.idx ≠ rP t)
    (hSufU : ∀ a ∈ sufU, ∀ t, a.idx ≠ rN t ∧ a.idx ≠ rP t)
    (hPreV : ∀ a ∈ preV, ∀ t, a.idx ≠ rN t ∧ a.idx ≠ rP t)
    (hSufV : ∀ a ∈ sufV, ∀ t, a.idx ≠ rN t ∧ a.idx ≠ rP t) :
    evalRep (repJoinMarked K k rN rP) ((preU ++ [.neg (rN i)] ++ sufU) ++ (preV ++ [.pos (rP j)] ++ sufV)) =
    FieldK.dot (rowJoinIdx K k i) (colJoinIdx K k j) := by
  let rep := repJoinMarked K k rN rP
  let z0 : Fin (2 * k) := ⟨0, by omega⟩
  have hIdOfAvoid : ∀ (w : Word), (∀ a : SignedLetter, a ∈ w → ∀ t, a.idx ≠ rN t ∧ a.idx ≠ rP t) → ∀ a ∈ w, rep.mat a = idMat K (2 * k) := by
    intro w hw a ha
    cases a with
    | neg x =>
      have hnone : findFinAux (5 * k) rN x = none :=
        findFinAux_eq_none (fun t => (hw (.neg x) ha t).1.symm)
      simp [rep, repJoinMarked, hnone]
    | pos x =>
      have hnone : findFinAux (5 * k) rP x = none :=
        findFinAux_eq_none (fun t => (hw (.pos x) ha t).2.symm)
      simp [rep, repJoinMarked, hnone]
  have hmatN : rep.mat (.neg (rN i)) = fun r c => if r.val = 0 then rowJoinIdx K k i c else FieldK.zero := by
    have hs : findFinAux (5 * k) rN (rN i) = some i := findFinAux_eq_some hNInj rfl
    simp [rep, repJoinMarked, hs]
  have hmatP : rep.mat (.pos (rP j)) = fun r c => if c.val = 0 then colJoinIdx K k j r else FieldK.zero := by
    have hs : findFinAux (5 * k) rP (rP j) = some j := findFinAux_eq_some hPInj rfl
    simp [rep, repJoinMarked, hs]
  have hstepN : FieldK.vecMat rep.alpha (rep.mat (.neg (rN i))) = rowJoinIdx K k i := by
    funext c
    change FieldK.sumFin (2 * k) (fun r => FieldK.mul (rep.alpha r) (rep.mat (.neg (rN i)) r c)) = _
    rw [hmatN, FieldK.sumFin_single (2 * k) z0]
    · simp [rep, repJoinMarked, z0, FieldK.one_mul]
    · intro r hr; have hne : r.val ≠ 0 := fun h => hr (Fin.ext h)
      simp [rep, repJoinMarked, hne, FieldK.zero_mul]
  have hstepP : FieldK.vecMat (rowJoinIdx K k i) (rep.mat (.pos (rP j))) =
      fun c => if c.val = 0 then FieldK.dot (rowJoinIdx K k i) (colJoinIdx K k j) else FieldK.zero := by
    funext c
    change FieldK.sumFin (2 * k) (fun r => FieldK.mul (rowJoinIdx K k i r) (rep.mat (.pos (rP j)) r c)) = _
    rw [hmatP]
    by_cases hc : c.val = 0
    · simp [hc, FieldK.dot]
    · simp only [hc, ite_false, FieldK.mul_zero]
      exact FieldK.sumFin_zero (2 * k)
  unfold evalRep
  have hcat : (preU ++ [.neg (rN i)] ++ sufU) ++ (preV ++ [.pos (rP j)] ++ sufV) =
      preU ++ ([.neg (rN i)] ++ ((sufU ++ preV) ++ ([.pos (rP j)] ++ sufV))) := by
    simp [List.append_assoc]
  rw [hcat, fwdVec_append, fwdVec_id_word rep preU (hIdOfAvoid preU hPreU) rep.alpha]
  change FieldK.dot (fwdVec { rep with alpha := FieldK.vecMat rep.alpha (rep.mat (.neg (rN i))) }
    ((sufU ++ preV) ++ ([.pos (rP j)] ++ sufV))) rep.omega = _
  rw [hstepN, fwdVec_append]
  have hMidAvoid : ∀ a ∈ sufU ++ preV, ∀ t, a.idx ≠ rN t ∧ a.idx ≠ rP t := fun a ha =>
    (List.mem_append.mp ha).elim (hSufU a) (hPreV a)
  rw [fwdVec_id_word rep (sufU ++ preV) (hIdOfAvoid _ hMidAvoid)]
  change FieldK.dot (fwdVec { rep with alpha := FieldK.vecMat (rowJoinIdx K k i) (rep.mat (.pos (rP j))) } sufV) rep.omega = _
  rw [hstepP, fwdVec_id_word rep sufV (hIdOfAvoid sufV hSufV)]
  unfold FieldK.dot
  rw [FieldK.sumFin_single (2 * k) z0]
  · simp [rep, repJoinMarked, z0, FieldK.mul_one]
  · intro c hc; have hne : c.val ≠ 0 := fun h => hc (Fin.ext h)
    simp [rep, repJoinMarked, hne, FieldK.zero_mul]

/-- Explicit `3*k`-state diagonal `PromiseSafeNFA (3 * k)` certifying `Join^k C_5` on marked words! -/
def c5Color3 (r : Nat) : Nat :=
  match r with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 0
  | _ => 1

def joinColor3 (k : Nat) (i : Fin (5 * k)) : Fin (3 * k) :=
  ⟨3 * (i.val / 5) + c5Color3 (i.val % 5), by
    have := i.isLt
    unfold c5Color3
    split <;> omega⟩

theorem joinColor3_proper {k : Nat} {i j : Fin (5 * k)} (h : JoinC5Edge k i j) :
    joinColor3 k i ≠ joinColor3 k j := by
  intro heq
  have hv : (joinColor3 k i).val = (joinColor3 k j).val := congrArg Fin.val heq
  dsimp only [joinColor3] at hv
  rcases h with hblk | ⟨hblk, hc5⟩
  · have h1 : c5Color3 (i.val % 5) < 3 := by unfold c5Color3; split <;> omega
    have h2 : c5Color3 (j.val % 5) < 3 := by unfold c5Color3; split <;> omega
    omega
  · rw [hblk] at hv
    rcases hc5 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hi0 : i.val % 5 = 0 := congrArg Fin.val h1; have hj1 : j.val % 5 = 1 := congrArg Fin.val h2
      rw [hi0, hj1] at hv; simp [c5Color3] at hv
    · have hi0 : i.val % 5 = 0 := congrArg Fin.val h1; have hj2 : j.val % 5 = 2 := congrArg Fin.val h2
      rw [hi0, hj2] at hv; simp [c5Color3] at hv
    · have hi1 : i.val % 5 = 1 := congrArg Fin.val h1; have hj3 : j.val % 5 = 3 := congrArg Fin.val h2
      rw [hi1, hj3] at hv; simp [c5Color3] at hv
    · have hi2 : i.val % 5 = 2 := congrArg Fin.val h1; have hj4 : j.val % 5 = 4 := congrArg Fin.val h2
      rw [hi2, hj4] at hv; simp [c5Color3] at hv
    · have hi3 : i.val % 5 = 3 := congrArg Fin.val h1; have hj4 : j.val % 5 = 4 := congrArg Fin.val h2
      rw [hi3, hj4] at hv; simp [c5Color3] at hv

def nfaJoinMarked (k : Nat) (rN rP : Fin (5 * k) → Nat) : PromiseSafeNFA (3 * k) where
  init := fun _ => True
  accept := fun _ => True
  trans := fun q a q' =>
    q = q' ∧ (∀ i, a = .neg (rN i) → q = joinColor3 k i) ∧ (∀ j, a = .pos (rP j) → q = joinColor3 k j)

theorem nfaJoinMarked_run_iff (k : Nat) (rN rP : Fin (5 * k) → Nat) (q0 qf : Fin (3 * k)) (w : Word) :
    nfaRun (nfaJoinMarked k rN rP) q0 w qf ↔
    q0 = qf ∧ (∀ a ∈ w, (∀ i, a = .neg (rN i) → q0 = joinColor3 k i) ∧
                        (∀ j, a = .pos (rP j) → q0 = joinColor3 k j)) := by
  induction w generalizing q0 with
  | nil =>
    constructor
    · intro h; exact ⟨h, fun _ hm => nomatch hm⟩
    · rintro ⟨h, _⟩; exact h
  | cons a rest ih =>
    constructor
    · rintro ⟨q1, ⟨rfl, hNa, hPa⟩, hr⟩
      rcases (ih q0).mp hr with ⟨rfl, hrest⟩
      refine ⟨rfl, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hbr
      · exact ⟨hNa, hPa⟩
      · exact hrest b hbr
    · rintro ⟨rfl, hall⟩
      have ha := hall a (List.mem_cons_self ..)
      exact ⟨q0, ⟨rfl, ha.1, ha.2⟩, (ih q0).mpr ⟨rfl, fun b hb => hall b (List.mem_cons_of_mem _ hb)⟩⟩

/-- `[机证]` MARKED-WORD JOIN `Join^k C_5` EXACT SEPARATION ENGINE (`r_K = 2*k < 3*k = r_+ = r_NFA`)! -/
theorem theorem_marked_join_c5_exact_2k_vs_3k
    (k : Nat) (hk : 1 ≤ k)
    (u v : Fin (5 * k) → Word) (rN rP : Fin (5 * k) → Nat)
    (hNInj : ∀ a b, a ≠ b → rN a ≠ rN b)
    (hPInj : ∀ a b, a ≠ b → rP a ≠ rP b)
    (hU : ∀ i : Fin (5 * k), ∃ pre suf, u i = pre ++ [.neg (rN i)] ++ suf ∧
      (∀ a ∈ pre, ∀ t, a.idx ≠ rN t ∧ a.idx ≠ rP t) ∧
      (∀ a ∈ suf, ∀ t, a.idx ≠ rN t ∧ a.idx ≠ rP t))
    (hV : ∀ j : Fin (5 * k), ∃ pre suf, v j = pre ++ [.pos (rP j)] ++ suf ∧
      (∀ a ∈ pre, ∀ t, a.idx ≠ rN t ∧ a.idx ≠ rP t) ∧
      (∀ a ∈ suf, ∀ t, a.idx ≠ rN t ∧ a.idx ≠ rP t)) :
    let W_sub : Word → Prop := fun w => ∃ i : Fin (5 * k), w = u i ++ v i
    let B_sub : Word → Prop := fun w => ∃ i j : Fin (5 * k), JoinC5Edge k i j ∧ w = u i ++ v j
    (∀ (K : Type) [FieldK K], ∀ r < 2 * k, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_sub B_sub) ∧
    (∀ (K : Type) [FieldK K], SignedPromiseCertifies (repJoinMarked K k rN rP) W_sub B_sub) ∧
    (∀ (K : Type) [OrderedFieldK K], ∀ r < 3 * k, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_sub B_sub) ∧
    (∀ r < 3 * k, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_sub B_sub) ∧
    NFAPromiseCertifies (nfaJoinMarked k rN rP) W_sub B_sub ∧
    (∀ (K : Type) [OrderedFieldK K], NonNegPromiseCertifies (nfaToNonNeg K (nfaJoinMarked k rN rP)) W_sub B_sub) := by
  let W_sub : Word → Prop := fun w => ∃ i : Fin (5 * k), w = u i ++ v i
  let B_sub : Word → Prop := fun w => ∃ i j : Fin (5 * k), JoinC5Edge k i j ∧ w = u i ++ v j
  have hNFA_cert : NFAPromiseCertifies (nfaJoinMarked k rN rP) W_sub B_sub := by
    constructor
    · rintro w ⟨i, rfl⟩
      rcases hU i with ⟨pU, sU, huEq, hpU, hsU⟩
      rcases hV i with ⟨pV, sV, hvEq, hpV, hsV⟩
      refine ⟨joinColor3 k i, joinColor3 k i, trivial, (nfaJoinMarked_run_iff k rN rP _ _ _).mpr ⟨rfl, ?_⟩, trivial⟩
      intro a ha
      rw [huEq, hvEq] at ha
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with ((h1 | rfl) | h2) | ((h3 | rfl) | h4)
      · exact ⟨fun t h => False.elim ((hpU a h1 t).1 (by rw [h]; rfl)), fun t h => False.elim ((hpU a h1 t).2 (by rw [h]; rfl))⟩
      · refine ⟨fun t h => ?_, fun _ h => (by cases h)⟩
        have hEq : rN i = rN t := by injection h
        have hiEq : i = t := Classical.byContradiction (fun hne => hNInj i t hne hEq)
        rw [hiEq]
      · exact ⟨fun t h => False.elim ((hsU a h2 t).1 (by rw [h]; rfl)), fun t h => False.elim ((hsU a h2 t).2 (by rw [h]; rfl))⟩
      · exact ⟨fun t h => False.elim ((hpV a h3 t).1 (by rw [h]; rfl)), fun t h => False.elim ((hpV a h3 t).2 (by rw [h]; rfl))⟩
      · refine ⟨fun _ h => (by cases h), fun t h => ?_⟩
        have hEq : rP i = rP t := by injection h
        have hiEq : i = t := Classical.byContradiction (fun hne => hPInj i t hne hEq)
        rw [hiEq]
      · exact ⟨fun t h => False.elim ((hsV a h4 t).1 (by rw [h]; rfl)), fun t h => False.elim ((hsV a h4 t).2 (by rw [h]; rfl))⟩
    · rintro w ⟨i, j, hedge, rfl⟩ ⟨q0, qf, _, hrun, _⟩
      rcases (nfaJoinMarked_run_iff k rN rP q0 qf (u i ++ v j)).mp hrun with ⟨rfl, hall⟩
      rcases hU i with ⟨pU, sU, huEq, _, _⟩
      rcases hV j with ⟨pV, sV, hvEq, _, _⟩
      have hmi : SignedLetter.neg (rN i) ∈ u i ++ v j := by rw [huEq]; simp
      have hmj : SignedLetter.pos (rP j) ∈ u i ++ v j := by rw [hvEq]; simp
      have hq1 : q0 = joinColor3 k i := (hall _ hmi).1 i rfl
      have hq2 : q0 = joinColor3 k j := (hall _ hmj).2 j rfl
      exact joinColor3_proper hedge (hq1.symm.trans hq2)
  refine ⟨?_, ?_, ?_, ?_, hNFA_cert, fun K _ => theorem_nfa_compiles_to_nonneg K _ W_sub B_sub hNFA_cert⟩
  · -- Embedded triangular K_(2k) clique (`5*b + 0, 5*b + 1`) -> `2*k <= r_K`!
    intro K _ r hr rep
    let idx2k : Fin (2 * k) → Fin (5 * k) := fun t => ⟨5 * (t.val / 2) + t.val % 2, by have := t.isLt; omega⟩
    exact (theorem_triangular_Km_rank_ge_m K (2 * k) W_sub B_sub
      (fun t => u (idx2k t)) (fun t => v (idx2k t))
      (fun t => ⟨idx2k t, rfl⟩)
      (fun t1 t2 ht => ⟨idx2k t1, idx2k t2, by
        by_cases hblk : t1.val / 2 < t2.val / 2
        · left; dsimp only [idx2k]; omega
        · right; dsimp only [idx2k]
          have heq : t1.val / 2 = t2.val / 2 := by omega
          have h0 : t1.val % 2 = 0 := by omega
          have h1 : t2.val % 2 = 1 := by omega
          refine ⟨by omega, Or.inl ⟨Fin.ext (by show (5 * (t1.val / 2) + t1.val % 2) % 5 = 0; omega), Fin.ext (by show (5 * (t2.val / 2) + t2.val % 2) % 5 = 1; omega)⟩⟩, rfl⟩)).1 r hr rep
  · intro K _
    constructor
    · rintro w ⟨i, rfl⟩
      rcases hU i with ⟨pU, sU, huEq, hpU, hsU⟩
      rcases hV i with ⟨pV, sV, hvEq, hpV, hsV⟩
      rw [huEq, hvEq, repJoinMarked_eval_marked K hk rN rP hNInj hPInj i i pU sU pV sV hpU hsU hpV hsV,
          rowJoinIdx_dot_diag K i]
      exact FieldK.zero_ne_one.symm
    · rintro w ⟨i, j, hedge, rfl⟩
      rcases hU i with ⟨pU, sU, huEq, hpU, hsU⟩
      rcases hV j with ⟨pV, sV, hvEq, hpV, hsV⟩
      rw [huEq, hvEq, repJoinMarked_eval_marked K hk rN rP hNInj hPInj i j pU sU pV sV hpU hsU hpV hsV]
      exact rowJoinIdx_dot_edge K hedge
  · intro K _ r hr nn hnn
    rcases theorem_nonneg_promise_ge_chromatic K nn W_sub B_sub u v (JoinC5Edge k) hnn
      (fun i => ⟨i, rfl⟩) (fun i j hij => ⟨i, j, hij, rfl⟩) with ⟨c, hc⟩
    have := joinC5_chromatic_lb k r c hc
    omega
  · intro r hr A hA
    -- Use `Nat` or any `OrderedFieldK`? Prove directly via NFA accepting state coloring (zero field needed)!
    have hex : ∀ i : Fin (5 * k), ∃ q : Fin r,
        (∃ q0, A.init q0 ∧ nfaRun A q0 (u i) q) ∧ (∃ qf, nfaRun A q (v i) qf ∧ A.accept qf) := by
      intro i
      rcases hA.1 _ ⟨i, rfl⟩ with ⟨q0, qf, hi, hrun, ha⟩
      rcases (nfaRun_append A q0 qf (u i) (v i)).mp hrun with ⟨qm, hru, hrv⟩
      exact ⟨qm, ⟨q0, hi, hru⟩, ⟨qf, hrv, ha⟩⟩
    let c : Fin (5 * k) → Fin r := fun i => Classical.choose (hex i)
    have hc : ∀ i, (∃ q0, A.init q0 ∧ nfaRun A q0 (u i) (c i)) ∧ (∃ qf, nfaRun A (c i) (v i) qf ∧ A.accept qf) :=
      fun i => Classical.choose_spec (hex i)
    have hprop : ∀ i j, JoinC5Edge k i j → c i ≠ c j := by
      intro i j hij heq
      rcases (hc i).1 with ⟨s0, hs0, hru⟩
      rcases (hc j).2 with ⟨sf, hrv, hsf⟩
      rw [← heq] at hrv
      exact hA.2 _ ⟨i, j, hij, rfl⟩ ⟨s0, sf, hs0, (nfaRun_append A s0 sf (u i) (v j)).mpr ⟨c i, hru, hrv⟩, hsf⟩
    have := joinC5_chromatic_lb k r c hprop
    omega

/-- `[机证]` PILLAR 1B HEADLINE — UNIVERSAL ALL-`k` REAL CLOSED-UTLC UNBOUNDED SEPARATION!
    Directly on the 11-rule dynamic S8S10 interaction-net reducer (with ZERO finite-`k` cap!),
    for EVERY `k >= 1`, the concrete closed UTLC term `utTowerB2Sol (10 * k + 1)` executes
    exact `200 * k^2 + 90 * k + 6` steps (`5*k * (5*k + 1)` COMMs) emitting a trace `tr`
    containing a reachable sub-promise `(W_sub ⊆ W_reach tr, B_sub ⊆ B_reach tr)` realizing
    the `k`-fold join `Join^k C_5` with EXACT SHARP SEPARATION:
      * `r_K(W_sub; B_sub) = 2 * k` (exact lower & upper bounds over EVERY field `K`!),
      * `r_+(W_sub; B_sub) = r_NFA(W_sub; B_sub) = 3 * k` (exact lower & upper bounds over EVERY ordered field `K`!),
    giving an unbounded additive gap `r_+ - r_K = k → ∞` and multiplicative ratio `3/2` on REAL closed UTLC! -/
theorem theorem_unbounded_all_k_closed_UTLC_2k_vs_3k_separation (k : Nat) (hk : 1 ≤ k) :
    ∃ (ct : UTerm), ct.isClosed 0 = true ∧
      ∃ (tr : List Word) (stEnd : NetState) (W_sub B_sub : Word → Prop),
        NetSteps (compileUTerm ct) (200 * k * k + 90 * k + 6) tr stEnd ∧
        tr.length = 5 * k * (5 * k + 1) ∧
        (∀ w, W_sub w → W_reach tr w) ∧
        (∀ w, B_sub w → B_reach tr w) ∧
        (∀ (K : Type) [FieldK K], ∀ r < 2 * k, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_sub B_sub) ∧
        (∀ (K : Type) [FieldK K], ∃ rep : LinearRep K (2 * k), SignedPromiseCertifies rep W_sub B_sub) ∧
        (∀ (K : Type) [OrderedFieldK K], ∀ r < 3 * k, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_sub B_sub) ∧
        (∀ r < 3 * k, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_sub B_sub) ∧
        (∃ A : PromiseSafeNFA (3 * k), NFAPromiseCertifies A W_sub B_sub ∧
          ∀ (K : Type) [OrderedFieldK K], NonNegPromiseCertifies (nfaToNonNeg K A) W_sub B_sub) := by
  obtain ⟨tr, stEnd, u, v, rN, rP, hsteps, hlen, hNInj, hPInj, _, hU, hV, hDiag, hUpper⟩ :=
    theorem_tower_B2Sol_marked_trace (5 * k)
  have hArgEq : 2 * (5 * k) + 1 = 10 * k + 1 := by omega
  have hStepEq : 8 * (5 * k) * (5 * k) + 18 * (5 * k) + 6 = 200 * k * k + 90 * k + 6 := by
    have h1 : 8 * (5 * k) * (5 * k) = 200 * k * k := by
      calc 8 * (5 * k) * (5 * k) = 8 * 5 * k * (5 * k) := by rw [Nat.mul_assoc 8 5 k]
        _ = 40 * k * (5 * k) := rfl
        _ = 40 * (k * (5 * k)) := by rw [Nat.mul_assoc]
        _ = 40 * (5 * (k * k)) := by rw [Nat.mul_left_comm k 5 k]
        _ = 200 * (k * k) := by rw [← Nat.mul_assoc]
        _ = 200 * k * k := by rw [Nat.mul_assoc]
    omega
  rw [hArgEq, hStepEq] at hsteps
  let W_sub : Word → Prop := fun w => ∃ i : Fin (5 * k), w = u i ++ v i
  let B_sub : Word → Prop := fun w => ∃ i j : Fin (5 * k), JoinC5Edge k i j ∧ w = u i ++ v j
  have hJ := theorem_marked_join_c5_exact_2k_vs_3k k hk u v rN rP hNInj hPInj hU hV
  refine ⟨utTowerB2Sol (10 * k + 1), utTowerB2Sol_isClosed (10 * k + 1), tr, stEnd, W_sub, B_sub,
    hsteps, hlen, ?_, ?_, hJ.1, fun K _ => ⟨repJoinMarked K k rN rP, hJ.2.1 K⟩, hJ.2.2.1, hJ.2.2.2.1,
    ⟨nfaJoinMarked k rN rP, hJ.2.2.2.2.1, hJ.2.2.2.2.2⟩⟩
  · rintro w ⟨i, rfl⟩; exact hDiag i
  · rintro w ⟨i, j, hedge, rfl⟩; exact hUpper i j (joinC5Edge_lt hedge)

-- ============================================================================
-- SECTION 7: PILLAR 2 — ZERO-ANCESTOR INVOLUTION `C_5 => K_3` OBSTRUCTION &
--            CERTIFIED NON-`B_3` `D5R_B3_Dkeep1_cbac` STEP-331 DICHOTOMY
-- ============================================================================

/-- `[机证]` PILLAR 2 STRUCTURAL OBSTRUCTION — ZERO-ANCESTOR INVOLUTION `C_5 => K_3` THEOREM!
    For ANY involution-symmetric promise `(W, B)` (`∀ w, B w ↔ W (invWord w)` — which holds
    automatically for EVERY full dynamic S8S10 trace `(W_reach tr, B_reach tr)`!):
    ANY shared-endpoint Type-II `C_5` (`u 3 = u 1 ∧ v 4 = v 1`, with positive words
    `u 1 ++ v 1, u 3 ++ v 3, u 4 ++ v 4 ∈ W` and negative edges `u 0 ++ v 1, u 1 ++ v 2, u 4 ++ v 3 ∈ B`)
    UNCONDITIONALLY contains a full triangular `K_3` clique on the inverses of those exact 6 words ALONE
    (ZERO causal ancestors and ZERO extra trace words needed!):
      * `k_0 = (invWord (v 1), invWord (u 0))`  (diagonal = `inv(b_0) ∈ W`),
      * `k_1 = (invWord (v 3), invWord (u 4))`  (diagonal = `inv(b_2) ∈ W`),
      * `k_2 = (invWord (v 2), invWord (u 1))`  (diagonal = `inv(b_1) ∈ W`),
      * edges `k_0 -> k_1` (`inv(w_4) ∈ B`), `k_0 -> k_2` (`inv(w_1) ∈ B`), `k_1 -> k_2` (`inv(w_3) ∈ B`)!
    Hence `r_K(W; B) >= 3` over EVERY `[FieldK K]` and `r_+(W; B) = r_NFA(W; B) >= 3`! -/
theorem theorem_involution_shared_c5_forces_k3
    (W B : Word → Prop)
    (hInv : ∀ w, B w ↔ W (invWord w))
    (u v : Fin 5 → Word)
    (hu31 : u 3 = u 1) (hv41 : v 4 = v 1)
    (hw1 : W (u 1 ++ v 1)) (hw3 : W (u 3 ++ v 3)) (hw4 : W (u 4 ++ v 4))
    (hb01 : B (u 0 ++ v 1)) (hb12 : B (u 1 ++ v 2)) (hb43 : B (u 4 ++ v 3)) :
    (∀ (K : Type) [FieldK K], ∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
    (∀ (K : Type) [OrderedFieldK K], ∀ r < 3, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
    (∀ r < 3, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B) := by
  let kU : Fin 3 → Word
    | ⟨0, _⟩ => invWord (v 1)
    | ⟨1, _⟩ => invWord (v 3)
    | ⟨2, _⟩ => invWord (v 2)
  let kV : Fin 3 → Word
    | ⟨0, _⟩ => invWord (u 0)
    | ⟨1, _⟩ => invWord (u 4)
    | ⟨2, _⟩ => invWord (u 1)
  have hdiag : ∀ i : Fin 3, W (kU i ++ kV i) := by
    intro ⟨i, hi⟩
    have h3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h3 with rfl | rfl | rfl
    · change W (invWord (v 1) ++ invWord (u 0))
      rw [← invWord_append]; exact (hInv _).mp hb01
    · change W (invWord (v 3) ++ invWord (u 4))
      rw [← invWord_append]; exact (hInv _).mp hb43
    · change W (invWord (v 2) ++ invWord (u 1))
      rw [← invWord_append]; exact (hInv _).mp hb12
  have hupper : ∀ i j : Fin 3, i.val < j.val → B (kU i ++ kV j) := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    dsimp only at hij
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change B (invWord (v 1) ++ invWord (u 4))
      rw [← invWord_append, hInv, invWord_invWord, ← hv41]; exact hw4
    · change B (invWord (v 1) ++ invWord (u 1))
      rw [← invWord_append, hInv, invWord_invWord]; exact hw1
    · change B (invWord (v 3) ++ invWord (u 1))
      rw [← invWord_append, hInv, invWord_invWord, ← hu31]; exact hw3
  refine ⟨fun K _ => (theorem_triangular_Km_rank_ge_m K 3 W B kU kV hdiag hupper).1,
    fun K _ r hr nn hnn => (theorem_triangular_Km_rank_ge_m K 3 W B kU kV hdiag hupper).1 r hr nn.rep hnn, ?_⟩
  intro r hr A ⟨hpos, hneg⟩
  have hex : ∀ i : Fin 3, ∃ q : Fin r,
      (∃ q0, A.init q0 ∧ nfaRun A q0 (kU i) q) ∧ (∃ qf, nfaRun A q (kV i) qf ∧ A.accept qf) := by
    intro i
    rcases hpos _ (hdiag i) with ⟨q0, qf, hi, hrun, ha⟩
    rcases (nfaRun_append A q0 qf (kU i) (kV i)).mp hrun with ⟨qm, hru, hrv⟩
    exact ⟨qm, ⟨q0, hi, hru⟩, ⟨qf, hrv, ha⟩⟩
  let q : Fin 3 → Fin r := fun i => Classical.choose (hex i)
  have hq : ∀ i, (∃ q0, A.init q0 ∧ nfaRun A q0 (kU i) (q i)) ∧ (∃ qf, nfaRun A (q i) (kV i) qf ∧ A.accept qf) :=
    fun i => Classical.choose_spec (hex i)
  have hinj : ∀ i j : Fin 3, q i = q j → i = j := by
    intro i j heq
    by_cases hlt : i.val < j.val
    · exfalso
      rcases (hq i).1 with ⟨s0, hs0, hru⟩; rcases (hq j).2 with ⟨sf, hrv, hsf⟩
      rw [← heq] at hrv
      exact hneg _ (hupper i j hlt) ⟨s0, sf, hs0, (nfaRun_append A s0 sf (kU i) (kV j)).mpr ⟨q i, hru, hrv⟩, hsf⟩
    · by_cases hgt : j.val < i.val
      · exfalso
        rcases (hq j).1 with ⟨s0, hs0, hru⟩; rcases (hq i).2 with ⟨sf, hrv, hsf⟩
        rw [heq] at hrv
        exact hneg _ (hupper j i hgt) ⟨s0, sf, hs0, (nfaRun_append A s0 sf (kU j) (kV i)).mpr ⟨q j, hru, hrv⟩, hsf⟩
      · exact Fin.ext (by omega)
  have := fin_inj_le q hinj; omega

/-- Corollary directly for ANY full dynamic S8S10 trace `(W_reach tr, B_reach tr)`! -/
theorem theorem_dynamic_trace_shared_c5_forces_k3 (tr : List Word)
    (u v : Fin 5 → Word) (hu31 : u 3 = u 1) (hv41 : v 4 = v 1)
    (hw1 : W_reach tr (u 1 ++ v 1)) (hw3 : W_reach tr (u 3 ++ v 3)) (hw4 : W_reach tr (u 4 ++ v 4))
    (hb01 : B_reach tr (u 0 ++ v 1)) (hb12 : B_reach tr (u 1 ++ v 2)) (hb43 : B_reach tr (u 4 ++ v 3)) :
    (∀ (K : Type) [FieldK K], ∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep (W_reach tr) (B_reach tr)) ∧
    (∀ (K : Type) [OrderedFieldK K], ∀ r < 3, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn (W_reach tr) (B_reach tr)) ∧
    (∀ r < 3, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A (W_reach tr) (B_reach tr)) :=
  theorem_involution_shared_c5_forces_k3 (W_reach tr) (B_reach tr) (fun _ => Iff.rfl) u v hu31 hv41 hw1 hw3 hw4 hb01 hb12 hb43

-- Application 1: Sprint 48E's 8-word crown jewel `(W5_NestL873, B5_NestL873)` involution closure ALONE!
def c5T2U : Fin 5 → Word
  | ⟨0, _⟩ => [.pos 60, .pos 54, .neg 55, .neg 67, .pos 1, .pos 55, .pos 40, .neg 16, .neg 19, .neg 21, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 30, .neg 16, .neg 19, .neg 21, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 21, .pos 19, .pos 16, .neg 40, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2]
  | ⟨3, _⟩ => [.pos 2, .neg 4, .pos 1]
  | ⟨4, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 30, .neg 16, .neg 19, .neg 21, .neg 1, .pos 7, .neg 8, .pos 1, .pos 21, .pos 19, .pos 16, .neg 29, .neg 35, .neg 46, .neg 1, .pos 7, .neg 2, .neg 1, .pos 5, .pos 2, .pos 46, .pos 35, .pos 29, .neg 16, .neg 19, .neg 21, .neg 1, .pos 8, .neg 7, .pos 1]

def c5T2V : Fin 5 → Word
  | ⟨0, _⟩ => [.pos 21, .pos 19, .pos 16, .neg 30, .neg 1, .pos 38, .pos 30, .neg 29, .neg 35, .pos 1, .pos 29, .neg 16, .neg 19, .neg 21, .pos 1, .pos 19, .pos 16, .neg 20, .neg 34, .neg 43, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 43, .pos 34, .pos 20, .neg 16, .neg 19, .neg 1, .pos 21, .pos 19, .pos 16, .neg 29, .neg 1, .pos 35, .pos 29, .neg 30, .neg 38, .pos 1, .pos 30, .neg 16, .neg 19, .neg 21, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 21, .pos 19, .pos 16, .neg 40, .neg 68, .neg 88]
  | ⟨1, _⟩ => [.pos 21, .pos 19, .pos 16, .neg 30, .neg 1, .pos 38, .pos 30, .neg 29, .neg 35, .pos 1, .pos 29, .neg 16, .neg 19, .neg 21, .pos 1, .pos 19, .pos 16, .neg 20, .neg 34, .neg 43, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.pos 67, .pos 55, .neg 54, .neg 60]
  | ⟨3, _⟩ => [.pos 21, .pos 19, .pos 16, .neg 30, .neg 1, .pos 38, .pos 30, .neg 29, .neg 35, .pos 1, .pos 29, .neg 16, .neg 19, .neg 21, .pos 1, .pos 19, .pos 16, .neg 20, .neg 34, .neg 43, .pos 1, .pos 34, .pos 20, .neg 16, .neg 19, .neg 1, .pos 21, .pos 19, .pos 16, .neg 29, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨4, _⟩ => [.pos 21, .pos 19, .pos 16, .neg 30, .neg 1, .pos 38, .pos 30, .neg 29, .neg 35, .pos 1, .pos 29, .neg 16, .neg 19, .neg 21, .pos 1, .pos 19, .pos 16, .neg 20, .neg 34, .neg 43, .neg 1, .pos 4, .neg 2]

def W5_NestL873 (w : Word) : Prop := ∃ i : Fin 5, w = c5T2U i ++ c5T2V i
def B5_NestL873 (w : Word) : Prop :=
  w = c5T2U 0 ++ c5T2V 1 ∨ w = c5T2U 1 ++ c5T2V 2 ∨ w = c5T2U 4 ++ c5T2V 3

def W5_NestL873_sym (w : Word) : Prop := W5_NestL873 w ∨ B5_NestL873 (invWord w)
def B5_NestL873_sym (w : Word) : Prop := B5_NestL873 w ∨ W5_NestL873 (invWord w)

/-- `[机证]` Even with ZERO causal ancestors, the 8-word involution closure of Sprint 48E's
    `nest_L_k3_d4` Type-II `C_5` ALONE collapses to `r_K >= 3` (`omega = 3`) over EVERY field `K`! -/
theorem theorem_nestL_8word_involution_closure_forces_K3 :
    (∀ (K : Type) [FieldK K], ∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W5_NestL873_sym B5_NestL873_sym) ∧
    (∀ (K : Type) [OrderedFieldK K], ∀ r < 3, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W5_NestL873_sym B5_NestL873_sym) ∧
    (∀ r < 3, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W5_NestL873_sym B5_NestL873_sym) :=
  theorem_involution_shared_c5_forces_k3 W5_NestL873_sym B5_NestL873_sym
    (fun w => by simp only [W5_NestL873_sym, B5_NestL873_sym, invWord_invWord, Or.comm])
    c5T2U c5T2V rfl rfl
    (Or.inl ⟨1, rfl⟩) (Or.inl ⟨3, rfl⟩) (Or.inl ⟨4, rfl⟩)
    (Or.inl (Or.inl rfl)) (Or.inl (Or.inr (Or.inl rfl))) (Or.inl (Or.inr (Or.inr rfl)))

-- Application 2: Brand-new NON-`B_3` (0 Church numerals!) 24-cell closed UTLC witness `utD5R_Dkeep1`
-- (`driver_R(5) (λa b d. (λf. (λx. f x) f) (λc. d (b (a c))))`, step 331, 0 diffs vs RationalNet)!
def utDkeep1 : UTerm := .lam (.app (.lam (.app (.var 1) (.var 0))) (.var 0))
def utB3Dkeep1 : UTerm :=
  .lam (.lam (.lam (.app utDkeep1 (.lam (.app (.var 1) (.app (.var 2) (.app (.var 3) (.var 0))))))))
def utD5R_Dkeep1 : UTerm := .app (utDriverR 5) utB3Dkeep1

theorem utD5R_Dkeep1_isClosed : utD5R_Dkeep1.isClosed 0 = true := rfl

def c5DkU : Fin 5 → Word
  | ⟨0, _⟩ => [.pos 3, .neg 5, .pos 1, .pos 1, .pos 1, .pos 30, .neg 25, .neg 1, .neg 1, .neg 1, .pos 37, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 25, .neg 30, .neg 1, .neg 1]
  | ⟨1, _⟩ => [.pos 3, .neg 5, .pos 1, .pos 1, .pos 1, .pos 19, .neg 25, .neg 31, .neg 1, .pos 44, .pos 31, .pos 25, .neg 19, .neg 1, .pos 23, .pos 19, .neg 13, .neg 1, .neg 1, .neg 1, .pos 32, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 13, .neg 19, .neg 23, .pos 1, .pos 19, .neg 25, .neg 31, .neg 40, .pos 1, .pos 31, .pos 25, .neg 19, .neg 1, .neg 1, .neg 1, .pos 38, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 19, .neg 25, .neg 31, .pos 1, .pos 25, .neg 30, .neg 43, .neg 49, .pos 1, .pos 43, .pos 30, .neg 25, .neg 1, .pos 31, .pos 25, .neg 19, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 38, .pos 1, .pos 1, .pos 1, .pos 19, .neg 25, .neg 31, .pos 1, .pos 25, .neg 30, .neg 46, .neg 56]
  | ⟨2, _⟩ => [.pos 3, .neg 5, .pos 1, .pos 1, .pos 1, .pos 13, .neg 19, .neg 23, .pos 1, .pos 19, .neg 25, .neg 31, .neg 35, .pos 1, .pos 31, .pos 25, .neg 19, .neg 1, .neg 1, .neg 1, .pos 38, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 19, .neg 25, .neg 31, .pos 1, .pos 25, .neg 30, .neg 43, .neg 47, .pos 1, .pos 43, .pos 30, .neg 25, .neg 1, .pos 31, .pos 25, .neg 19, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 38, .pos 1, .pos 1, .pos 1, .pos 19, .neg 25, .neg 31, .pos 1, .pos 25, .neg 30, .neg 46, .neg 51]
  | ⟨3, _⟩ => [.pos 3, .neg 5, .pos 1, .pos 1, .pos 1, .pos 19, .neg 25, .neg 31, .neg 1, .pos 44, .pos 31, .pos 25, .neg 19, .neg 1, .pos 23, .pos 19, .neg 13, .neg 1, .neg 1, .neg 1, .pos 32, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 13, .neg 19, .neg 23, .pos 1, .pos 19, .neg 25, .neg 31, .neg 40, .pos 1, .pos 31, .pos 25, .neg 19, .neg 1, .neg 1, .neg 1, .pos 38, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 19, .neg 25, .neg 31, .pos 1, .pos 25, .neg 30, .neg 43, .neg 49, .pos 1, .pos 43, .pos 30, .neg 25, .neg 1, .pos 31, .pos 25, .neg 19, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 38, .pos 1, .pos 1, .pos 1, .pos 19, .neg 25, .neg 31, .pos 1, .pos 25, .neg 30, .neg 46, .neg 56]
  | ⟨4, _⟩ => [.pos 3, .neg 5, .pos 1, .pos 1, .pos 1, .pos 19, .neg 25, .neg 31, .neg 1, .pos 44, .pos 31, .pos 25, .neg 19, .neg 1, .pos 23, .pos 19, .neg 13, .neg 1, .neg 1, .neg 1, .pos 32, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 13, .neg 19, .neg 23, .pos 1, .pos 19, .neg 25, .neg 31, .neg 40, .pos 1, .pos 31, .pos 25, .neg 19, .neg 1, .neg 1, .neg 1, .pos 38, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 19, .neg 25, .neg 31, .pos 1, .pos 25, .neg 30, .neg 43, .neg 49]

def c5DkV : Fin 5 → Word
  | ⟨0, _⟩ => [.neg 1, .pos 45, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 30, .neg 25, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 37, .pos 1, .pos 1, .pos 1, .pos 25, .neg 30, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 50, .pos 1, .pos 1, .pos 1, .pos 30, .neg 25, .neg 1, .neg 1, .neg 1, .pos 37, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 25, .neg 30, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 45, .pos 1, .pos 1, .pos 1, .pos 30, .neg 25, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 37, .pos 1, .pos 1, .pos 1, .pos 25, .neg 30, .neg 1, .neg 1, .neg 1, .pos 5, .neg 3]
  | ⟨1, _⟩ => [.neg 1, .pos 5, .neg 3]
  | ⟨2, _⟩ => [.pos 1, .pos 46, .pos 30, .neg 25, .neg 1, .pos 31, .pos 25, .neg 19, .neg 1, .neg 1, .neg 1, .pos 38, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 19, .neg 25, .neg 31, .pos 1, .pos 25, .neg 30, .neg 43, .pos 1, .pos 30, .neg 25, .neg 1, .neg 1, .neg 1, .pos 5, .neg 3]
  | ⟨3, _⟩ => [.neg 1, .pos 41, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 30, .neg 25, .neg 1, .neg 1, .neg 1, .pos 5, .neg 3]
  | ⟨4, _⟩ => [.neg 1, .pos 5, .neg 3]

def W5_Dkeep1 (w : Word) : Prop := ∃ i : Fin 5, w = c5DkU i ++ c5DkV i
def B5_Dkeep1 (w : Word) : Prop :=
  w = c5DkU 0 ++ c5DkV 1 ∨ w = c5DkU 1 ++ c5DkV 2 ∨ w = c5DkU 4 ++ c5DkV 3

def W5_Dkeep1_sym (w : Word) : Prop := W5_Dkeep1 w ∨ B5_Dkeep1 (invWord w)
def B5_Dkeep1_sym (w : Word) : Prop := B5_Dkeep1 w ∨ W5_Dkeep1 (invWord w)

def parikhWtDk : SignedLetter → Int
  | .pos 45 => 1
  | .neg 51 => 1
  | .neg 56 => 1
  | .neg 49 => 1
  | .pos 46 => -2
  | .pos 41 => -1
  | _ => 0

def nfa3DkTrans (q : Fin 3) (a : SignedLetter) (q' : Fin 3) : Bool :=
  match q.val, q'.val with
  | 0, 0 => !(a == .pos 44)
  | 0, 2 => (a == .pos 45) || (a == .neg 51) || (a == .pos 41)
  | 1, 0 => a == .neg 56
  | 1, 1 => !(a == .pos 37) && !(a == .pos 41) && !(a == .pos 46)
  | 2, 2 => true
  | _, _ => false

def nfa3_Dkeep1 : PromiseSafeNFA 3 where
  init := fun q => q.val = 0 ∨ q.val = 1
  accept := fun q => q.val = 1 ∨ q.val = 2
  trans := fun q a q' => nfa3DkTrans q a q' = true

def nfa3DkStepMask (st : Bool × Bool × Bool) (a : SignedLetter) : Bool × Bool × Bool :=
  let (s0, s1, s2) := st
  ((s0 && nfa3DkTrans 0 a 0) || (s1 && nfa3DkTrans 1 a 0),
   s1 && nfa3DkTrans 1 a 1,
   (s0 && nfa3DkTrans 0 a 2) || (s2 && nfa3DkTrans 2 a 2))

def nfa3DkRunMask : Word → Bool × Bool × Bool → Bool × Bool × Bool
  | [], st => st
  | a :: rest, st => nfa3DkRunMask rest (nfa3DkStepMask st a)

def nfa3DkAcceptsBool (w : Word) : Bool :=
  let res := nfa3DkRunMask w (true, true, false)
  res.2.1 || res.2.2

theorem nfa3DkAcceptsBool_iff (w : Word) :
    nfa3DkAcceptsBool w = true ↔ nfaAccepts nfa3_Dkeep1 w := by
  let inMask (st : Bool × Bool × Bool) (q : Fin 3) : Prop :=
    match q.val with
    | 0 => st.1 = true
    | 1 => st.2.1 = true
    | _ => st.2.2 = true
  have hstep : ∀ (st : Bool × Bool × Bool) (a : SignedLetter) (q' : Fin 3),
      inMask (nfa3DkStepMask st a) q' ↔ ∃ q : Fin 3, inMask st q ∧ nfa3_Dkeep1.trans q a q' := by
    intro ⟨s0, s1, s2⟩ a ⟨v', hv'⟩
    have hv3 : v' = 0 ∨ v' = 1 ∨ v' = 2 := by omega
    rcases hv3 with rfl | rfl | rfl
    · constructor
      · intro h; simp only [inMask, nfa3DkStepMask, Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with ⟨h0, ht⟩ | ⟨h1, ht⟩
        · exact ⟨0, h0, ht⟩
        · exact ⟨1, h1, ht⟩
      · rintro ⟨⟨v, hv⟩, hst, htr⟩
        have hv3' : v = 0 ∨ v = 1 ∨ v = 2 := by omega
        simp only [inMask, nfa3DkStepMask, Bool.or_eq_true, Bool.and_eq_true]
        rcases hv3' with rfl | rfl | rfl
        · exact Or.inl ⟨hst, htr⟩
        · exact Or.inr ⟨hst, htr⟩
        · simp [nfa3_Dkeep1, nfa3DkTrans] at htr
    · constructor
      · intro h; simp only [inMask, nfa3DkStepMask, Bool.and_eq_true] at h; exact ⟨1, h.1, h.2⟩
      · rintro ⟨⟨v, hv⟩, hst, htr⟩
        have hv3' : v = 0 ∨ v = 1 ∨ v = 2 := by omega
        rcases hv3' with rfl | rfl | rfl
        · simp [nfa3_Dkeep1, nfa3DkTrans] at htr
        · simp only [inMask, nfa3DkStepMask, Bool.and_eq_true]; exact ⟨hst, htr⟩
        · simp [nfa3_Dkeep1, nfa3DkTrans] at htr
    · constructor
      · intro h; simp only [inMask, nfa3DkStepMask, Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with ⟨h0, ht⟩ | ⟨h2, ht⟩
        · exact ⟨0, h0, ht⟩
        · exact ⟨2, h2, ht⟩
      · rintro ⟨⟨v, hv⟩, hst, htr⟩
        have hv3' : v = 0 ∨ v = 1 ∨ v = 2 := by omega
        simp only [inMask, nfa3DkStepMask, Bool.or_eq_true, Bool.and_eq_true]
        rcases hv3' with rfl | rfl | rfl
        · exact Or.inl ⟨hst, htr⟩
        · simp [nfa3_Dkeep1, nfa3DkTrans] at htr
        · exact Or.inr ⟨hst, htr⟩
  have hrun : ∀ (u : Word) (st : Bool × Bool × Bool) (qf : Fin 3),
      inMask (nfa3DkRunMask u st) qf ↔ ∃ q0 : Fin 3, inMask st q0 ∧ nfaRun nfa3_Dkeep1 q0 u qf := by
    intro u
    induction u with
    | nil =>
      intro st qf; constructor
      · intro h; exact ⟨qf, h, rfl⟩
      · rintro ⟨q0, h, rfl⟩; exact h
    | cons a rest ih =>
      intro st qf
      change inMask (nfa3DkRunMask rest (nfa3DkStepMask st a)) qf ↔ _
      rw [ih]
      constructor
      · rintro ⟨q1, hq1, hrr⟩
        rcases (hstep st a q1).mp hq1 with ⟨q0, hq0, ht⟩
        exact ⟨q0, hq0, q1, ht, hrr⟩
      · rintro ⟨q0, hq0, q1, ht, hrr⟩
        exact ⟨q1, (hstep st a q1).mpr ⟨q0, hq0, ht⟩, hrr⟩
  have hinit : ∀ q0 : Fin 3, inMask (true, true, false) q0 ↔ nfa3_Dkeep1.init q0 := by
    intro ⟨v, hv⟩
    have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases hv3 with rfl | rfl | rfl <;> simp [inMask, nfa3_Dkeep1]
  unfold nfa3DkAcceptsBool
  simp only [Bool.or_eq_true]
  constructor
  · rintro (h1 | h2)
    · rcases (hrun w (true, true, false) 1).mp h1 with ⟨q0, hq0, hr⟩
      exact ⟨q0, 1, (hinit q0).mp hq0, hr, Or.inl rfl⟩
    · rcases (hrun w (true, true, false) 2).mp h2 with ⟨q0, hq0, hr⟩
      exact ⟨q0, 2, (hinit q0).mp hq0, hr, Or.inr rfl⟩
  · rintro ⟨q0, ⟨vf, hvf⟩, hi, hr, hacc⟩
    rcases hacc with h1 | h2
    · have : vf = 1 := h1; subst this
      exact Or.inl ((hrun w (true, true, false) 1).mpr ⟨q0, (hinit q0).mpr hi, hr⟩)
    · have : vf = 2 := h2; subst this
      exact Or.inr ((hrun w (true, true, false) 2).mpr ⟨q0, (hinit q0).mpr hi, hr⟩)

private def checkDkeep1Words : Bool :=
  checkAllFin 5 (fun i => validWordBool (c5DkU i ++ c5DkV i) && isInPdBool (c5DkU i ++ c5DkV i)) &&
  validWordBool (c5DkU 0 ++ c5DkV 1) && isNotInPdBool (c5DkU 0 ++ c5DkV 1) &&
  validWordBool (c5DkU 1 ++ c5DkV 2) && isNotInPdBool (c5DkU 1 ++ c5DkV 2) &&
  validWordBool (c5DkU 4 ++ c5DkV 3) && isNotInPdBool (c5DkU 4 ++ c5DkV 3) &&
  isNotInPdBool (c5DkU 0 ++ c5DkV 2) &&
  isNotInPdBool (c5DkU 0 ++ c5DkV 3) &&
  isNotInPdBool (c5DkU 4 ++ c5DkV 2)

section
set_option maxRecDepth 4096
private theorem checkDkeep1Words_ok : checkDkeep1Words = true := rfl
private theorem dk_parikh_w0 : parikhSum parikhWtDk (c5DkU 0 ++ c5DkV 0) = 1 := rfl
private theorem dk_parikh_w1 : parikhSum parikhWtDk (c5DkU 1 ++ c5DkV 1) = 2 := rfl
private theorem dk_parikh_w2 : parikhSum parikhWtDk (c5DkU 2 ++ c5DkV 2) = -1 := rfl
private theorem dk_parikh_w3 : parikhSum parikhWtDk (c5DkU 3 ++ c5DkV 3) = 1 := rfl
private theorem dk_parikh_w4 : parikhSum parikhWtDk (c5DkU 4 ++ c5DkV 4) = 1 := rfl
private theorem dk_parikh_b0 : parikhSum parikhWtDk (c5DkU 0 ++ c5DkV 1) = 0 := rfl
private theorem dk_parikh_b1 : parikhSum parikhWtDk (c5DkU 1 ++ c5DkV 2) = 0 := rfl
private theorem dk_parikh_b2 : parikhSum parikhWtDk (c5DkU 4 ++ c5DkV 3) = 0 := rfl
private theorem dk_nfa3_ok :
    checkAllFin 5 (fun i => nfa3DkAcceptsBool (c5DkU i ++ c5DkV i)) = true ∧
    nfa3DkAcceptsBool (c5DkU 0 ++ c5DkV 1) = false ∧
    nfa3DkAcceptsBool (c5DkU 1 ++ c5DkV 2) = false ∧
    nfa3DkAcceptsBool (c5DkU 4 ++ c5DkV 3) = false := ⟨rfl, rfl, rfl, rfl⟩
end

/-- `[机证]` PILLAR 2 HEADLINE — Certified Non-`B_3` (Zero-Church-Numeral) 24-Cell Closed-UTLC
    `D5R_B3_Dkeep1_cbac` Step-331 Dichotomy (`0` diffs vs exact RationalNet):
      1. Full `P_d` soundness of the 8-word Type-II `C_5` sub-promise `(W5_Dkeep1, B5_Dkeep1)`,
      2. Exact sub-promise separation `r_K(W5_Dkeep1; B5_Dkeep1) = 2 < 3 = r_+ = r_NFA` over EVERY
         `OrderedFieldK K` (explicit 6-letter 2D signed Parikh WFA + explicit 3-state `nfa3_Dkeep1`!),
      3. Zero-ancestor involution-closure collapse `r_K(W5_Dkeep1_sym; B5_Dkeep1_sym) >= 3`,
         `r_+ >= 3`, `r_NFA >= 3` on those exact 8 words ALONE! -/
theorem theorem_nonB3_Dkeep1_step331_C5_and_involution_K3_dichotomy (K : Type) [OrderedFieldK K] :
    utD5R_Dkeep1.isClosed 0 = true ∧
    (∀ w, W5_Dkeep1 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B5_Dkeep1 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ rep : LinearRep K 1, ¬ SignedPromiseCertifies rep W5_Dkeep1 B5_Dkeep1) ∧
    SignedPromiseCertifies (parikhRep2Gen K parikhWtDk) W5_Dkeep1 B5_Dkeep1 ∧
    (∀ nn : NonNegLinearRep K 2, ¬ NonNegPromiseCertifies nn W5_Dkeep1 B5_Dkeep1) ∧
    (∀ A : PromiseSafeNFA 2, ¬ NFAPromiseCertifies A W5_Dkeep1 B5_Dkeep1) ∧
    NFAPromiseCertifies nfa3_Dkeep1 W5_Dkeep1 B5_Dkeep1 ∧
    NonNegPromiseCertifies (nfaToNonNeg K nfa3_Dkeep1) W5_Dkeep1 B5_Dkeep1 ∧
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W5_Dkeep1_sym B5_Dkeep1_sym) ∧
    (∀ r < 3, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W5_Dkeep1_sym B5_Dkeep1_sym) ∧
    (∀ r < 3, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W5_Dkeep1_sym B5_Dkeep1_sym) := by
  have hc := checkDkeep1Words_ok
  unfold checkDkeep1Words at hc
  simp only [Bool.and_eq_true] at hc
  have hrow := checkAllFin_true hc.1.1.1.1.1.1.1.1.1
  have hu31 : c5DkU 3 = c5DkU 1 := rfl
  have hv41 : c5DkV 4 = c5DkV 1 := rfl
  have hrk2 : ∀ rep : LinearRep K 1, ¬ SignedPromiseCertifies rep W5_Dkeep1 B5_Dkeep1 := by
    let u2 : Fin 2 → Word | ⟨0, _⟩ => c5DkU 0 | ⟨1, _⟩ => c5DkU 1
    let v2 : Fin 2 → Word | ⟨0, _⟩ => c5DkV 0 | ⟨1, _⟩ => c5DkV 1
    exact (theorem_triangular_Km_rank_ge_m K 2 W5_Dkeep1 B5_Dkeep1 u2 v2
      (fun ⟨i, hi⟩ => by
        have h2 : i = 0 ∨ i = 1 := by omega
        rcases h2 with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩)
      (fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
        dsimp only at hij
        have hi0 : i = 0 := by omega
        have hj1 : j = 1 := by omega
        subst hi0; subst hj1; exact Or.inl rfl)).1 1 (by decide)
  have hparikh : SignedPromiseCertifies (parikhRep2Gen K parikhWtDk) W5_Dkeep1 B5_Dkeep1 := by
    constructor
    · rintro w ⟨⟨i, hi⟩, rfl⟩
      rw [parikhRep2Gen_eval]
      have h5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases h5 with rfl | rfl | rfl | rfl | rfl
      · change OrderedFieldK.intCast K (parikhSum parikhWtDk (c5DkU 0 ++ c5DkV 0)) ≠ FieldK.zero
        rw [dk_parikh_w0]; exact OrderedFieldK.intCast_ne_zero_of_ne_zero (by decide)
      · change OrderedFieldK.intCast K (parikhSum parikhWtDk (c5DkU 1 ++ c5DkV 1)) ≠ FieldK.zero
        rw [dk_parikh_w1]; exact OrderedFieldK.intCast_ne_zero_of_ne_zero (by decide)
      · change OrderedFieldK.intCast K (parikhSum parikhWtDk (c5DkU 2 ++ c5DkV 2)) ≠ FieldK.zero
        rw [dk_parikh_w2]; exact OrderedFieldK.intCast_ne_zero_of_ne_zero (by decide)
      · change OrderedFieldK.intCast K (parikhSum parikhWtDk (c5DkU 3 ++ c5DkV 3)) ≠ FieldK.zero
        rw [dk_parikh_w3]; exact OrderedFieldK.intCast_ne_zero_of_ne_zero (by decide)
      · change OrderedFieldK.intCast K (parikhSum parikhWtDk (c5DkU 4 ++ c5DkV 4)) ≠ FieldK.zero
        rw [dk_parikh_w4]; exact OrderedFieldK.intCast_ne_zero_of_ne_zero (by decide)
    · rintro w (rfl | rfl | rfl)
      · rw [parikhRep2Gen_eval, dk_parikh_b0]; rfl
      · rw [parikhRep2Gen_eval, dk_parikh_b1]; rfl
      · rw [parikhRep2Gen_eval, dk_parikh_b2]; rfl
  have hc5 := theorem_c5_nonneg_and_nfa_ge_3 K W5_Dkeep1 B5_Dkeep1 c5DkU c5DkV
    (fun i => ⟨i, rfl⟩)
    (Or.inl (Or.inl rfl))
    (Or.inl (Or.inr (Or.inl rfl)))
    (Or.inr (by rw [hu31]; exact Or.inr (Or.inl rfl)))
    (Or.inr (Or.inr (Or.inr rfl)))
    (Or.inr (by rw [hv41]; exact Or.inl rfl))
  have hnfa3 : NFAPromiseCertifies nfa3_Dkeep1 W5_Dkeep1 B5_Dkeep1 := by
    constructor
    · rintro w ⟨i, rfl⟩
      exact (nfa3DkAcceptsBool_iff _).mp (checkAllFin_true dk_nfa3_ok.1 i)
    · rintro w (rfl | rfl | rfl) hacc
      · have h := (nfa3DkAcceptsBool_iff _).mpr hacc; rw [dk_nfa3_ok.2.1] at h; cases h
      · have h := (nfa3DkAcceptsBool_iff _).mpr hacc; rw [dk_nfa3_ok.2.2.1] at h; cases h
      · have h := (nfa3DkAcceptsBool_iff _).mpr hacc; rw [dk_nfa3_ok.2.2.2] at h; cases h
  have hSym := theorem_involution_shared_c5_forces_k3 W5_Dkeep1_sym B5_Dkeep1_sym
    (fun w => by simp only [W5_Dkeep1_sym, B5_Dkeep1_sym, invWord_invWord, Or.comm])
    c5DkU c5DkV hu31 hv41
    (Or.inl ⟨1, rfl⟩) (Or.inl ⟨3, rfl⟩) (Or.inl ⟨4, rfl⟩)
    (Or.inl (Or.inl rfl)) (Or.inl (Or.inr (Or.inl rfl))) (Or.inl (Or.inr (Or.inr rfl)))
  refine ⟨utD5R_Dkeep1_isClosed, ?_, ?_, hrk2, hparikh, hc5.1, hc5.2, hnfa3,
    theorem_nfa_compiles_to_nonneg K nfa3_Dkeep1 W5_Dkeep1 B5_Dkeep1 hnfa3,
    hSym.1 K, hSym.2.1 K, hSym.2.2⟩
  · rintro w ⟨i, rfl⟩
    have hi := hrow i; simp only [Bool.and_eq_true] at hi
    exact ⟨validWord_of_bool hi.1, inPd_of_isInPdBool hi.2⟩
  · rintro w (rfl | rfl | rfl)
    · exact ⟨validWord_of_bool hc.1.1.1.1.1.1.1.1.2, not_inPd_of_isNotInPdBool hc.1.1.1.1.1.1.1.2⟩
    · exact ⟨validWord_of_bool hc.1.1.1.1.1.1.2, not_inPd_of_isNotInPdBool hc.1.1.1.1.1.2⟩
    · exact ⟨validWord_of_bool hc.1.1.1.1.2, not_inPd_of_isNotInPdBool hc.1.1.1.2⟩

-- ============================================================================
-- SECTION 8: UNIFIED SPRINT 50E MASTER THEOREM
-- ============================================================================

/-- `[机证]` SPRINT 50E MASTER THEOREM:
    1. Universal all-`k` (`k >= 1`) real closed-UTLC `r_K = 2*k < 3*k = r_+ = r_NFA` separation
       directly on the unbounded 11-rule dynamic S8S10 reducer (`utTowerB2Sol (10 * k + 1)`),
    2. Closedness of `utParNestL k` for all `k` (with Disjoint-Union Collapse proved separately),
    3. Zero-ancestor Involution `C_5 => K_3` collapse on `nest_L_k3_d4`'s 8-word crown jewel ALONE,
    4. Pure-kernel certified non-`B_3` (0 Church numerals!) 24-cell `utD5R_Dkeep1` step-331
       exact `2 < 3` separation & simultaneous zero-ancestor involution-closure `K_3` collapse! -/
theorem track50e_master (K : Type) [OrderedFieldK K] :
    (∀ k : Nat, 1 ≤ k →
      ∃ (ct : UTerm), ct.isClosed 0 = true ∧
        ∃ (tr : List Word) (stEnd : NetState) (W_sub B_sub : Word → Prop),
          NetSteps (compileUTerm ct) (200 * k * k + 90 * k + 6) tr stEnd ∧
          tr.length = 5 * k * (5 * k + 1) ∧
          (∀ w, W_sub w → W_reach tr w) ∧
          (∀ w, B_sub w → B_reach tr w) ∧
          (∀ r < 2 * k, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_sub B_sub) ∧
          (∃ rep : LinearRep K (2 * k), SignedPromiseCertifies rep W_sub B_sub) ∧
          (∀ r < 3 * k, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_sub B_sub) ∧
          (∀ r < 3 * k, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_sub B_sub) ∧
          (∃ A : PromiseSafeNFA (3 * k), NFAPromiseCertifies A W_sub B_sub ∧
            NonNegPromiseCertifies (nfaToNonNeg K A) W_sub B_sub)) ∧
    (∀ k : Nat, (utParNestL k).isClosed 0 = true) ∧
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W5_NestL873_sym B5_NestL873_sym) ∧
    (utD5R_Dkeep1.isClosed 0 = true ∧
     (∀ rep : LinearRep K 1, ¬ SignedPromiseCertifies rep W5_Dkeep1 B5_Dkeep1) ∧
     SignedPromiseCertifies (parikhRep2Gen K parikhWtDk) W5_Dkeep1 B5_Dkeep1 ∧
     (∀ nn : NonNegLinearRep K 2, ¬ NonNegPromiseCertifies nn W5_Dkeep1 B5_Dkeep1) ∧
     NFAPromiseCertifies nfa3_Dkeep1 W5_Dkeep1 B5_Dkeep1 ∧
     (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W5_Dkeep1_sym B5_Dkeep1_sym)) := by
  refine ⟨?_, utParNestL_isClosed, theorem_nestL_8word_involution_closure_forces_K3.1 K, ?_⟩
  · intro k hk
    obtain ⟨ct, hcl, tr, stEnd, W_sub, B_sub, hst, hlen, hW, hB, hRKlb, hRKub, hRPlb, hNFAlb, A, hA, hANN⟩ :=
      theorem_unbounded_all_k_closed_UTLC_2k_vs_3k_separation k hk
    exact ⟨ct, hcl, tr, stEnd, W_sub, B_sub, hst, hlen, hW, hB, hRKlb K, hRKub K, hRPlb K, hNFAlb, A, hA, hANN K⟩
  · have hDk := theorem_nonB3_Dkeep1_step331_C5_and_involution_K3_dichotomy K
    exact ⟨hDk.1, hDk.2.2.2.1, hDk.2.2.2.2.1, hDk.2.2.2.2.2.1, hDk.2.2.2.2.2.2.2.1, hDk.2.2.2.2.2.2.2.2.2.1⟩

end Track50E
