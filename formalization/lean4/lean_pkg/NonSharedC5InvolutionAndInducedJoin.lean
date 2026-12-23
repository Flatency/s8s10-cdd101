/-
  Track 51E:
    Pillar 1 — Complete Involution-Closure `C_5` Classification (8-Word vs 9-Word vs 10-Word)
               & Universal All-`k` Involution-Symmetric Induced `Join^k C_5` over `P_d`:
                 * `theorem_typeI_c5_all_endpoints_distinct`: `P_d` interval duality forces ALL 5
                   prefixes and ALL 5 suffixes of ANY Type-I `C_5` to be pairwise distinct (10-word only).
                 * `theorem_typeII_c5_endpoint_dichotomy`: Complete classification of ALL endpoint
                   sharings in ANY `P_d`-valid Type-II `C_5` (`0->1->2, 0->4->3->2`):
                     - Comparable pairs are strictly distinct by `P_d` interval duality;
                     - Illegal sharings (`u 1 = u 4` or `v 1 = v 3`) force a PRIMAL `K_3` (`r_K >= 3`);
                     - 8-word sharing (`u 3 = u 1 ∧ v 4 = v 1`) collapses to a DUAL `K_3` (`r_K >= 3`)
                       under ANY involution-symmetric promise (`B w ↔ W (invWord w)`);
                     - Exact sharp survival threshold: ALL FOUR non-8-word patterns (9-word Type-IIA,
                       9-word Type-IIB, 10-word Type-II, 10-word Type-I) SURVIVE full involution closure!
                 * `theorem_involution_symmetric_9_and_10_word_survival`: Explicit 100% `P_d`-sound,
                   100% involution-symmetric, 100% triangle-free (`omega = 2 < 3 = chi`) witnesses for
                   ALL FOUR surviving classes, each with exact `r_K = 2 < 3 = r_+ = r_NFA`!
                 * `theorem_all_k_involution_symmetric_induced_join_c5`: Universal all-`k` (`k >= 1`)
                   involution-symmetric `P_d`-valid INDUCED `Join^k C_5` (all intra-block non-edges
                   genuinely absent from `B_joinSym k`) with EXACT `r_K = 2*k < 3*k = r_+ = r_NFA`!

    Pillar 2 — Algebraic Induced Join Criterion & Real Closed-UTLC Breakthroughs:
                 * `theorem_induced_join_c5_criterion`: General criterion proving exact induced
                   `r_K = 2*k < 3*k = r_+ = r_NFA` whenever `k` induced `C_5` blocks combine under
                   unique-marker monotone cross-block separation without closing intra-block chords.
                 * `theorem_nestLK4D5E1_involution_symmetric_C5_separation` &
                   `theorem_mut9_zeroChurch_involution_symmetric_C5_separation`: Pure-kernel
                   certifications of TWO independent real closed-UTLC 9-word-origin Type-IIB `C_5`s
                   (`utNestLK4D5E1` step 1464 and zero-Church-numeral 28-cell `utMut9_MixL3R4_Dkeep1`
                   step 466, both 0 diffs vs exact RationalNet) whose FULL INVOLUTION CLOSURES
                   (`B w ↔ W (invWord w)`) stay 100% triangle-free at ALL splits with exact
                   `r_K = 2 < 3 <= r_+ = r_NFA` via explicit 7-letter and 8-letter 2D Parikh WFAs!
                 * `theorem_H7_4critical_nonneg_and_nfa_ge_4`, `theorem_H7_abstract_signed_rank_3_vs_nonneg_4`,
                   and `theorem_nestLK4D5E1_step1464_H7_chi_ge_4_and_rplus_ge_4`: Pure-kernel proof that
                   the 7-vertex, 12-edge, `K_4`-free 4-critical graph `H_7` (embedded directly inside
                   the unfiltered FIFO step-1464 trace of `utNestLK4D5E1`, where empirical `omega = 3`)
                   forces `chi >= 4`, `r_+ >= 4`, and `r_NFA >= 4`, while having abstract signed rank 3!

  Standalone Init-only Lean 4.24.0 formalization (zero extra dependencies, zero placeholders).
-/

namespace Track51E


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

/-- Underlying timestamp index of a signed letter. -/
def SignedLetter.idx : SignedLetter → Nat
  | .pos e => e
  | .neg e => e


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



-- ============================================================================
-- SECTION 3: COMPLETE 8/9/10-WORD `C_5` INVOLUTION-CLOSURE CLASSIFICATION
-- ============================================================================

/-- `P_d` interval duality: if `u_a ++ v_a ∈ P_d`, `u_b ++ v_b ∈ P_d`, and `u_a ++ v_b ∉ P_d`,
    then `eval(u_a) < eval(v_b⁻¹)` and strictly `eval(u_a) < eval(u_b)` and `eval(v_a⁻¹) < eval(v_b⁻¹)`. -/
theorem theorem_Pd_edge_strict_endpoints {ua va ub vb : Word}
    (hua : ValidWord ua) (hva : ValidWord va) (hub : ValidWord ub) (hvb : ValidWord vb)
    (hda : inPd (ua ++ va)) (hdb : inPd (ub ++ vb)) (he : ¬ inPd (ua ++ vb)) :
    ptLt (evalWord ua [0]) (evalWord (invWord vb) [0]) ∧
    ptLt (evalWord ua [0]) (evalWord ub [0]) ∧
    ptLt (evalWord (invWord va) [0]) (evalWord (invWord vb) [0]) := by
  have hla : ptLe (evalWord (invWord va) [0]) (evalWord ua [0]) :=
    (theorem_Pd_interval_duality hua hva).mp hda
  have hlb : ptLe (evalWord (invWord vb) [0]) (evalWord ub [0]) :=
    (theorem_Pd_interval_duality hub hvb).mp hdb
  have hnotle : ¬ ptLe (evalWord (invWord vb) [0]) (evalWord ua [0]) :=
    fun h => he ((theorem_Pd_interval_duality hua hvb).mpr h)
  have hgap : ptLt (evalWord ua [0]) (evalWord (invWord vb) [0]) := ptLt_of_not_ptLe hnotle
  have hlt_u : ptLt (evalWord ua [0]) (evalWord ub [0]) := ptLt_of_ptLt_of_ptLe hgap hlb
  have hlt_v : ptLt (evalWord (invWord va) [0]) (evalWord (invWord vb) [0]) := by
    rcases hla with heq | hlt
    · rwa [heq]
    · exact ptLt_trans hlt hgap
  exact ⟨hgap, hlt_u, hlt_v⟩

theorem ne_of_ptLt_eval_u {ua ub : Word} (h : ptLt (evalWord ua [0]) (evalWord ub [0])) :
    ua ≠ ub := fun heq => ptLt_irrefl _ (heq ▸ h)

theorem ne_of_ptLt_eval_inv_v {va vb : Word} (h : ptLt (evalWord (invWord va) [0]) (evalWord (invWord vb) [0])) :
    va ≠ vb := fun heq => ptLt_irrefl _ (heq ▸ h)

/-- `[机证]` TYPE-I `C_5` STRICT 10-WORD THEOREM:
    For ANY `P_d`-valid Type-I `C_5` (`0->1->2->3->4` and `0->4`), ALL FIVE prefixes `u 0..4`
    are pairwise distinct AND ALL FIVE suffixes `v 0..4` are pairwise distinct!
    Hence ZERO endpoint sharing is possible for Type-I `C_5` over `P_d`. -/
theorem theorem_typeI_c5_all_endpoints_distinct
    (u v : Fin 5 → Word)
    (hVu : ∀ i, ValidWord (u i)) (hVv : ∀ i, ValidWord (v i))
    (hdiag : ∀ i, inPd (u i ++ v i))
    (h01 : ¬ inPd (u 0 ++ v 1)) (h12 : ¬ inPd (u 1 ++ v 2))
    (h23 : ¬ inPd (u 2 ++ v 3)) (h34 : ¬ inPd (u 3 ++ v 4)) :
    ∀ i j : Fin 5, i ≠ j → u i ≠ u j ∧ v i ≠ v j := by
  have e01 := theorem_Pd_edge_strict_endpoints (hVu 0) (hVv 0) (hVu 1) (hVv 1) (hdiag 0) (hdiag 1) h01
  have e12 := theorem_Pd_edge_strict_endpoints (hVu 1) (hVv 1) (hVu 2) (hVv 2) (hdiag 1) (hdiag 2) h12
  have e23 := theorem_Pd_edge_strict_endpoints (hVu 2) (hVv 2) (hVu 3) (hVv 3) (hdiag 2) (hdiag 3) h23
  have e34 := theorem_Pd_edge_strict_endpoints (hVu 3) (hVv 3) (hVu 4) (hVv 4) (hdiag 3) (hdiag 4) h34
  have hmono : ∀ i j : Fin 5, i.val < j.val →
      ptLt (evalWord (u i) [0]) (evalWord (u j) [0]) ∧
      ptLt (evalWord (invWord (v i)) [0]) (evalWord (invWord (v j)) [0]) := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    dsimp only at hab
    have hstep : ∀ k : Nat, (hk : k < 4) →
        ptLt (evalWord (u ⟨k, by omega⟩) [0]) (evalWord (u ⟨k + 1, by omega⟩) [0]) ∧
        ptLt (evalWord (invWord (v ⟨k, by omega⟩)) [0]) (evalWord (invWord (v ⟨k + 1, by omega⟩)) [0]) := by
      intro k hk
      have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl
      · exact ⟨e01.2.1, e01.2.2⟩
      · exact ⟨e12.2.1, e12.2.2⟩
      · exact ⟨e23.2.1, e23.2.2⟩
      · exact ⟨e34.2.1, e34.2.2⟩
    have hchain : ∀ d : Nat, ∀ s : Nat, (hs : s + d + 1 < 5) →
        ptLt (evalWord (u ⟨s, by omega⟩) [0]) (evalWord (u ⟨s + d + 1, hs⟩) [0]) ∧
        ptLt (evalWord (invWord (v ⟨s, by omega⟩)) [0]) (evalWord (invWord (v ⟨s + d + 1, hs⟩)) [0]) := by
      intro d
      induction d with
      | zero => intro s hs; exact hstep s (by omega)
      | succ d' ih =>
        intro s hs
        have h1 := ih s (by omega)
        have h2 := hstep (s + d' + 1) (by omega)
        exact ⟨ptLt_trans h1.1 h2.1, ptLt_trans h1.2 h2.2⟩
    have hEq : a + (b - a - 1) + 1 = b := by omega
    have hr := hchain (b - a - 1) a (by omega)
    have hbf : (⟨a + (b - a - 1) + 1, by omega⟩ : Fin 5) = ⟨b, hb⟩ := Fin.ext hEq
    rw [hbf] at hr
    exact hr
  intro i j hij
  by_cases hlt : i.val < j.val
  · have h := hmono i j hlt
    exact ⟨ne_of_ptLt_eval_u h.1, ne_of_ptLt_eval_inv_v h.2⟩
  · have hgt : j.val < i.val := by
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      omega
    have h := hmono j i hgt
    exact ⟨(ne_of_ptLt_eval_u h.1).symm, (ne_of_ptLt_eval_inv_v h.2).symm⟩

/-- `[机证]` Zero-Ancestor Involution `C_5 => K_3` Obstruction (8-word Type-II collapse):
    On ANY involution-symmetric promise (`B w ↔ W (invWord w)`), any 8-word shared-endpoint
    Type-II `C_5` (`u 3 = u 1 ∧ v 4 = v 1`) unconditionally contains a dual triangular `K_3`,
    forcing `r_K >= 3`, `r_+ >= 3`, and `r_NFA >= 3` over EVERY field `K`! -/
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
    · change W (invWord (v 1) ++ invWord (u 0)); rw [← invWord_append]; exact (hInv _).mp hb01
    · change W (invWord (v 3) ++ invWord (u 4)); rw [← invWord_append]; exact (hInv _).mp hb43
    · change W (invWord (v 2) ++ invWord (u 1)); rw [← invWord_append]; exact (hInv _).mp hb12
  have hupper : ∀ i j : Fin 3, i.val < j.val → B (kU i ++ kV j) := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    dsimp only at hij
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change B (invWord (v 1) ++ invWord (u 4)); rw [← invWord_append, hInv, invWord_invWord, ← hv41]; exact hw4
    · change B (invWord (v 1) ++ invWord (u 1)); rw [← invWord_append, hInv, invWord_invWord]; exact hw1
    · change B (invWord (v 3) ++ invWord (u 1)); rw [← invWord_append, hInv, invWord_invWord, ← hu31]; exact hw3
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

/-- `[机证]` COMPLETE TYPE-II `C_5` ENDPOINT-SHARING CLASSIFICATION THEOREM:
    For ANY `P_d`-valid Type-II `C_5` (`0->1->2, 0->4->3->2`) inside a promise `(W, B)`:
      1. Every comparable pair (`(0,1),(0,2),(0,3),(0,4),(1,2),(4,3),(4,2),(3,2)`) has strictly
         distinct `u` and strictly distinct `v`!
      2. Illegal single-sharing `u 1 = u 4` unconditionally forces a PRIMAL `K_3` on `(1, 3, 2)`
         (`r_K >= 3` over EVERY field `K`, BEFORE involution!).
      3. Illegal single-sharing `v 1 = v 3` unconditionally forces a PRIMAL `K_3` on `(0, 4, 1)`
         (`r_K >= 3` over EVERY field `K`, BEFORE involution!).
      4. 8-word double-sharing `u 3 = u 1 ∧ v 4 = v 1` under ANY involution-symmetric promise
         unconditionally forces a DUAL `K_3` (`r_K >= 3` over EVERY field `K`)!
    Therefore ONLY the 9-word (`u 3 = u 1 ∧ v 4 ≠ v 1` or `u 3 ≠ u 1 ∧ v 4 = v 1`) and 10-word
    (`u 3 ≠ u 1 ∧ v 4 ≠ v 1`) Type-II cases can remain triangle-free under involution closure! -/
theorem theorem_typeII_c5_endpoint_dichotomy
    (W B : Word → Prop) (u v : Fin 5 → Word)
    (hVu : ∀ i, ValidWord (u i)) (hVv : ∀ i, ValidWord (v i))
    (hW_pd : ∀ w, W w → inPd w) (hB_npd : ∀ w, B w → ¬ inPd w)
    (hdiag : ∀ i : Fin 5, W (u i ++ v i))
    (h01 : B (u 0 ++ v 1)) (h12 : B (u 1 ++ v 2))
    (h04 : B (u 0 ++ v 4)) (h43 : B (u 4 ++ v 3)) (h32 : B (u 3 ++ v 2)) :
    -- (1) All 8 comparable pairs have strictly distinct endpoints:
    ((u 0 ≠ u 1 ∧ v 0 ≠ v 1) ∧ (u 0 ≠ u 2 ∧ v 0 ≠ v 2) ∧ (u 0 ≠ u 3 ∧ v 0 ≠ v 3) ∧ (u 0 ≠ u 4 ∧ v 0 ≠ v 4) ∧
     (u 1 ≠ u 2 ∧ v 1 ≠ v 2) ∧ (u 4 ≠ u 3 ∧ v 4 ≠ v 3) ∧ (u 4 ≠ u 2 ∧ v 4 ≠ v 2) ∧ (u 3 ≠ u 2 ∧ v 3 ≠ v 2)) ∧
    -- (2) Illegal sharing `u 1 = u 4` forces PRIMAL `K_3` (before involution!):
    (u 1 = u 4 → ∀ (K : Type) [FieldK K], ∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
    -- (3) Illegal sharing `v 1 = v 3` forces PRIMAL `K_3` (before involution!):
    (v 1 = v 3 → ∀ (K : Type) [FieldK K], ∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
    -- (4) 8-word sharing `u 3 = u 1 ∧ v 4 = v 1` collapses under involution symmetry:
    ((∀ w, B w ↔ W (invWord w)) → u 3 = u 1 → v 4 = v 1 →
      ∀ (K : Type) [FieldK K], ∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) := by
  have hd : ∀ i, inPd (u i ++ v i) := fun i => hW_pd _ (hdiag i)
  have e01 := theorem_Pd_edge_strict_endpoints (hVu 0) (hVv 0) (hVu 1) (hVv 1) (hd 0) (hd 1) (hB_npd _ h01)
  have e12 := theorem_Pd_edge_strict_endpoints (hVu 1) (hVv 1) (hVu 2) (hVv 2) (hd 1) (hd 2) (hB_npd _ h12)
  have e04 := theorem_Pd_edge_strict_endpoints (hVu 0) (hVv 0) (hVu 4) (hVv 4) (hd 0) (hd 4) (hB_npd _ h04)
  have e43 := theorem_Pd_edge_strict_endpoints (hVu 4) (hVv 4) (hVu 3) (hVv 3) (hd 4) (hd 3) (hB_npd _ h43)
  have e32 := theorem_Pd_edge_strict_endpoints (hVu 3) (hVv 3) (hVu 2) (hVv 2) (hd 3) (hd 2) (hB_npd _ h32)
  refine ⟨⟨⟨ne_of_ptLt_eval_u e01.2.1, ne_of_ptLt_eval_inv_v e01.2.2⟩,
           ⟨ne_of_ptLt_eval_u (ptLt_trans e01.2.1 e12.2.1), ne_of_ptLt_eval_inv_v (ptLt_trans e01.2.2 e12.2.2)⟩,
           ⟨ne_of_ptLt_eval_u (ptLt_trans e04.2.1 e43.2.1), ne_of_ptLt_eval_inv_v (ptLt_trans e04.2.2 e43.2.2)⟩,
           ⟨ne_of_ptLt_eval_u e04.2.1, ne_of_ptLt_eval_inv_v e04.2.2⟩,
           ⟨ne_of_ptLt_eval_u e12.2.1, ne_of_ptLt_eval_inv_v e12.2.2⟩,
           ⟨ne_of_ptLt_eval_u e43.2.1, ne_of_ptLt_eval_inv_v e43.2.2⟩,
           ⟨ne_of_ptLt_eval_u (ptLt_trans e43.2.1 e32.2.1), ne_of_ptLt_eval_inv_v (ptLt_trans e43.2.2 e32.2.2)⟩,
           ⟨ne_of_ptLt_eval_u e32.2.1, ne_of_ptLt_eval_inv_v e32.2.2⟩⟩, ?_, ?_, ?_⟩
  · -- Primal K_3 on (1, 3, 2) when u 1 = u 4
    intro hu14 K _
    let kU : Fin 3 → Word | ⟨0, _⟩ => u 1 | ⟨1, _⟩ => u 3 | ⟨2, _⟩ => u 2
    let kV : Fin 3 → Word | ⟨0, _⟩ => v 1 | ⟨1, _⟩ => v 3 | ⟨2, _⟩ => v 2
    exact (theorem_triangular_Km_rank_ge_m K 3 W B kU kV
      (fun ⟨i, hi⟩ => by
        have h3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases h3 with rfl | rfl | rfl
        · exact hdiag 1
        · exact hdiag 3
        · exact hdiag 2)
      (fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
        dsimp only at hij
        have h3 : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
        rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · change B (u 1 ++ v 3); rw [hu14]; exact h43
        · exact h12
        · exact h32)).1
  · -- Primal K_3 on (0, 4, 1) when v 1 = v 3
    intro hv13 K _
    let kU : Fin 3 → Word | ⟨0, _⟩ => u 0 | ⟨1, _⟩ => u 4 | ⟨2, _⟩ => u 1
    let kV : Fin 3 → Word | ⟨0, _⟩ => v 0 | ⟨1, _⟩ => v 4 | ⟨2, _⟩ => v 1
    exact (theorem_triangular_Km_rank_ge_m K 3 W B kU kV
      (fun ⟨i, hi⟩ => by
        have h3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases h3 with rfl | rfl | rfl
        · exact hdiag 0
        · exact hdiag 4
        · exact hdiag 1)
      (fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
        dsimp only at hij
        have h3 : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
        rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h04
        · exact h01
        · change B (u 4 ++ v 1); rw [hv13]; exact h43)).1
  · intro hInv hu31 hv41 K _
    exact (theorem_involution_shared_c5_forces_k3 W B hInv u v hu31 hv41
      (hdiag 1) (hdiag 3) (hdiag 4) h01 h12 h43).1 K

-- Two-letter `P_d` primitives, `pairRep`, and `pairNFA` for crisp 9-word, 10-word & Join^k C_5 proofs!

theorem validWord_pos_neg {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ValidWord [.pos a, .neg b] := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ha
  · exact hb

theorem inPd_pos_neg_of_lt {a b : Nat} (hlt : a < b) :
    inPd [.pos a, .neg b] := by
  have h1 : ¬ (b < a) := by omega
  change inPdStack (atomNeg b (atomPos a [0]))
  simp [atomPos, atomNeg, h1, hlt, inPdStack, ptLe, ptLt]

theorem not_inPd_pos_neg_of_gt {a b : Nat} (ha : 1 ≤ a) (hgt : b < a) :
    ¬ inPd [.pos a, .neg b] := by
  change ¬ inPdStack (atomNeg b (atomPos a [0]))
  simp only [atomPos, atomNeg, hgt, ite_true, inPdStack, ptLe]
  intro h
  rcases h with heq | hlt
  · cases heq
  · cases a with
    | zero => omega
    | succ a' =>
      rcases hlt with h1 | ⟨h2, _⟩
      · exact Nat.not_lt_zero _ h1
      · cases h2

def pairRep (K : Type) [FieldK K] (r : Nat) (row col : Nat → Fin r → K) : LinearRep K r where
  alpha := fun c => if c.val = 0 then FieldK.one else FieldK.zero
  omega := fun c => if c.val = 0 then FieldK.one else FieldK.zero
  mat := fun a =>
    match a with
    | .pos x => fun i j => if i.val = 0 then row x j else FieldK.zero
    | .neg y => fun i j => if j.val = 0 then col y i else FieldK.zero

theorem pairRep_eval (K : Type) [FieldK K] {r : Nat} (hr : 1 ≤ r)
    (row col : Nat → Fin r → K) (x y : Nat) :
    evalRep (pairRep K r row col) [.pos x, .neg y] = FieldK.dot (row x) (col y) := by
  let rep := pairRep K r row col
  let z0 : Fin r := ⟨0, hr⟩
  have h1 : FieldK.vecMat rep.alpha (rep.mat (.pos x)) = row x := by
    funext j
    change FieldK.sumFin r (fun i => FieldK.mul (rep.alpha i) (rep.mat (.pos x) i j)) = row x j
    rw [FieldK.sumFin_single r z0]
    · simp [rep, pairRep, z0, FieldK.one_mul]
    · intro i hi; have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [rep, pairRep, hne, FieldK.zero_mul]
  have h2 : FieldK.vecMat (row x) (rep.mat (.neg y)) =
      fun j => if j.val = 0 then FieldK.dot (row x) (col y) else FieldK.zero := by
    funext j
    change FieldK.sumFin r (fun i => FieldK.mul (row x i) (rep.mat (.neg y) i j)) = _
    by_cases hj : j.val = 0
    · simp [rep, pairRep, hj, FieldK.dot]
    · simp only [rep, pairRep, hj, ite_false, FieldK.mul_zero]
      exact FieldK.sumFin_zero r
  change FieldK.dot (FieldK.vecMat (FieldK.vecMat rep.alpha (rep.mat (.pos x))) (rep.mat (.neg y))) rep.omega = _
  rw [h1, h2]
  unfold FieldK.dot
  rw [FieldK.sumFin_single r z0]
  · simp [rep, pairRep, z0, FieldK.mul_one]
  · intro j hj; have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [rep, pairRep, hne, FieldK.mul_zero]

def pairNFA (r : Nat) (allowR allowC : Nat → Fin r → Prop) : PromiseSafeNFA r where
  init := fun _ => True
  accept := fun _ => True
  trans := fun q a q' =>
    match a with
    | .pos x => allowR x q'
    | .neg y => allowC y q

theorem pairNFA_accepts_iff {r : Nat} (hr : 1 ≤ r) (allowR allowC : Nat → Fin r → Prop) (x y : Nat) :
    nfaAccepts (pairNFA r allowR allowC) [.pos x, .neg y] ↔ ∃ q : Fin r, allowR x q ∧ allowC y q := by
  constructor
  · rintro ⟨q0, qf, _, ⟨q1, h1, ⟨q2, h2, rfl⟩⟩, _⟩
    exact ⟨q1, h1, h2⟩
  · rintro ⟨q, h1, h2⟩
    exact ⟨⟨0, hr⟩, ⟨0, hr⟩, trivial, ⟨q, h1, ⟨⟨0, hr⟩, h2, rfl⟩⟩, trivial⟩

/-- Generic length-2 involution-symmetric `C_5` survival helper: certifies ANY length-2
    involution-symmetric promise `(W_sym, B_sym)` built from `(a_i, b_i)` (`i : Fin 5`)
    and 5 cycle edges, proving:
      * 100% `P_d` soundness & 100% involution symmetry `B_sym w ↔ W_sym (invWord w)`,
      * Exact `r_K = 2` over EVERY `[FieldK K]` (hence ZERO `K_3` at ANY splits!),
      * Exact `r_+ = r_NFA = 3` over EVERY `[OrderedFieldK K]`! -/
def PairSymW (a b : Fin 5 → Nat) (E : Fin 5 → Fin 5 → Prop) (w : Word) : Prop :=
  (∃ i : Fin 5, w = [.pos (a i), .neg (b i)]) ∨
  (∃ i j : Fin 5, E i j ∧ w = [.pos (b j), .neg (a i)])

def PairSymB (a b : Fin 5 → Nat) (E : Fin 5 → Fin 5 → Prop) (w : Word) : Prop :=
  (∃ i j : Fin 5, E i j ∧ w = [.pos (a i), .neg (b j)]) ∨
  (∃ i : Fin 5, w = [.pos (b i), .neg (a i)])

theorem pairSym_inv_iff (a b : Fin 5 → Nat) (E : Fin 5 → Fin 5 → Prop) (w : Word) :
    PairSymB a b E w ↔ PairSymW a b E (invWord w) := by
  have hinv2 : ∀ x y : Nat, invWord [.pos x, .neg y] = [.pos y, .neg x] := fun _ _ => rfl
  constructor
  · rintro (⟨i, j, he, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inr ⟨i, j, he, hinv2 _ _⟩
    · exact Or.inl ⟨i, hinv2 _ _⟩
  · intro h
    have hw : w = invWord (invWord w) := (invWord_invWord w).symm
    rcases h with ⟨i, heq⟩ | ⟨i, j, he, heq⟩
    · rw [heq] at hw; exact Or.inr ⟨i, hw⟩
    · rw [heq] at hw; exact Or.inl ⟨i, j, he, hw⟩

/-- Triangle-freeness corollary: any promise certified by a 2D `LinearRep K 2` over some field `K`
    cannot contain ANY triangular `K_3` at ANY splits whatsoever! -/
theorem triangle_free_of_rank2 (K : Type) [FieldK K] (W B : Word → Prop)
    (rep : LinearRep K 2) (hcert : SignedPromiseCertifies rep W B) :
    ∀ u3 v3 : Fin 3 → Word,
      ¬ ((∀ i : Fin 3, W (u3 i ++ v3 i)) ∧ (∀ i j : Fin 3, i.val < j.val → B (u3 i ++ v3 j))) := by
  intro u3 v3 ⟨hd, hu⟩
  exact (theorem_triangular_Km_rank_ge_m K 3 W B u3 v3 hd hu).1 2 (by decide) rep hcert

-- Now construct ALL FOUR minimal surviving involution-symmetric `P_d` witnesses:
-- (1) 9-word Type-IIA (`u 3 = u 1, v 4 ≠ v 1`),
-- (2) 9-word Type-IIB (`u 3 ≠ u 1, v 4 = v 1`),
-- (3) 10-word Type-II (`u 3 ≠ u 1, v 4 ≠ v 1`),
-- (4) 10-word Type-I  (`0->1->2->3->4, 0->4`, all 10 distinct)!

def E_TypeII (i j : Fin 5) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 2) ∨ (i = 4 ∧ j = 3) ∨ (i = 0 ∧ j = 4)

def E_TypeI (i j : Fin 5) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 0 ∧ j = 4)

-- (1) 9-word Type-IIA: a=[8,3,1,3,5], b=[9,7,2,4,6] (u3=u1=[+3], v4=[-6] ≠ [-7]=v1)
def a9A : Fin 5 → Nat | ⟨0,_⟩ => 8 | ⟨1,_⟩ => 3 | ⟨2,_⟩ => 1 | ⟨3,_⟩ => 3 | ⟨4,_⟩ => 5
def b9A : Fin 5 → Nat | ⟨0,_⟩ => 9 | ⟨1,_⟩ => 7 | ⟨2,_⟩ => 2 | ⟨3,_⟩ => 4 | ⟨4,_⟩ => 6
def r9A (K : Type) [FieldK K] : Nat → Fin 2 → K
  | 8 => vec2 FieldK.one FieldK.zero | 3 => vec2 FieldK.zero FieldK.one | 1 => vec2 FieldK.one FieldK.zero
  | 5 => vec2 FieldK.one FieldK.one  | 7 => vec2 FieldK.one FieldK.zero | 2 => vec2 FieldK.zero FieldK.one
  | 4 => vec2 FieldK.one FieldK.zero | 6 => vec2 FieldK.zero FieldK.one | _ => vec2 FieldK.zero FieldK.zero
def c9A (K : Type) [FieldK K] : Nat → Fin 2 → K
  | 9 => vec2 FieldK.one FieldK.zero | 7 => vec2 FieldK.zero FieldK.one | 2 => vec2 FieldK.one FieldK.zero
  | 4 => vec2 FieldK.one (FieldK.neg FieldK.one) | 6 => vec2 FieldK.zero FieldK.one
  | 8 => vec2 FieldK.one FieldK.one  | 3 => vec2 FieldK.zero FieldK.one | 5 => vec2 FieldK.one FieldK.zero
  | _ => vec2 FieldK.zero FieldK.zero
def ar9A (x : Nat) (q : Fin 3) : Prop :=
  match x with
  | 8 => q = 0 | 3 => q = 1 ∨ q = 2 | 1 => q = 0 | 5 => q = 1
  | 7 => q = 0 | 2 => q = 1 | 4 => q = 0 | 6 => q = 1 | _ => False
def ac9A (y : Nat) (q : Fin 3) : Prop :=
  match y with
  | 9 => q = 0 | 7 => q = 1 | 2 => q = 0 | 4 => q = 2 | 6 => q = 1
  | 8 => q = 0 ∨ q = 1 | 3 => q = 1 | 5 => q = 0 | _ => False

-- (2) 9-word Type-IIB: a=[9,4,1,3,6], b=[10,8,2,5,8] (u3=[+3] ≠ [+4]=u1, v4=v1=[-8])
def a9B : Fin 5 → Nat | ⟨0,_⟩ => 9 | ⟨1,_⟩ => 4 | ⟨2,_⟩ => 1 | ⟨3,_⟩ => 3 | ⟨4,_⟩ => 6
def b9B : Fin 5 → Nat | ⟨0,_⟩ => 10 | ⟨1,_⟩ => 8 | ⟨2,_⟩ => 2 | ⟨3,_⟩ => 5 | ⟨4,_⟩ => 8
def r9B (K : Type) [FieldK K] : Nat → Fin 2 → K
  | 9 => vec2 FieldK.one FieldK.zero | 4 => vec2 FieldK.zero FieldK.one | 1 => vec2 FieldK.one FieldK.zero
  | 3 => vec2 FieldK.zero FieldK.one | 6 => vec2 FieldK.one FieldK.one  | 8 => vec2 FieldK.one FieldK.zero
  | 2 => vec2 FieldK.one FieldK.one  | 5 => vec2 FieldK.zero FieldK.one | _ => vec2 FieldK.zero FieldK.zero
def c9B (K : Type) [FieldK K] : Nat → Fin 2 → K
  | 10 => vec2 FieldK.one FieldK.zero | 8 => vec2 FieldK.zero FieldK.one | 2 => vec2 FieldK.one FieldK.zero
  | 5 => vec2 FieldK.one (FieldK.neg FieldK.one) | 9 => vec2 FieldK.one FieldK.zero
  | 4 => vec2 FieldK.zero FieldK.one | 3 => vec2 FieldK.one FieldK.zero | 6 => vec2 FieldK.zero FieldK.one
  | _ => vec2 FieldK.zero FieldK.zero
def ar9B (x : Nat) (q : Fin 3) : Prop :=
  match x with
  | 9 => q = 0 | 4 => q = 1 | 1 => q = 0 | 3 => q = 2 | 6 => q = 1
  | 8 => q = 0 | 2 => q = 0 ∨ q = 1 | 5 => q = 1 | _ => False
def ac9B (y : Nat) (q : Fin 3) : Prop :=
  match y with
  | 10 => q = 0 | 8 => q = 1 | 2 => q = 0 | 5 => q = 2
  | 9 => q = 0 | 4 => q = 1 | 3 => q = 0 | 6 => q = 1 | _ => False

-- (3) 10-word Type-II: a=[9,4,1,3,6], b=[10,7,2,5,8] (ALL 10 timestamps distinct!)
def a10T2 : Fin 5 → Nat | ⟨0,_⟩ => 9 | ⟨1,_⟩ => 4 | ⟨2,_⟩ => 1 | ⟨3,_⟩ => 3 | ⟨4,_⟩ => 6
def b10T2 : Fin 5 → Nat | ⟨0,_⟩ => 10 | ⟨1,_⟩ => 7 | ⟨2,_⟩ => 2 | ⟨3,_⟩ => 5 | ⟨4,_⟩ => 8
def r10T2 (K : Type) [FieldK K] : Nat → Fin 2 → K
  | 9 => vec2 FieldK.one FieldK.zero | 4 => vec2 FieldK.zero FieldK.one | 1 => vec2 FieldK.one FieldK.zero
  | 3 => vec2 FieldK.zero FieldK.one | 6 => vec2 FieldK.one FieldK.one  | 7 => vec2 FieldK.one FieldK.zero
  | 2 => vec2 FieldK.one FieldK.one  | 5 => vec2 FieldK.zero FieldK.one | 8 => vec2 FieldK.one FieldK.zero
  | _ => vec2 FieldK.zero FieldK.zero
def c10T2 (K : Type) [FieldK K] : Nat → Fin 2 → K
  | 10 => vec2 FieldK.one FieldK.zero | 7 => vec2 FieldK.zero FieldK.one | 2 => vec2 FieldK.one FieldK.zero
  | 5 => vec2 FieldK.one (FieldK.neg FieldK.one) | 8 => vec2 FieldK.zero FieldK.one
  | 9 => vec2 FieldK.one FieldK.one  | 4 => vec2 FieldK.zero FieldK.one | 3 => vec2 FieldK.one FieldK.zero
  | 6 => vec2 FieldK.zero FieldK.one | _ => vec2 FieldK.zero FieldK.zero
def ar10T2 (x : Nat) (q : Fin 3) : Prop :=
  match x with
  | 9 => q = 0 | 4 => q = 1 | 1 => q = 0 | 3 => q = 2 | 6 => q = 1
  | 7 => q = 0 | 2 => q = 0 ∨ q = 1 | 5 => q = 1 | 8 => q = 0 | _ => False
def ac10T2 (y : Nat) (q : Fin 3) : Prop :=
  match y with
  | 10 => q = 0 | 7 => q = 1 | 2 => q = 0 | 5 => q = 2 | 8 => q = 1
  | 9 => q = 0 ∨ q = 1 | 4 => q = 1 | 3 => q = 0 | 6 => q = 1 | _ => False

-- (4) 10-word Type-I: a=[9,7,5,3,1], b=[10,8,6,4,2] (ALL 10 timestamps distinct!)
def a10T1 : Fin 5 → Nat | ⟨0,_⟩ => 9 | ⟨1,_⟩ => 7 | ⟨2,_⟩ => 5 | ⟨3,_⟩ => 3 | ⟨4,_⟩ => 1
def b10T1 : Fin 5 → Nat | ⟨0,_⟩ => 10 | ⟨1,_⟩ => 8 | ⟨2,_⟩ => 6 | ⟨3,_⟩ => 4 | ⟨4,_⟩ => 2
def r10T1 (K : Type) [FieldK K] : Nat → Fin 2 → K
  | 9 => vec2 FieldK.one FieldK.zero | 7 => vec2 FieldK.one FieldK.one  | 5 => vec2 FieldK.zero FieldK.one
  | 3 => vec2 FieldK.one FieldK.zero | 1 => vec2 FieldK.zero FieldK.one | 8 => vec2 FieldK.one FieldK.zero
  | 6 => vec2 FieldK.zero FieldK.one | 4 => vec2 FieldK.one FieldK.zero | 2 => vec2 FieldK.zero FieldK.one
  | _ => vec2 FieldK.zero FieldK.zero
def c10T1 (K : Type) [FieldK K] : Nat → Fin 2 → K
  | 10 => vec2 FieldK.one FieldK.zero | 8 => vec2 FieldK.zero FieldK.one
  | 6 => vec2 FieldK.one (FieldK.neg FieldK.one) | 4 => vec2 FieldK.one FieldK.zero | 2 => vec2 FieldK.zero FieldK.one
  | 9 => vec2 FieldK.one FieldK.one  | 7 => vec2 FieldK.zero FieldK.one | 5 => vec2 FieldK.one FieldK.zero
  | 3 => vec2 FieldK.zero FieldK.one | _ => vec2 FieldK.zero FieldK.zero
def ar10T1 (x : Nat) (q : Fin 3) : Prop :=
  match x with
  | 9 => q = 0 | 7 => q = 1 | 5 => q = 0 | 3 => q = 1 | 1 => q = 2
  | 8 => q = 0 | 6 => q = 1 | 4 => q = 0 | 2 => q = 1 | _ => False
def ac10T1 (y : Nat) (q : Fin 3) : Prop :=
  match y with
  | 10 => q = 0 | 8 => q = 1 | 6 => q = 0 | 4 => q = 1 | 2 => q = 2
  | 9 => q = 0 ∨ q = 1 | 7 => q = 1 | 5 => q = 0 | 3 => q = 1 | _ => False

theorem FieldK.neg_one_ne_zero {K : Type} [FieldK K] : FieldK.neg (FieldK.one : K) ≠ FieldK.zero := by
  intro h
  have h1 := congrArg FieldK.neg h
  rw [FieldK.neg_neg] at h1
  have h0 : FieldK.neg (FieldK.zero : K) = FieldK.zero :=
    (FieldK.eq_neg_of_add_eq_zero (FieldK.zero_add FieldK.zero)).symm
  rw [h0] at h1
  exact FieldK.zero_ne_one h1.symm

/-- Unified certification engine for a 2-letter involution-symmetric `C_5` survival witness. -/
theorem certify_pairSym_C5
    (a b : Fin 5 → Nat) (E : Fin 5 → Fin 5 → Prop)
    (hPdDiag : ∀ i : Fin 5, 1 ≤ a i ∧ a i < b i)
    (hPdEdge : ∀ i j : Fin 5, E i j → 1 ≤ b j ∧ b j < a i)
    (hC5_01 : E 0 1 ∨ E 1 0) (hC5_12 : E 1 2 ∨ E 2 1) (hC5_23 : E 2 3 ∨ E 3 2)
    (hC5_34 : E 3 4 ∨ E 4 3) (hC5_40 : E 4 0 ∨ E 0 4)
    (hEdge01 : E 0 1)
    (row col : ∀ (K : Type) [FieldK K], Nat → Fin 2 → K)
    (hWFA_diag : ∀ (K : Type) [FieldK K] (i : Fin 5), FieldK.dot (row K (a i)) (col K (b i)) ≠ FieldK.zero)
    (hWFA_dual_pos : ∀ (K : Type) [FieldK K] (i j : Fin 5), E i j → FieldK.dot (row K (b j)) (col K (a i)) ≠ FieldK.zero)
    (hWFA_edge : ∀ (K : Type) [FieldK K] (i j : Fin 5), E i j → FieldK.dot (row K (a i)) (col K (b j)) = FieldK.zero)
    (hWFA_dual_neg : ∀ (K : Type) [FieldK K] (i : Fin 5), FieldK.dot (row K (b i)) (col K (a i)) = FieldK.zero)
    (ar ac : Nat → Fin 3 → Prop)
    (hNFA_diag : ∀ i : Fin 5, ∃ q : Fin 3, ar (a i) q ∧ ac (b i) q)
    (hNFA_dual_pos : ∀ i j : Fin 5, E i j → ∃ q : Fin 3, ar (b j) q ∧ ac (a i) q)
    (hNFA_edge : ∀ i j : Fin 5, E i j → ∀ q : Fin 3, ar (a i) q → ¬ ac (b j) q)
    (hNFA_dual_neg : ∀ i : Fin 5, ∀ q : Fin 3, ar (b i) q → ¬ ac (a i) q) :
    let W := PairSymW a b E
    let B := PairSymB a b E
    (∀ w, B w ↔ W (invWord w)) ∧
    (∀ w, W w → ValidWord w ∧ inPd w) ∧
    (∀ w, B w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ (K : Type) [FieldK K], ∀ rep : LinearRep K 1, ¬ SignedPromiseCertifies rep W B) ∧
    (∀ (K : Type) [FieldK K], SignedPromiseCertifies (pairRep K 2 (row K) (col K)) W B) ∧
    (∀ u3 v3 : Fin 3 → Word, ¬ ((∀ i : Fin 3, W (u3 i ++ v3 i)) ∧ (∀ i j : Fin 3, i.val < j.val → B (u3 i ++ v3 j)))) ∧
    (∀ (K : Type) [OrderedFieldK K], ∀ nn : NonNegLinearRep K 2, ¬ NonNegPromiseCertifies nn W B) ∧
    (∀ A : PromiseSafeNFA 2, ¬ NFAPromiseCertifies A W B) ∧
    NFAPromiseCertifies (pairNFA 3 ar ac) W B ∧
    (∀ (K : Type) [OrderedFieldK K], NonNegPromiseCertifies (nfaToNonNeg K (pairNFA 3 ar ac)) W B) := by
  let W := PairSymW a b E
  let B := PairSymB a b E
  have hWFA : ∀ (K : Type) [FieldK K], SignedPromiseCertifies (pairRep K 2 (row K) (col K)) W B := by
    intro K _
    constructor
    · rintro w (⟨i, rfl⟩ | ⟨i, j, he, rfl⟩)
      · rw [pairRep_eval K (by decide)]; exact hWFA_diag K i
      · rw [pairRep_eval K (by decide)]; exact hWFA_dual_pos K i j he
    · rintro w (⟨i, j, he, rfl⟩ | ⟨i, rfl⟩)
      · rw [pairRep_eval K (by decide)]; exact hWFA_edge K i j he
      · rw [pairRep_eval K (by decide)]; exact hWFA_dual_neg K i
  have hNFA : NFAPromiseCertifies (pairNFA 3 ar ac) W B := by
    constructor
    · rintro w (⟨i, rfl⟩ | ⟨i, j, he, rfl⟩)
      · exact (pairNFA_accepts_iff (by decide) ar ac _ _).mpr (hNFA_diag i)
      · exact (pairNFA_accepts_iff (by decide) ar ac _ _).mpr (hNFA_dual_pos i j he)
    · rintro w (⟨i, j, he, rfl⟩ | ⟨i, rfl⟩) hacc
      · rcases (pairNFA_accepts_iff (by decide) ar ac _ _).mp hacc with ⟨q, hr, hc⟩
        exact hNFA_edge i j he q hr hc
      · rcases (pairNFA_accepts_iff (by decide) ar ac _ _).mp hacc with ⟨q, hr, hc⟩
        exact hNFA_dual_neg i q hr hc
  have hNFA2_no : ∀ A : PromiseSafeNFA 2, ¬ NFAPromiseCertifies A W B := by
    intro A ⟨hpos, hneg⟩
    let u5 : Fin 5 → Word := fun i => [.pos (a i)]
    let v5 : Fin 5 → Word := fun i => [.neg (b i)]
    have hex : ∀ i : Fin 5, ∃ q : Fin 2,
        (∃ q0, A.init q0 ∧ nfaRun A q0 (u5 i) q) ∧ (∃ qf, nfaRun A q (v5 i) qf ∧ A.accept qf) := by
      intro i
      rcases hpos _ (Or.inl ⟨i, rfl⟩) with ⟨q0, qf, hi, hr, ha⟩
      rcases (nfaRun_append A q0 qf (u5 i) (v5 i)).mp hr with ⟨qm, hru, hrv⟩
      exact ⟨qm, ⟨q0, hi, hru⟩, ⟨qf, hrv, ha⟩⟩
    let c : Fin 5 → Fin 2 := fun i => Classical.choose (hex i)
    have hc : ∀ i, (∃ q0, A.init q0 ∧ nfaRun A q0 (u5 i) (c i)) ∧ (∃ qf, nfaRun A (c i) (v5 i) qf ∧ A.accept qf) :=
      fun i => Classical.choose_spec (hex i)
    have hne : ∀ {i j : Fin 5}, (E i j ∨ E j i) → (c i).val ≠ (c j).val := by
      intro i j he heq
      rcases he with h1 | h2
      · rcases (hc i).1 with ⟨s0, hs0, hru⟩; rcases (hc j).2 with ⟨sf, hrv, hsf⟩
        rw [← Fin.ext heq] at hrv
        exact hneg _ (Or.inl ⟨i, j, h1, rfl⟩) ⟨s0, sf, hs0, (nfaRun_append A s0 sf (u5 i) (v5 j)).mpr ⟨c i, hru, hrv⟩, hsf⟩
      · rcases (hc j).1 with ⟨s0, hs0, hru⟩; rcases (hc i).2 with ⟨sf, hrv, hsf⟩
        rw [Fin.ext heq] at hrv
        exact hneg _ (Or.inl ⟨j, i, h2, rfl⟩) ⟨s0, sf, hs0, (nfaRun_append A s0 sf (u5 j) (v5 i)).mpr ⟨c j, hru, hrv⟩, hsf⟩
    have n01 := hne hC5_01; have n12 := hne hC5_12; have n23 := hne hC5_23
    have n34 := hne hC5_34; have n40 := hne hC5_40
    have b0 := (c 0).isLt; have b1 := (c 1).isLt; have b2 := (c 2).isLt
    have b3 := (c 3).isLt; have b4 := (c 4).isLt
    omega
  -- Also prove triangle-freeness directly using Bool as a 2-element field F_2 (no extra field hypothesis needed)!
  let instF2 : FieldK Bool := {
    zero := false, one := true, add := xor, neg := id, mul := and, inv := id,
    add_assoc := by decide, add_comm := by decide, zero_add := by decide, add_neg := by decide,
    mul_assoc := by decide, mul_comm := by decide, one_mul := by decide, left_distrib := by decide,
    zero_ne_one := by decide, mul_inv_cancel := by decide
  }
  refine ⟨pairSym_inv_iff a b E, ?_, ?_, ?_, hWFA,
    @triangle_free_of_rank2 Bool instF2 W B (@pairRep Bool instF2 2 (@row Bool instF2) (@col Bool instF2))
      (@hWFA Bool instF2),
    ?_, hNFA2_no, hNFA, fun K _ => theorem_nfa_compiles_to_nonneg K _ W B hNFA⟩
  · rintro w (⟨i, rfl⟩ | ⟨i, j, he, rfl⟩)
    · have hi := hPdDiag i
      exact ⟨validWord_pos_neg hi.1 (by omega), inPd_pos_neg_of_lt hi.2⟩
    · have he' := hPdEdge i j he
      exact ⟨validWord_pos_neg he'.1 (by omega), inPd_pos_neg_of_lt he'.2⟩
  · rintro w (⟨i, j, he, rfl⟩ | ⟨i, rfl⟩)
    · have he' := hPdEdge i j he
      exact ⟨validWord_pos_neg (by omega) he'.1, not_inPd_pos_neg_of_gt (by omega) he'.2⟩
    · have hi := hPdDiag i
      exact ⟨validWord_pos_neg (by omega) hi.1, not_inPd_pos_neg_of_gt (by omega) hi.2⟩
  · intro K _ rep
    let u2 : Fin 2 → Word | ⟨0, _⟩ => [.pos (a 0)] | ⟨1, _⟩ => [.pos (a 1)]
    let v2 : Fin 2 → Word | ⟨0, _⟩ => [.neg (b 0)] | ⟨1, _⟩ => [.neg (b 1)]
    exact (theorem_triangular_Km_rank_ge_m K 2 W B u2 v2
      (fun ⟨i, hi⟩ => by
        have h2 : i = 0 ∨ i = 1 := by omega
        rcases h2 with rfl | rfl
        · exact Or.inl ⟨0, rfl⟩
        · exact Or.inl ⟨1, rfl⟩)
      (fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
        dsimp only at hij
        have hi0 : i = 0 := by omega
        have hj1 : j = 1 := by omega
        subst hi0; subst hj1; exact Or.inl ⟨0, 1, hEdge01, rfl⟩)).1 1 (by decide) rep
  · intro K _
    exact (theorem_c5_nonneg_and_nfa_ge_3 K W B (fun i => [.pos (a i)]) (fun i => [.neg (b i)])
      (fun i => Or.inl ⟨i, rfl⟩)
      (hC5_01.elim (fun h => Or.inl (Or.inl ⟨0, 1, h, rfl⟩)) (fun h => Or.inr (Or.inl ⟨1, 0, h, rfl⟩)))
      (hC5_12.elim (fun h => Or.inl (Or.inl ⟨1, 2, h, rfl⟩)) (fun h => Or.inr (Or.inl ⟨2, 1, h, rfl⟩)))
      (hC5_23.elim (fun h => Or.inl (Or.inl ⟨2, 3, h, rfl⟩)) (fun h => Or.inr (Or.inl ⟨3, 2, h, rfl⟩)))
      (hC5_34.elim (fun h => Or.inl (Or.inl ⟨3, 4, h, rfl⟩)) (fun h => Or.inr (Or.inl ⟨4, 3, h, rfl⟩)))
      (hC5_40.elim (fun h => Or.inl (Or.inl ⟨4, 0, h, rfl⟩)) (fun h => Or.inr (Or.inl ⟨0, 4, h, rfl⟩)))).1

/-- `[机证]` SHARP 9-WORD & 10-WORD INVOLUTION-SYMMETRIC SURVIVAL THEOREM:
    ALL FOUR non-8-word `C_5` classes — 9-word Type-IIA (`u 3 = u 1`), 9-word Type-IIB (`v 4 = v 1`),
    10-word Type-II (all distinct), and 10-word Type-I (all distinct) — SURVIVE FULL INVOLUTION CLOSURE
    over `P_d`, staying 100% TRIANGLE-FREE at all splits with EXACT `r_K = 2 < 3 = r_+ = r_NFA`!
    Together with `theorem_typeII_c5_endpoint_dichotomy`, this settles the exact threshold at 8 vs 9 words! -/
theorem theorem_involution_symmetric_9_and_10_word_survival :
    -- (1) 9-word Type-IIA (`u 3 = u 1, v 4 ≠ v 1`) survives:
    ((a9A 3 = a9A 1 ∧ b9A 4 ≠ b9A 1) ∧
     (∀ w, PairSymB a9A b9A E_TypeII w ↔ PairSymW a9A b9A E_TypeII (invWord w)) ∧
     (∀ w, PairSymW a9A b9A E_TypeII w → ValidWord w ∧ inPd w) ∧
     (∀ w, PairSymB a9A b9A E_TypeII w → ValidWord w ∧ ¬ inPd w) ∧
     (∀ (K : Type) [FieldK K], SignedPromiseCertifies (pairRep K 2 (r9A K) (c9A K)) (PairSymW a9A b9A E_TypeII) (PairSymB a9A b9A E_TypeII)) ∧
     (∀ u3 v3 : Fin 3 → Word, ¬ ((∀ i, PairSymW a9A b9A E_TypeII (u3 i ++ v3 i)) ∧ (∀ i j, i.val < j.val → PairSymB a9A b9A E_TypeII (u3 i ++ v3 j)))) ∧
     (∀ (K : Type) [OrderedFieldK K], ∀ nn : NonNegLinearRep K 2, ¬ NonNegPromiseCertifies nn (PairSymW a9A b9A E_TypeII) (PairSymB a9A b9A E_TypeII)) ∧
     NFAPromiseCertifies (pairNFA 3 ar9A ac9A) (PairSymW a9A b9A E_TypeII) (PairSymB a9A b9A E_TypeII)) ∧
    -- (2) 9-word Type-IIB (`u 3 ≠ u 1, v 4 = v 1`) survives:
    ((a9B 3 ≠ a9B 1 ∧ b9B 4 = b9B 1) ∧
     (∀ w, PairSymB a9B b9B E_TypeII w ↔ PairSymW a9B b9B E_TypeII (invWord w)) ∧
     (∀ w, PairSymW a9B b9B E_TypeII w → ValidWord w ∧ inPd w) ∧
     (∀ w, PairSymB a9B b9B E_TypeII w → ValidWord w ∧ ¬ inPd w) ∧
     (∀ (K : Type) [FieldK K], SignedPromiseCertifies (pairRep K 2 (r9B K) (c9B K)) (PairSymW a9B b9B E_TypeII) (PairSymB a9B b9B E_TypeII)) ∧
     (∀ u3 v3 : Fin 3 → Word, ¬ ((∀ i, PairSymW a9B b9B E_TypeII (u3 i ++ v3 i)) ∧ (∀ i j, i.val < j.val → PairSymB a9B b9B E_TypeII (u3 i ++ v3 j)))) ∧
     (∀ (K : Type) [OrderedFieldK K], ∀ nn : NonNegLinearRep K 2, ¬ NonNegPromiseCertifies nn (PairSymW a9B b9B E_TypeII) (PairSymB a9B b9B E_TypeII)) ∧
     NFAPromiseCertifies (pairNFA 3 ar9B ac9B) (PairSymW a9B b9B E_TypeII) (PairSymB a9B b9B E_TypeII)) ∧
    -- (3) 10-word Type-II (all distinct) survives:
    ((a10T2 3 ≠ a10T2 1 ∧ b10T2 4 ≠ b10T2 1) ∧
     (∀ w, PairSymB a10T2 b10T2 E_TypeII w ↔ PairSymW a10T2 b10T2 E_TypeII (invWord w)) ∧
     (∀ w, PairSymW a10T2 b10T2 E_TypeII w → ValidWord w ∧ inPd w) ∧
     (∀ w, PairSymB a10T2 b10T2 E_TypeII w → ValidWord w ∧ ¬ inPd w) ∧
     (∀ (K : Type) [FieldK K], SignedPromiseCertifies (pairRep K 2 (r10T2 K) (c10T2 K)) (PairSymW a10T2 b10T2 E_TypeII) (PairSymB a10T2 b10T2 E_TypeII)) ∧
     (∀ u3 v3 : Fin 3 → Word, ¬ ((∀ i, PairSymW a10T2 b10T2 E_TypeII (u3 i ++ v3 i)) ∧ (∀ i j, i.val < j.val → PairSymB a10T2 b10T2 E_TypeII (u3 i ++ v3 j)))) ∧
     (∀ (K : Type) [OrderedFieldK K], ∀ nn : NonNegLinearRep K 2, ¬ NonNegPromiseCertifies nn (PairSymW a10T2 b10T2 E_TypeII) (PairSymB a10T2 b10T2 E_TypeII)) ∧
     NFAPromiseCertifies (pairNFA 3 ar10T2 ac10T2) (PairSymW a10T2 b10T2 E_TypeII) (PairSymB a10T2 b10T2 E_TypeII)) ∧
    -- (4) 10-word Type-I (`0->1->2->3->4, 0->4`, all distinct) survives:
    ((∀ i j : Fin 5, i ≠ j → a10T1 i ≠ a10T1 j ∧ b10T1 i ≠ b10T1 j) ∧
     (∀ w, PairSymB a10T1 b10T1 E_TypeI w ↔ PairSymW a10T1 b10T1 E_TypeI (invWord w)) ∧
     (∀ w, PairSymW a10T1 b10T1 E_TypeI w → ValidWord w ∧ inPd w) ∧
     (∀ w, PairSymB a10T1 b10T1 E_TypeI w → ValidWord w ∧ ¬ inPd w) ∧
     (∀ (K : Type) [FieldK K], SignedPromiseCertifies (pairRep K 2 (r10T1 K) (c10T1 K)) (PairSymW a10T1 b10T1 E_TypeI) (PairSymB a10T1 b10T1 E_TypeI)) ∧
     (∀ u3 v3 : Fin 3 → Word, ¬ ((∀ i, PairSymW a10T1 b10T1 E_TypeI (u3 i ++ v3 i)) ∧ (∀ i j, i.val < j.val → PairSymB a10T1 b10T1 E_TypeI (u3 i ++ v3 j)))) ∧
     (∀ (K : Type) [OrderedFieldK K], ∀ nn : NonNegLinearRep K 2, ¬ NonNegPromiseCertifies nn (PairSymW a10T1 b10T1 E_TypeI) (PairSymB a10T1 b10T1 E_TypeI)) ∧
     NFAPromiseCertifies (pairNFA 3 ar10T1 ac10T1) (PairSymW a10T1 b10T1 E_TypeI) (PairSymB a10T1 b10T1 E_TypeI)) := by
  have h9A := certify_pairSym_C5 a9A b9A E_TypeII
    (fun ⟨i, hi⟩ => by have h5 : i=0∨i=1∨i=2∨i=3∨i=4 := (by omega); rcases h5 with rfl|rfl|rfl|rfl|rfl <;> simp [a9A, b9A])
    (fun i j he => by rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)
    (Or.inl (Or.inl ⟨rfl,rfl⟩)) (Or.inl (Or.inr (Or.inl ⟨rfl,rfl⟩)))
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))) (Or.inl ⟨rfl,rfl⟩)
    r9A c9A
    (fun K _ ⟨i, hi⟩ => by
      have h5 : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
      rcases h5 with rfl|rfl|rfl|rfl|rfl <;>
      simp [a9A, b9A, r9A, c9A, FieldK.dot2_eq, vec2, FieldK.mul_zero, FieldK.mul_one,
            FieldK.one_mul, FieldK.zero_add, FieldK.add_zero, FieldK.zero_ne_one.symm, FieldK.neg_one_ne_zero])
    (fun K _ i j he => by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [a9A, b9A, r9A, c9A, FieldK.dot2_eq, vec2, FieldK.mul_zero, FieldK.mul_one,
            FieldK.zero_add, FieldK.add_zero, FieldK.zero_ne_one.symm])
    (fun K _ i j he => by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [a9A, b9A, r9A, c9A, FieldK.dot2_eq, vec2, FieldK.mul_zero, FieldK.mul_one,
            FieldK.one_mul, FieldK.zero_add, FieldK.add_neg])
    (fun K _ ⟨i, hi⟩ => by
      have h5 : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
      rcases h5 with rfl|rfl|rfl|rfl|rfl <;>
      simp [a9A, b9A, r9A, c9A, FieldK.dot2_eq, vec2, FieldK.mul_zero, FieldK.zero_mul,
            FieldK.zero_add])
    ar9A ac9A
    (fun ⟨i, hi⟩ => by
      have h5 : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
      rcases h5 with rfl|rfl|rfl|rfl|rfl
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨1, Or.inl rfl, rfl⟩
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨2, Or.inr rfl, rfl⟩
      · exact ⟨1, rfl, rfl⟩)
    (fun i j he => by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨0, rfl, Or.inl rfl⟩
      · exact ⟨1, rfl, rfl⟩
      · exact ⟨1, rfl, rfl⟩
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨1, rfl, Or.inr rfl⟩)
    (fun i j he q hr hc => by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [a9A, b9A, ar9A, ac9A] at hr hc <;> omega)
    (fun ⟨i, hi⟩ q hr hc => by
      have h5 : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
      rcases h5 with rfl|rfl|rfl|rfl|rfl <;>
      simp [a9A, b9A, ar9A, ac9A] at hr hc <;> omega)
  have h9B := certify_pairSym_C5 a9B b9B E_TypeII
    (fun ⟨i, hi⟩ => by have h5 : i=0∨i=1∨i=2∨i=3∨i=4 := (by omega); rcases h5 with rfl|rfl|rfl|rfl|rfl <;> simp [a9B, b9B])
    (fun i j he => by rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)
    (Or.inl (Or.inl ⟨rfl,rfl⟩)) (Or.inl (Or.inr (Or.inl ⟨rfl,rfl⟩)))
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))) (Or.inl ⟨rfl,rfl⟩)
    r9B c9B
    (fun K _ ⟨i, hi⟩ => by
      have h5 : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
      rcases h5 with rfl|rfl|rfl|rfl|rfl <;>
      simp [a9B, b9B, r9B, c9B, FieldK.dot2_eq, vec2, FieldK.mul_zero, FieldK.mul_one,
            FieldK.one_mul, FieldK.zero_add, FieldK.add_zero, FieldK.zero_ne_one.symm, FieldK.neg_one_ne_zero])
    (fun K _ i j he => by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [a9B, b9B, r9B, c9B, FieldK.dot2_eq, vec2, FieldK.mul_zero, FieldK.mul_one,
            FieldK.zero_add, FieldK.add_zero, FieldK.zero_ne_one.symm])
    (fun K _ i j he => by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [a9B, b9B, r9B, c9B, FieldK.dot2_eq, vec2, FieldK.mul_zero, FieldK.mul_one,
            FieldK.one_mul, FieldK.zero_add, FieldK.add_neg])
    (fun K _ ⟨i, hi⟩ => by
      have h5 : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
      rcases h5 with rfl|rfl|rfl|rfl|rfl <;>
      simp [a9B, b9B, r9B, c9B, FieldK.dot2_eq, vec2, FieldK.mul_zero, FieldK.zero_mul,
            FieldK.zero_add])
    ar9B ac9B
    (fun ⟨i, hi⟩ => by
      have h5 : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
      rcases h5 with rfl|rfl|rfl|rfl|rfl
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨1, rfl, rfl⟩
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨2, rfl, rfl⟩
      · exact ⟨1, rfl, rfl⟩)
    (fun i j he => by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨1, Or.inr rfl, rfl⟩
      · exact ⟨0, Or.inl rfl, rfl⟩
      · exact ⟨1, rfl, rfl⟩
      · exact ⟨0, rfl, rfl⟩)
    (fun i j he q hr hc => by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [a9B, b9B, ar9B, ac9B] at hr hc <;> omega)
    (fun ⟨i, hi⟩ q hr hc => by
      have h5 : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
      rcases h5 with rfl|rfl|rfl|rfl|rfl <;>
      simp [a9B, b9B, ar9B, ac9B] at hr hc <;> omega)
  have h10T2 := certify_pairSym_C5 a10T2 b10T2 E_TypeII
    (fun ⟨i, hi⟩ => by have h5 : i=0∨i=1∨i=2∨i=3∨i=4 := (by omega); rcases h5 with rfl|rfl|rfl|rfl|rfl <;> simp [a10T2, b10T2])
    (fun i j he => by rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)
    (Or.inl (Or.inl ⟨rfl,rfl⟩)) (Or.inl (Or.inr (Or.inl ⟨rfl,rfl⟩)))
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))) (Or.inl ⟨rfl,rfl⟩)
    r10T2 c10T2
    (fun K _ ⟨i, hi⟩ => by
      have h5 : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
      rcases h5 with rfl|rfl|rfl|rfl|rfl <;>
      simp [a10T2, b10T2, r10T2, c10T2, FieldK.dot2_eq, vec2, FieldK.mul_zero, FieldK.mul_one,
            FieldK.one_mul, FieldK.zero_add, FieldK.add_zero, FieldK.zero_ne_one.symm, FieldK.neg_one_ne_zero])
    (fun K _ i j he => by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [a10T2, b10T2, r10T2, c10T2, FieldK.dot2_eq, vec2, FieldK.mul_zero, FieldK.mul_one,
            FieldK.zero_add, FieldK.add_zero, FieldK.zero_ne_one.symm])
    (fun K _ i j he => by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [a10T2, b10T2, r10T2, c10T2, FieldK.dot2_eq, vec2, FieldK.mul_zero, FieldK.mul_one,
            FieldK.one_mul, FieldK.zero_add, FieldK.add_neg])
    (fun K _ ⟨i, hi⟩ => by
      have h5 : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
      rcases h5 with rfl|rfl|rfl|rfl|rfl <;>
      simp [a10T2, b10T2, r10T2, c10T2, FieldK.dot2_eq, vec2, FieldK.mul_zero, FieldK.zero_mul,
            FieldK.zero_add])
    ar10T2 ac10T2
    (fun ⟨i, hi⟩ => by
      have h5 : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
      rcases h5 with rfl|rfl|rfl|rfl|rfl
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨1, rfl, rfl⟩
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨2, rfl, rfl⟩
      · exact ⟨1, rfl, rfl⟩)
    (fun i j he => by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨0, rfl, Or.inl rfl⟩
      · exact ⟨1, Or.inr rfl, rfl⟩
      · exact ⟨0, Or.inl rfl, rfl⟩
      · exact ⟨1, rfl, rfl⟩
      · exact ⟨0, rfl, Or.inl rfl⟩)
    (fun i j he q hr hc => by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [a10T2, b10T2, ar10T2, ac10T2] at hr hc <;> omega)
    (fun ⟨i, hi⟩ q hr hc => by
      have h5 : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
      rcases h5 with rfl|rfl|rfl|rfl|rfl <;>
      simp [a10T2, b10T2, ar10T2, ac10T2] at hr hc <;> omega)
  have h10T1 := certify_pairSym_C5 a10T1 b10T1 E_TypeI
    (fun ⟨i, hi⟩ => by have h5 : i=0∨i=1∨i=2∨i=3∨i=4 := (by omega); rcases h5 with rfl|rfl|rfl|rfl|rfl <;> simp [a10T1, b10T1])
    (fun i j he => by rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)
    (Or.inl (Or.inl ⟨rfl,rfl⟩)) (Or.inl (Or.inr (Or.inl ⟨rfl,rfl⟩)))
    (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))) (Or.inl ⟨rfl,rfl⟩)
    r10T1 c10T1
    (fun K _ ⟨i, hi⟩ => by
      have h5 : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
      rcases h5 with rfl|rfl|rfl|rfl|rfl <;>
      simp [a10T1, b10T1, r10T1, c10T1, FieldK.dot2_eq, vec2, FieldK.mul_zero, FieldK.mul_one,
            FieldK.one_mul, FieldK.zero_add, FieldK.add_zero, FieldK.zero_ne_one.symm, FieldK.neg_one_ne_zero])
    (fun K _ i j he => by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [a10T1, b10T1, r10T1, c10T1, FieldK.dot2_eq, vec2, FieldK.mul_zero, FieldK.mul_one,
            FieldK.zero_add, FieldK.add_zero, FieldK.zero_ne_one.symm])
    (fun K _ i j he => by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [a10T1, b10T1, r10T1, c10T1, FieldK.dot2_eq, vec2, FieldK.mul_zero, FieldK.mul_one,
            FieldK.one_mul, FieldK.zero_add, FieldK.add_neg])
    (fun K _ ⟨i, hi⟩ => by
      have h5 : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
      rcases h5 with rfl|rfl|rfl|rfl|rfl <;>
      simp [a10T1, b10T1, r10T1, c10T1, FieldK.dot2_eq, vec2, FieldK.mul_zero, FieldK.zero_mul,
            FieldK.zero_add])
    ar10T1 ac10T1
    (fun ⟨i, hi⟩ => by
      have h5 : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
      rcases h5 with rfl|rfl|rfl|rfl|rfl
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨1, rfl, rfl⟩
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨1, rfl, rfl⟩
      · exact ⟨2, rfl, rfl⟩)
    (fun i j he => by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨0, rfl, Or.inl rfl⟩
      · exact ⟨1, rfl, rfl⟩
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨1, rfl, rfl⟩
      · exact ⟨1, rfl, Or.inr rfl⟩)
    (fun i j he q hr hc => by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [a10T1, b10T1, ar10T1, ac10T1] at hr hc <;> omega)
    (fun ⟨i, hi⟩ q hr hc => by
      have h5 : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
      rcases h5 with rfl|rfl|rfl|rfl|rfl <;>
      simp [a10T1, b10T1, ar10T1, ac10T1] at hr hc <;> omega)
  refine ⟨⟨⟨rfl, by decide⟩, h9A.1, h9A.2.1, h9A.2.2.1, h9A.2.2.2.2.1, h9A.2.2.2.2.2.1, h9A.2.2.2.2.2.2.1, h9A.2.2.2.2.2.2.2.2.1⟩,
          ⟨⟨by decide, rfl⟩, h9B.1, h9B.2.1, h9B.2.2.1, h9B.2.2.2.2.1, h9B.2.2.2.2.2.1, h9B.2.2.2.2.2.2.1, h9B.2.2.2.2.2.2.2.2.1⟩,
          ⟨⟨by decide, by decide⟩, h10T2.1, h10T2.2.1, h10T2.2.2.1, h10T2.2.2.2.2.1, h10T2.2.2.2.2.2.1, h10T2.2.2.2.2.2.2.1, h10T2.2.2.2.2.2.2.2.2.1⟩,
          ⟨?_, h10T1.1, h10T1.2.1, h10T1.2.2.1, h10T1.2.2.2.2.1, h10T1.2.2.2.2.2.1, h10T1.2.2.2.2.2.2.1, h10T1.2.2.2.2.2.2.2.2.1⟩⟩
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hi5 : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
  have hj5 : j=0∨j=1∨j=2∨j=3∨j=4 := by omega
  rcases hi5 with rfl|rfl|rfl|rfl|rfl <;> rcases hj5 with rfl|rfl|rfl|rfl|rfl <;>
    first | exact False.elim (hij rfl) | exact ⟨by simp [a10T1], by simp [b10T1]⟩

-- ============================================================================
-- SECTION 4: ALGEBRAIC INDUCED JOIN CRITERION & UNIVERSAL ALL-`k`
--            INVOLUTION-SYMMETRIC INDUCED `Join^k C_5` OVER `P_d`!
-- ============================================================================

/-- `[机证]` ALGEBRAIC INDUCED JOIN CRITERION:
    Whenever `k >= 1` reachable `C_5` blocks `(u, v : Fin (5 * k) → Word)` with unique markers
    `(rN, rP)` combine inside ANY promise `(W, B)` so that:
      (1) All `5*k` diagonals `u i ++ v i` lie in `W` and all `JoinC5Edge k i j` pairs lie in `B`,
      (2) EVERY intra-block non-edge pair `u i ++ v j` (same block, `¬ C5Edge`) is GENUINELY ABSENT from `B`,
      (3) Every word of `W` is a diagonal and every word of `B` is a `JoinC5Edge` pair (exact induced promise),
    then `(W, B)` realizes a GENUINE INDUCED `Join^k C_5` with EXACT `r_K = 2*k < 3*k = r_+ = r_NFA`! -/
theorem theorem_induced_join_c5_criterion
    (k : Nat) (hk : 1 ≤ k)
    (W B : Word → Prop)
    (u v : Fin (5 * k) → Word) (rN rP : Fin (5 * k) → Nat)
    (hNInj : ∀ a b, a ≠ b → rN a ≠ rN b)
    (hPInj : ∀ a b, a ≠ b → rP a ≠ rP b)
    (hU : ∀ i : Fin (5 * k), ∃ pre suf, u i = pre ++ [.neg (rN i)] ++ suf ∧
      (∀ a ∈ pre, ∀ t, a.idx ≠ rN t ∧ a.idx ≠ rP t) ∧
      (∀ a ∈ suf, ∀ t, a.idx ≠ rN t ∧ a.idx ≠ rP t))
    (hV : ∀ j : Fin (5 * k), ∃ pre suf, v j = pre ++ [.pos (rP j)] ++ suf ∧
      (∀ a ∈ pre, ∀ t, a.idx ≠ rN t ∧ a.idx ≠ rP t) ∧
      (∀ a ∈ suf, ∀ t, a.idx ≠ rN t ∧ a.idx ≠ rP t))
    (hW_iff : ∀ w, W w ↔ ∃ i : Fin (5 * k), w = u i ++ v i)
    (hB_iff : ∀ w, B w ↔ ∃ i j : Fin (5 * k), JoinC5Edge k i j ∧ w = u i ++ v j)
    (hInduced_absent : ∀ i j : Fin (5 * k), i.val / 5 = j.val / 5 →
      ¬ C5Edge ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩ ⟨j.val % 5, Nat.mod_lt _ (by decide)⟩ →
      ¬ B (u i ++ v j)) :
    (∀ i j : Fin (5 * k), i.val / 5 = j.val / 5 →
      ¬ C5Edge ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩ ⟨j.val % 5, Nat.mod_lt _ (by decide)⟩ →
      ¬ B (u i ++ v j)) ∧
    (∀ (K : Type) [FieldK K], ∀ r < 2 * k, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
    (∀ (K : Type) [FieldK K], SignedPromiseCertifies (repJoinMarked K k rN rP) W B) ∧
    (∀ (K : Type) [OrderedFieldK K], ∀ r < 3 * k, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
    (∀ r < 3 * k, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B) ∧
    NFAPromiseCertifies (nfaJoinMarked k rN rP) W B ∧
    (∀ (K : Type) [OrderedFieldK K], NonNegPromiseCertifies (nfaToNonNeg K (nfaJoinMarked k rN rP)) W B) := by
  have hNFA_cert : NFAPromiseCertifies (nfaJoinMarked k rN rP) W B := by
    constructor
    · intro w hw
      rcases (hW_iff w).mp hw with ⟨i, rfl⟩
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
    · intro w hb ⟨q0, qf, _, hrun, _⟩
      rcases (hB_iff w).mp hb with ⟨i, j, hedge, rfl⟩
      rcases (nfaJoinMarked_run_iff k rN rP q0 qf (u i ++ v j)).mp hrun with ⟨rfl, hall⟩
      rcases hU i with ⟨pU, sU, huEq, _, _⟩
      rcases hV j with ⟨pV, sV, hvEq, _, _⟩
      have hmi : SignedLetter.neg (rN i) ∈ u i ++ v j := by rw [huEq]; simp
      have hmj : SignedLetter.pos (rP j) ∈ u i ++ v j := by rw [hvEq]; simp
      exact joinColor3_proper hedge (((hall _ hmi).1 i rfl).symm.trans ((hall _ hmj).2 j rfl))
  refine ⟨hInduced_absent, ?_, ?_, ?_, ?_, hNFA_cert, fun K _ => theorem_nfa_compiles_to_nonneg K _ W B hNFA_cert⟩
  · intro K _ r hr rep
    let idx2k : Fin (2 * k) → Fin (5 * k) := fun t => ⟨5 * (t.val / 2) + t.val % 2, by have := t.isLt; omega⟩
    exact (theorem_triangular_Km_rank_ge_m K (2 * k) W B
      (fun t => u (idx2k t)) (fun t => v (idx2k t))
      (fun t => (hW_iff _).mpr ⟨idx2k t, rfl⟩)
      (fun t1 t2 ht => (hB_iff _).mpr ⟨idx2k t1, idx2k t2, by
        by_cases hblk : t1.val / 2 < t2.val / 2
        · left; dsimp only [idx2k]; omega
        · right; dsimp only [idx2k]
          have heq : t1.val / 2 = t2.val / 2 := by omega
          have h0 : t1.val % 2 = 0 := by omega
          have h1 : t2.val % 2 = 1 := by omega
          refine ⟨by omega, Or.inl ⟨Fin.ext (by show (5 * (t1.val / 2) + t1.val % 2) % 5 = 0; omega),
                                    Fin.ext (by show (5 * (t2.val / 2) + t2.val % 2) % 5 = 1; omega)⟩⟩, rfl⟩)).1 r hr rep
  · intro K _
    constructor
    · intro w hw
      rcases (hW_iff w).mp hw with ⟨i, rfl⟩
      rcases hU i with ⟨pU, sU, huEq, hpU, hsU⟩
      rcases hV i with ⟨pV, sV, hvEq, hpV, hsV⟩
      rw [huEq, hvEq, repJoinMarked_eval_marked K hk rN rP hNInj hPInj i i pU sU pV sV hpU hsU hpV hsV,
          rowJoinIdx_dot_diag K i]
      exact FieldK.zero_ne_one.symm
    · intro w hb
      rcases (hB_iff w).mp hb with ⟨i, j, hedge, rfl⟩
      rcases hU i with ⟨pU, sU, huEq, hpU, hsU⟩
      rcases hV j with ⟨pV, sV, hvEq, hpV, hsV⟩
      rw [huEq, hvEq, repJoinMarked_eval_marked K hk rN rP hNInj hPInj i j pU sU pV sV hpU hsU hpV hsV]
      exact rowJoinIdx_dot_edge K hedge
  · intro K _ r hr nn hnn
    rcases theorem_nonneg_promise_ge_chromatic K nn W B u v (JoinC5Edge k) hnn
      (fun i => (hW_iff _).mpr ⟨i, rfl⟩) (fun i j hij => (hB_iff _).mpr ⟨i, j, hij, rfl⟩) with ⟨c, hc⟩
    have := joinC5_chromatic_lb k r c hc; omega
  · intro r hr A hA
    have hex : ∀ i : Fin (5 * k), ∃ q : Fin r,
        (∃ q0, A.init q0 ∧ nfaRun A q0 (u i) q) ∧ (∃ qf, nfaRun A q (v i) qf ∧ A.accept qf) := by
      intro i
      rcases hA.1 _ ((hW_iff _).mpr ⟨i, rfl⟩) with ⟨q0, qf, hi, hrun, ha⟩
      rcases (nfaRun_append A q0 qf (u i) (v i)).mp hrun with ⟨qm, hru, hrv⟩
      exact ⟨qm, ⟨q0, hi, hru⟩, ⟨qf, hrv, ha⟩⟩
    let c : Fin (5 * k) → Fin r := fun i => Classical.choose (hex i)
    have hc : ∀ i, (∃ q0, A.init q0 ∧ nfaRun A q0 (u i) (c i)) ∧ (∃ qf, nfaRun A (c i) (v i) qf ∧ A.accept qf) :=
      fun i => Classical.choose_spec (hex i)
    have hprop : ∀ i j, JoinC5Edge k i j → c i ≠ c j := by
      intro i j hij heq
      rcases (hc i).1 with ⟨s0, hs0, hru⟩; rcases (hc j).2 with ⟨sf, hrv, hsf⟩
      rw [← heq] at hrv
      exact hA.2 _ ((hB_iff _).mpr ⟨i, j, hij, rfl⟩) ⟨s0, sf, hs0, (nfaRun_append A s0 sf (u i) (v j)).mpr ⟨c i, hru, hrv⟩, hsf⟩
    have := joinC5_chromatic_lb k r c hprop; omega

-- Universal ALL-`k` Involution-Symmetric Induced `Join^k C_5` over `P_d`!
def baseJoinA : Nat → Nat | 0 => 8 | 1 => 5 | 2 => 3 | 3 => 2 | _ => 0
def baseJoinB : Nat → Nat | 0 => 9 | 1 => 7 | 2 => 6 | 3 => 4 | _ => 1

def aTS (k : Nat) (i : Fin (5 * k)) : Nat := 10 * (k - 1 - i.val / 5) + baseJoinA (i.val % 5) + 1
def bTS (k : Nat) (j : Fin (5 * k)) : Nat := 10 * (k - 1 - j.val / 5) + baseJoinB (j.val % 5) + 1

theorem aTS_inj (k : Nat) : ∀ i j : Fin (5 * k), i ≠ j → aTS k i ≠ aTS k j := by
  intro i j hij heq
  apply hij
  have hi := i.isLt; have hj := j.isLt
  have h1 : baseJoinA (i.val % 5) < 10 := by unfold baseJoinA; split <;> omega
  have h2 : baseJoinA (j.val % 5) < 10 := by unfold baseJoinA; split <;> omega
  unfold aTS at heq
  have hblk : k - 1 - i.val / 5 = k - 1 - j.val / 5 := by omega
  have hdiv : i.val / 5 = j.val / 5 := by omega
  have hba : baseJoinA (i.val % 5) = baseJoinA (j.val % 5) := by omega
  have hri : i.val % 5 = 0 ∨ i.val % 5 = 1 ∨ i.val % 5 = 2 ∨ i.val % 5 = 3 ∨ i.val % 5 = 4 := by omega
  have hrj : j.val % 5 = 0 ∨ j.val % 5 = 1 ∨ j.val % 5 = 2 ∨ j.val % 5 = 3 ∨ j.val % 5 = 4 := by omega
  have hmod : i.val % 5 = j.val % 5 := by
    rcases hri with h | h | h | h | h <;> rcases hrj with h' | h' | h' | h' | h' <;>
      simp [h, h', baseJoinA] at hba <;> omega
  exact Fin.ext (by omega)

theorem bTS_inj (k : Nat) : ∀ i j : Fin (5 * k), i ≠ j → bTS k i ≠ bTS k j := by
  intro i j hij heq
  apply hij
  have hi := i.isLt; have hj := j.isLt
  have h1 : baseJoinB (i.val % 5) < 10 := by unfold baseJoinB; split <;> omega
  have h2 : baseJoinB (j.val % 5) < 10 := by unfold baseJoinB; split <;> omega
  unfold bTS at heq
  have hblk : k - 1 - i.val / 5 = k - 1 - j.val / 5 := by omega
  have hdiv : i.val / 5 = j.val / 5 := by omega
  have hbb : baseJoinB (i.val % 5) = baseJoinB (j.val % 5) := by omega
  have hri : i.val % 5 = 0 ∨ i.val % 5 = 1 ∨ i.val % 5 = 2 ∨ i.val % 5 = 3 ∨ i.val % 5 = 4 := by omega
  have hrj : j.val % 5 = 0 ∨ j.val % 5 = 1 ∨ j.val % 5 = 2 ∨ j.val % 5 = 3 ∨ j.val % 5 = 4 := by omega
  have hmod : i.val % 5 = j.val % 5 := by
    rcases hri with h | h | h | h | h <;> rcases hrj with h' | h' | h' | h' | h' <;>
      simp [h, h', baseJoinB] at hbb <;> omega
  exact Fin.ext (by omega)

theorem aTS_ne_bTS (k : Nat) (i j : Fin (5 * k)) : aTS k i ≠ bTS k j := by
  intro heq
  have h1 : baseJoinA (i.val % 5) < 10 := by unfold baseJoinA; split <;> omega
  have h2 : baseJoinB (j.val % 5) < 10 := by unfold baseJoinB; split <;> omega
  unfold aTS bTS at heq
  have hrem : baseJoinA (i.val % 5) = baseJoinB (j.val % 5) := by omega
  have hri : i.val % 5 = 0 ∨ i.val % 5 = 1 ∨ i.val % 5 = 2 ∨ i.val % 5 = 3 ∨ i.val % 5 = 4 := by omega
  have hrj : j.val % 5 = 0 ∨ j.val % 5 = 1 ∨ j.val % 5 = 2 ∨ j.val % 5 = 3 ∨ j.val % 5 = 4 := by omega
  rcases hri with h | h | h | h | h <;> rcases hrj with h' | h' | h' | h' | h' <;>
    simp [h, h', baseJoinA, baseJoinB] at hrem

theorem aTS_lt_bTS_diag (k : Nat) (i : Fin (5 * k)) : 1 ≤ aTS k i ∧ aTS k i < bTS k i := by
  unfold aTS bTS
  have hri : i.val % 5 = 0 ∨ i.val % 5 = 1 ∨ i.val % 5 = 2 ∨ i.val % 5 = 3 ∨ i.val % 5 = 4 := by omega
  rcases hri with h | h | h | h | h <;> simp [h, baseJoinA, baseJoinB] <;> omega

theorem bTS_lt_aTS_edge (k : Nat) {i j : Fin (5 * k)} (h : JoinC5Edge k i j) :
    1 ≤ bTS k j ∧ bTS k j < aTS k i := by
  have hi := i.isLt; have hj := j.isLt
  unfold aTS bTS
  rcases h with hblk | ⟨hblk, hc5⟩
  · have h2 : baseJoinB (j.val % 5) ≤ 9 := by unfold baseJoinB; split <;> omega
    omega
  · rw [hblk]
    rcases hc5 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hi0 : i.val % 5 = 0 := congrArg Fin.val h1; have hj1 : j.val % 5 = 1 := congrArg Fin.val h2
      simp [hi0, hj1, baseJoinA, baseJoinB]
    · have hi0 : i.val % 5 = 0 := congrArg Fin.val h1; have hj2 : j.val % 5 = 2 := congrArg Fin.val h2
      simp [hi0, hj2, baseJoinA, baseJoinB]
    · have hi1 : i.val % 5 = 1 := congrArg Fin.val h1; have hj3 : j.val % 5 = 3 := congrArg Fin.val h2
      simp [hi1, hj3, baseJoinA, baseJoinB]
    · have hi2 : i.val % 5 = 2 := congrArg Fin.val h1; have hj4 : j.val % 5 = 4 := congrArg Fin.val h2
      simp [hi2, hj4, baseJoinA, baseJoinB]
    · have hi3 : i.val % 5 = 3 := congrArg Fin.val h1; have hj4 : j.val % 5 = 4 := congrArg Fin.val h2
      simp [hi3, hj4, baseJoinA, baseJoinB]

def W_joinSym (k : Nat) (w : Word) : Prop :=
  (∃ i : Fin (5 * k), w = [.pos (aTS k i), .neg (bTS k i)]) ∨
  (∃ i j : Fin (5 * k), JoinC5Edge k i j ∧ w = [.pos (bTS k j), .neg (aTS k i)])

def B_joinSym (k : Nat) (w : Word) : Prop :=
  (∃ i j : Fin (5 * k), JoinC5Edge k i j ∧ w = [.pos (aTS k i), .neg (bTS k j)]) ∨
  (∃ i : Fin (5 * k), w = [.pos (bTS k i), .neg (aTS k i)])

theorem joinSym_inv_iff (k : Nat) (w : Word) : B_joinSym k w ↔ W_joinSym k (invWord w) := by
  have hinv2 : ∀ x y : Nat, invWord [.pos x, .neg y] = [.pos y, .neg x] := fun _ _ => rfl
  constructor
  · rintro (⟨i, j, he, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inr ⟨i, j, he, hinv2 _ _⟩
    · exact Or.inl ⟨i, hinv2 _ _⟩
  · intro h
    have hw : w = invWord (invWord w) := (invWord_invWord w).symm
    rcases h with ⟨i, heq⟩ | ⟨i, j, he, heq⟩
    · rw [heq] at hw; exact Or.inr ⟨i, hw⟩
    · rw [heq] at hw; exact Or.inl ⟨i, j, he, hw⟩

theorem OrderedFieldK.natCast_add {K : Type} [OrderedFieldK K] (a b : Nat) :
    OrderedFieldK.natCast K (a + b) = FieldK.add (OrderedFieldK.natCast K a) (OrderedFieldK.natCast K b) := by
  induction b with
  | zero => exact (FieldK.add_zero _).symm
  | succ b' ih =>
    change OrderedFieldK.natCast K ((a + b') + 1) = _
    change FieldK.add (OrderedFieldK.natCast K (a + b')) FieldK.one =
           FieldK.add (OrderedFieldK.natCast K a) (FieldK.add (OrderedFieldK.natCast K b') FieldK.one)
    rw [ih, FieldK.add_assoc]

theorem OrderedFieldK.natCast_sub_ne_zero_of_lt {K : Type} [OrderedFieldK K] {a b : Nat} (hlt : a < b) :
    FieldK.add (OrderedFieldK.natCast K b) (FieldK.neg (OrderedFieldK.natCast K a)) ≠ FieldK.zero := by
  have hEq : b = (b - a - 1) + 1 + a := by omega
  rw [hEq, OrderedFieldK.natCast_add, FieldK.add_assoc, FieldK.add_neg, FieldK.add_zero]
  exact OrderedFieldK.natCast_succ_ne_zero (b - a - 1)

def rowJoinSym (K : Type) [OrderedFieldK K] (k : Nat) (x : Nat) : Fin (2 * k) → K :=
  match findFinAux (5 * k) (aTS k) x with
  | some i => rowJoinIdx K k i
  | none =>
    match findFinAux (5 * k) (bTS k) x with
    | some j => fun c => if c.val = 0 then OrderedFieldK.natCast K j.val else if c.val = 1 then FieldK.one else FieldK.zero
    | none => fun _ => FieldK.zero

def colJoinSym (K : Type) [OrderedFieldK K] (k : Nat) (y : Nat) : Fin (2 * k) → K :=
  match findFinAux (5 * k) (bTS k) y with
  | some j => colJoinIdx K k j
  | none =>
    match findFinAux (5 * k) (aTS k) y with
    | some i => fun c => if c.val = 0 then FieldK.one else if c.val = 1 then FieldK.neg (OrderedFieldK.natCast K i.val) else FieldK.zero
    | none => fun _ => FieldK.zero

theorem exists_bit_lt : ∀ (n a b : Nat), a < b → b < 2 ^ n →
    ∃ p : Nat, p < n ∧ (a / 2 ^ p) % 2 = 0 ∧ (b / 2 ^ p) % 2 = 1
  | 0, a, b, hlt, hb => by simp at hb; omega
  | n + 1, a, b, hlt, hb => by
      have hb2 : b / 2 < 2 ^ n := by
        have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
        omega
      by_cases hdiv : a / 2 < b / 2
      · rcases exists_bit_lt n (a / 2) (b / 2) hdiv hb2 with ⟨p, hp, ha0, hb1⟩
        refine ⟨p + 1, by omega, ?_, ?_⟩
        · have h1 : a / 2 ^ (p + 1) = (a / 2) / 2 ^ p := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ p) 2, ← Nat.div_div_eq_div_mul]
          rw [h1]; exact ha0
        · have h1 : b / 2 ^ (p + 1) = (b / 2) / 2 ^ p := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ p) 2, ← Nat.div_div_eq_div_mul]
          rw [h1]; exact hb1
      · have heq : a / 2 = b / 2 := by omega
        exact ⟨0, Nat.zero_lt_succ n, by simp; omega, by simp; omega⟩

theorem five_mul_lt_pow_three : ∀ k : Nat, 1 ≤ k → 5 * k < 2 ^ (3 * k)
  | 0, hk => by omega
  | 1, _ => by decide
  | k + 2, _ => by
      have ih := five_mul_lt_pow_three (k + 1) (by omega)
      have hpow : 2 ^ (3 * (k + 2)) = 2 ^ (3 * (k + 1)) * 8 := by
        have h1 : 3 * (k + 2) = 3 * (k + 1) + 3 := by omega
        rw [h1, Nat.pow_add]
      omega

def allowRJoinSym (k : Nat) (x : Nat) (q : Fin (3 * k)) : Prop :=
  (∃ i : Fin (5 * k), x = aTS k i ∧ q = joinColor3 k i) ∨
  (∃ j : Fin (5 * k), x = bTS k j ∧ (j.val / 2 ^ q.val) % 2 = 1)

def allowCJoinSym (k : Nat) (y : Nat) (q : Fin (3 * k)) : Prop :=
  (∃ j : Fin (5 * k), y = bTS k j ∧ q = joinColor3 k j) ∨
  (∃ i : Fin (5 * k), y = aTS k i ∧ (i.val / 2 ^ q.val) % 2 = 0)

/-- `[机证]` UNIVERSAL ALL-`k` INVOLUTION-SYMMETRIC INDUCED `Join^k C_5` OVER `P_d`:
    For EVERY `k >= 1`, `(W_joinSym k, B_joinSym k)` is:
      1. 100% INVOLUTION-SYMMETRIC (`∀ w, B_joinSym k w ↔ W_joinSym k (invWord w)`),
      2. 100% `P_d`-SOUND (`W_joinSym k ⊆ P_d^+`, `B_joinSym k ⊆ Σ* \ P_d`),
      3. 100% GENUINELY INDUCED (EVERY intra-block non-edge of every `C_5` block is ABSENT from `B_joinSym k`!),
      4. EXACT `r_K = 2 * k` over EVERY `[OrderedFieldK K]` (reusing dims `0, 1` for the rank-2 dual `j - i`!),
      5. EXACT `r_+ = r_NFA = 3 * k` over EVERY `[OrderedFieldK K]` (reusing `3*k` states as binary bit-states
         for the dual `i < j` distinguisher via `5 * k < 2 ^ (3 * k)`!)!
    Proving unconditionally that involution symmetry + `P_d` soundness NEVER prevents unbounded
    induced rank separation `r_+ - r_K = k → ∞`! -/
theorem theorem_all_k_involution_symmetric_induced_join_c5 (k : Nat) (hk : 1 ≤ k) :
    (∀ w, B_joinSym k w ↔ W_joinSym k (invWord w)) ∧
    (∀ w, W_joinSym k w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_joinSym k w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ i j : Fin (5 * k), i.val / 5 = j.val / 5 →
      ¬ C5Edge ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩ ⟨j.val % 5, Nat.mod_lt _ (by decide)⟩ →
      ¬ B_joinSym k [.pos (aTS k i), .neg (bTS k j)]) ∧
    (∀ (K : Type) [FieldK K], ∀ r < 2 * k, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep (W_joinSym k) (B_joinSym k)) ∧
    (∀ (K : Type) [OrderedFieldK K], SignedPromiseCertifies (pairRep K (2 * k) (rowJoinSym K k) (colJoinSym K k)) (W_joinSym k) (B_joinSym k)) ∧
    (∀ (K : Type) [OrderedFieldK K], ∀ r < 3 * k, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn (W_joinSym k) (B_joinSym k)) ∧
    (∀ r < 3 * k, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A (W_joinSym k) (B_joinSym k)) ∧
    NFAPromiseCertifies (pairNFA (3 * k) (allowRJoinSym k) (allowCJoinSym k)) (W_joinSym k) (B_joinSym k) ∧
    (∀ (K : Type) [OrderedFieldK K], NonNegPromiseCertifies (nfaToNonNeg K (pairNFA (3 * k) (allowRJoinSym k) (allowCJoinSym k))) (W_joinSym k) (B_joinSym k)) := by
  have hNFA : NFAPromiseCertifies (pairNFA (3 * k) (allowRJoinSym k) (allowCJoinSym k)) (W_joinSym k) (B_joinSym k) := by
    constructor
    · rintro w (⟨i, rfl⟩ | ⟨i, j, he, rfl⟩)
      · exact (pairNFA_accepts_iff (by omega) _ _ _ _).mpr
          ⟨joinColor3 k i, Or.inl ⟨i, rfl, rfl⟩, Or.inl ⟨i, rfl, rfl⟩⟩
      · have hlt : i.val < j.val := joinC5Edge_lt he
        have hjlt : j.val < 2 ^ (3 * k) := Nat.lt_trans j.isLt (five_mul_lt_pow_three k hk)
        rcases exists_bit_lt (3 * k) i.val j.val hlt hjlt with ⟨p, hp, hi0, hj1⟩
        exact (pairNFA_accepts_iff (by omega) _ _ _ _).mpr
          ⟨⟨p, hp⟩, Or.inr ⟨j, rfl, hj1⟩, Or.inr ⟨i, rfl, hi0⟩⟩
    · rintro w (⟨i, j, he, rfl⟩ | ⟨i, rfl⟩) hacc
      · rcases (pairNFA_accepts_iff (by omega) _ _ _ _).mp hacc with ⟨q, hr, hc⟩
        rcases hr with ⟨i', hi', hqi⟩ | ⟨j', hj', _⟩
        · rcases hc with ⟨j', hj', hqj⟩ | ⟨i'', hi'', _⟩
          · have hiEq : i = i' := Classical.byContradiction (fun h => aTS_inj k i i' h hi')
            have hjEq : j = j' := Classical.byContradiction (fun h => bTS_inj k j j' h hj')
            subst hiEq; subst hjEq
            exact joinColor3_proper he (hqi.symm.trans hqj)
          · exact aTS_ne_bTS k i'' j hi''.symm
        · exact aTS_ne_bTS k i j' hj'
      · rcases (pairNFA_accepts_iff (by omega) _ _ _ _).mp hacc with ⟨q, hr, hc⟩
        rcases hr with ⟨i', hi', _⟩ | ⟨j', hj', hj1⟩
        · exact aTS_ne_bTS k i' i hi'.symm
        · rcases hc with ⟨j'', hj'', _⟩ | ⟨i', hi', hi0⟩
          · exact aTS_ne_bTS k i j'' hj''
          · have hjEq : i = j' := Classical.byContradiction (fun h => bTS_inj k i j' h hj')
            have hiEq : i = i' := Classical.byContradiction (fun h => aTS_inj k i i' h hi')
            subst hjEq; subst hiEq
            omega
  refine ⟨joinSym_inv_iff k, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hNFA, fun K _ => theorem_nfa_compiles_to_nonneg K _ _ _ hNFA⟩
  · rintro w (⟨i, rfl⟩ | ⟨i, j, he, rfl⟩)
    · have hi := aTS_lt_bTS_diag k i
      exact ⟨validWord_pos_neg hi.1 (by omega), inPd_pos_neg_of_lt hi.2⟩
    · have he' := bTS_lt_aTS_edge k he
      exact ⟨validWord_pos_neg he'.1 (by omega), inPd_pos_neg_of_lt he'.2⟩
  · rintro w (⟨i, j, he, rfl⟩ | ⟨i, rfl⟩)
    · have he' := bTS_lt_aTS_edge k he
      exact ⟨validWord_pos_neg (by omega) he'.1, not_inPd_pos_neg_of_gt (by omega) he'.2⟩
    · have hi := aTS_lt_bTS_diag k i
      exact ⟨validWord_pos_neg (by omega) hi.1, not_inPd_pos_neg_of_gt (by omega) hi.2⟩
  · -- Genuine inducedness: intra-block non-edges are ABSENT from `B_joinSym k`!
    intro i j hblk hnc5 hb
    rcases hb with ⟨i', j', he, hEq⟩ | ⟨i', hEq⟩
    · injection hEq with h1 htail
      injection h1 with haEq
      injection htail with h2 _
      injection h2 with hbEq
      have hiEq : i = i' := Classical.byContradiction (fun h => aTS_inj k i i' h haEq)
      have hjEq : j = j' := Classical.byContradiction (fun h => bTS_inj k j j' h hbEq)
      subst hiEq; subst hjEq
      rcases he with hlt | ⟨_, hc5⟩
      · omega
      · exact hnc5 hc5
    · injection hEq with h1 _
      injection h1 with hab
      exact aTS_ne_bTS k i i' hab
  · -- `2*k <= r_K` via embedded `K_{2k}`
    intro K _ r hr rep
    let idx2k : Fin (2 * k) → Fin (5 * k) := fun t => ⟨5 * (t.val / 2) + t.val % 2, by have := t.isLt; omega⟩
    exact (theorem_triangular_Km_rank_ge_m K (2 * k) (W_joinSym k) (B_joinSym k)
      (fun t => [.pos (aTS k (idx2k t))]) (fun t => [.neg (bTS k (idx2k t))])
      (fun t => Or.inl ⟨idx2k t, rfl⟩)
      (fun t1 t2 ht => Or.inl ⟨idx2k t1, idx2k t2, by
        by_cases hblk : t1.val / 2 < t2.val / 2
        · left; dsimp only [idx2k]; omega
        · right; dsimp only [idx2k]
          have heq : t1.val / 2 = t2.val / 2 := by omega
          have h0 : t1.val % 2 = 0 := by omega
          have h1 : t2.val % 2 = 1 := by omega
          refine ⟨by omega, Or.inl ⟨Fin.ext (by show (5 * (t1.val / 2) + t1.val % 2) % 5 = 0; omega),
                                    Fin.ext (by show (5 * (t2.val / 2) + t2.val % 2) % 5 = 1; omega)⟩⟩, rfl⟩)).1 r hr rep
  · -- `r_K <= 2*k` via `pairRep K (2*k) (rowJoinSym K k) (colJoinSym K k)`
    intro K _
    have hRowA : ∀ i : Fin (5 * k), rowJoinSym K k (aTS k i) = rowJoinIdx K k i := fun i => by
      simp [rowJoinSym, findFinAux_eq_some (aTS_inj k) rfl]
    have hColB : ∀ j : Fin (5 * k), colJoinSym K k (bTS k j) = colJoinIdx K k j := fun j => by
      simp [colJoinSym, findFinAux_eq_some (bTS_inj k) rfl]
    have hRowB : ∀ j : Fin (5 * k), rowJoinSym K k (bTS k j) =
        fun c => if c.val = 0 then OrderedFieldK.natCast K j.val else if c.val = 1 then FieldK.one else FieldK.zero := fun j => by
      have hn : findFinAux (5 * k) (aTS k) (bTS k j) = none :=
        findFinAux_eq_none (fun i => aTS_ne_bTS k i j)
      simp [rowJoinSym, hn, findFinAux_eq_some (bTS_inj k) rfl]
    have hColA : ∀ i : Fin (5 * k), colJoinSym K k (aTS k i) =
        fun c => if c.val = 0 then FieldK.one else if c.val = 1 then FieldK.neg (OrderedFieldK.natCast K i.val) else FieldK.zero := fun i => by
      have hn : findFinAux (5 * k) (bTS k) (aTS k i) = none :=
        findFinAux_eq_none (fun j => (aTS_ne_bTS k i j).symm)
      simp [colJoinSym, hn, findFinAux_eq_some (aTS_inj k) rfl]
    have hDualDot : ∀ i j : Fin (5 * k),
        FieldK.dot (rowJoinSym K k (bTS k j)) (colJoinSym K k (aTS k i)) =
        FieldK.add (OrderedFieldK.natCast K j.val) (FieldK.neg (OrderedFieldK.natCast K i.val)) := by
      intro i j
      rw [hRowB j, hColA i]
      unfold FieldK.dot
      rw [sumFin_2k_block k 0 hk]
      · simp [FieldK.mul_one, FieldK.one_mul]
      · intro c hc
        have h0 : c.val ≠ 0 := by omega
        have h1 : c.val ≠ 1 := by omega
        simp [h0, h1, FieldK.zero_mul]
    constructor
    · rintro w (⟨i, rfl⟩ | ⟨i, j, he, rfl⟩)
      · rw [pairRep_eval K (by omega), hRowA i, hColB i, rowJoinIdx_dot_diag K i]
        exact FieldK.zero_ne_one.symm
      · rw [pairRep_eval K (by omega), hDualDot i j]
        exact OrderedFieldK.natCast_sub_ne_zero_of_lt (joinC5Edge_lt he)
    · rintro w (⟨i, j, he, rfl⟩ | ⟨i, rfl⟩)
      · rw [pairRep_eval K (by omega), hRowA i, hColB j]
        exact rowJoinIdx_dot_edge K he
      · rw [pairRep_eval K (by omega), hDualDot i i]
        exact FieldK.add_neg _
  · -- `3*k <= r_+`
    intro K _ r hr nn hnn
    rcases theorem_nonneg_promise_ge_chromatic K nn (W_joinSym k) (B_joinSym k)
      (fun i => [.pos (aTS k i)]) (fun i => [.neg (bTS k i)]) (JoinC5Edge k) hnn
      (fun i => Or.inl ⟨i, rfl⟩) (fun i j hij => Or.inl ⟨i, j, hij, rfl⟩) with ⟨c, hc⟩
    have := joinC5_chromatic_lb k r c hc; omega
  · -- `3*k <= r_NFA`
    intro r hr A hA
    have hex : ∀ i : Fin (5 * k), ∃ q : Fin r,
        (∃ q0, A.init q0 ∧ nfaRun A q0 [.pos (aTS k i)] q) ∧
        (∃ qf, nfaRun A q [.neg (bTS k i)] qf ∧ A.accept qf) := by
      intro i
      rcases hA.1 _ (Or.inl ⟨i, rfl⟩) with ⟨q0, qf, hi, hrun, ha⟩
      rcases (nfaRun_append A q0 qf [.pos (aTS k i)] [.neg (bTS k i)]).mp hrun with ⟨qm, hru, hrv⟩
      exact ⟨qm, ⟨q0, hi, hru⟩, ⟨qf, hrv, ha⟩⟩
    let c : Fin (5 * k) → Fin r := fun i => Classical.choose (hex i)
    have hc : ∀ i, (∃ q0, A.init q0 ∧ nfaRun A q0 [.pos (aTS k i)] (c i)) ∧
                   (∃ qf, nfaRun A (c i) [.neg (bTS k i)] qf ∧ A.accept qf) :=
      fun i => Classical.choose_spec (hex i)
    have hprop : ∀ i j, JoinC5Edge k i j → c i ≠ c j := by
      intro i j hij heq
      rcases (hc i).1 with ⟨s0, hs0, hru⟩; rcases (hc j).2 with ⟨sf, hrv, hsf⟩
      rw [← heq] at hrv
      exact hA.2 _ (Or.inl ⟨i, j, hij, rfl⟩) ⟨s0, sf, hs0, (nfaRun_append A s0 sf [.pos (aTS k i)] [.neg (bTS k j)]).mpr ⟨c i, hru, hrv⟩, hsf⟩
    have := joinC5_chromatic_lb k r c hprop; omega

-- ============================================================================
-- SECTION 5: REAL CLOSED-UTLC BREAKTHROUGHS (PURE-KERNEL CERTIFIED!)
--   5A. 32-Cell `utNestLK4D5E1` & 28-Cell Zero-Church `utMut9_MixL3R4_Dkeep1`
--       Real Closed-UTLC Involution-Symmetric Triangle-Free `C_5` Separations!
--   5B. 7-Vertex 12-Edge `K_4`-Free 4-Critical Graph `H_7` (Global Unfiltered
--       FIFO Step-1464 `omega = 3 < 4 = chi` Witness & Abstract Rank 3 vs 4)!
-- ============================================================================

def utDriverL : Nat → UTerm
  | 0 => .lam (.var 0)
  | n + 1 =>
      let rec go : Nat → UTerm
        | 0 => .var 0
        | k + 1 => .app (go k) (.var 0)
      .lam (go (n + 1))

/-- 32-cell closed UTLC term `nest_L_k4_d5_end1 = driver_L(5) (make_kv_nested 4 2 1)`. -/
def utB4End1 : UTerm :=
  .lam (.lam (.lam (.lam
    (.app (.app utChurch2
      (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.var 0)))))
                  (.app (.var 1) (.var 0)))))
      (.var 1)))))

def utNestLK4D5E1 : UTerm := .app (utDriverL 5) utB4End1

/-- 28-cell ZERO-CHURCH-NUMERAL closed UTLC term `utMut9_MixL3R4_Dkeep1`:
    `(\x. ((x x) x) (x (x (x x)))) (\a b d. (\f. (\x. f x) f) (\c. d (b (a c))))`. -/
def utDrvMixL3R4 : UTerm :=
  .lam (.app (.app (.app (.var 0) (.var 0)) (.var 0))
             (.app (.var 0) (.app (.var 0) (.app (.var 0) (.var 0)))))

def utDkeep1 : UTerm := .lam (.app (.lam (.app (.var 1) (.var 0))) (.var 0))

def utB3Dkeep1 : UTerm :=
  .lam (.lam (.lam (.app utDkeep1 (.lam (.app (.var 1) (.app (.var 2) (.app (.var 3) (.var 0))))))))

def utMut9_MixL3R4_Dkeep1 : UTerm := .app utDrvMixL3R4 utB3Dkeep1

theorem utNestLK4D5E1_isClosed : utNestLK4D5E1.isClosed 0 = true := rfl
theorem utMut9_isClosed : utMut9_MixL3R4_Dkeep1.isClosed 0 = true := rfl

def n7U : Fin 5 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 33, .neg 21, .neg 25, .neg 28, .pos 1, .pos 25, .pos 21, .neg 27, .neg 37, .pos 1, .pos 27, .neg 21, .neg 25, .pos 1, .pos 21, .neg 24, .neg 29, .neg 49, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 24, .neg 21, .neg 1, .neg 1, .neg 1]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 27, .neg 21, .neg 25, .pos 1, .pos 21, .neg 24, .neg 29, .pos 1, .pos 24, .neg 21, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 28, .pos 25, .pos 21, .neg 39, .neg 45, .pos 1, .pos 39, .neg 21, .neg 25, .neg 28, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 21, .neg 24, .neg 1, .neg 1, .neg 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 21, .neg 24, .neg 1, .neg 1, .neg 1]
  | ⟨3, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 27, .neg 21, .neg 25, .pos 1, .pos 21, .neg 24, .neg 29, .pos 1, .pos 24, .neg 21, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 8, .pos 1, .pos 31, .pos 28, .pos 25, .pos 21, .neg 41, .neg 48, .neg 64, .neg 68, .pos 1, .pos 64, .pos 48, .pos 41, .neg 21, .neg 25, .neg 28, .neg 31, .neg 1, .pos 8, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 21, .neg 24, .neg 1, .neg 1, .neg 1]
  | ⟨4, _⟩ => [.pos 117, .pos 110, .neg 111, .neg 124]

def n7V : Fin 5 → Word
  | ⟨0, _⟩ => [.neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 28, .pos 25, .pos 21, .neg 39, .neg 1, .pos 45, .pos 39, .neg 21, .neg 25, .neg 28, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 21, .neg 24, .neg 1, .pos 29, .pos 24, .neg 21, .neg 1, .pos 25, .pos 21, .neg 27, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨1, _⟩ => [.neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 49, .pos 29, .pos 24, .neg 21, .neg 1, .pos 25, .pos 21, .neg 27, .neg 1, .pos 37, .pos 27, .neg 21, .neg 25, .neg 1, .pos 28, .pos 25, .pos 21, .neg 33, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨3, _⟩ => [.neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 111, .pos 29, .pos 24, .neg 21, .neg 1, .pos 25, .pos 21, .neg 27, .neg 1, .pos 37, .pos 27, .neg 21, .neg 25, .neg 1, .pos 28, .pos 25, .pos 21, .neg 33, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 59, .pos 47, .pos 33, .neg 21, .neg 25, .neg 28, .neg 1, .pos 31, .pos 28, .pos 25, .pos 21, .neg 41, .neg 1, .pos 48, .pos 41, .neg 42, .neg 53, .pos 1, .pos 42, .neg 21, .neg 25, .neg 28, .neg 31, .neg 1, .pos 7, .neg 8, .pos 1, .pos 31, .pos 28, .pos 25, .pos 21, .neg 41, .neg 48, .neg 65, .neg 87, .neg 1, .pos 4, .neg 2]
  | ⟨4, _⟩ => [.neg 1, .pos 4, .neg 2]

def n7W : Fin 7 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 33, .neg 21, .neg 25, .neg 28, .pos 1, .pos 25, .pos 21, .neg 27, .neg 37, .pos 1, .pos 27, .neg 21, .neg 25, .pos 1, .pos 21, .neg 24, .neg 29, .neg 49, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 24, .neg 21, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 28, .pos 25, .pos 21, .neg 39, .neg 1, .pos 45, .pos 39, .neg 21, .neg 25, .neg 28, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 21, .neg 24, .neg 1, .pos 29, .pos 24, .neg 21, .neg 1, .pos 25, .pos 21, .neg 27, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 27, .neg 21, .neg 25, .pos 1, .pos 21, .neg 24, .neg 29, .pos 1, .pos 24, .neg 21, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 28, .pos 25, .pos 21, .neg 39, .neg 45, .pos 1, .pos 39, .neg 21, .neg 25, .neg 28, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 21, .neg 24, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 21, .neg 24, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 49, .pos 29, .pos 24, .neg 21, .neg 1, .pos 25, .pos 21, .neg 27, .neg 1, .pos 37, .pos 27, .neg 21, .neg 25, .neg 1, .pos 28, .pos 25, .pos 21, .neg 33, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨3, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 27, .neg 21, .neg 25, .pos 1, .pos 21, .neg 24, .neg 29, .pos 1, .pos 24, .neg 21, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 8, .pos 1, .pos 31, .pos 28, .pos 25, .pos 21, .neg 41, .neg 48, .neg 64, .neg 68, .pos 1, .pos 64, .pos 48, .pos 41, .neg 21, .neg 25, .neg 28, .neg 31, .neg 1, .pos 8, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 21, .neg 24, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 111, .pos 29, .pos 24, .neg 21, .neg 1, .pos 25, .pos 21, .neg 27, .neg 1, .pos 37, .pos 27, .neg 21, .neg 25, .neg 1, .pos 28, .pos 25, .pos 21, .neg 33, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 59, .pos 47, .pos 33, .neg 21, .neg 25, .neg 28, .neg 1, .pos 31, .pos 28, .pos 25, .pos 21, .neg 41, .neg 1, .pos 48, .pos 41, .neg 42, .neg 53, .pos 1, .pos 42, .neg 21, .neg 25, .neg 28, .neg 31, .neg 1, .pos 7, .neg 8, .pos 1, .pos 31, .pos 28, .pos 25, .pos 21, .neg 41, .neg 48, .neg 65, .neg 87, .neg 1, .pos 4, .neg 2]
  | ⟨4, _⟩ => [.pos 117, .pos 110, .neg 111, .neg 124, .neg 1, .pos 4, .neg 2]
  | ⟨5, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 33, .neg 21, .neg 25, .neg 28, .pos 1, .pos 25, .pos 21, .neg 27, .neg 37, .pos 1, .pos 27, .neg 21, .neg 25, .pos 1, .pos 21, .neg 24, .neg 29, .neg 49, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 24, .neg 21, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 8, .pos 1, .pos 31, .pos 28, .pos 25, .pos 21, .neg 41, .neg 48, .neg 64, .neg 1, .pos 68, .pos 64, .pos 48, .pos 41, .neg 21, .neg 25, .neg 28, .neg 31, .neg 1, .pos 8, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 21, .neg 24, .neg 1, .pos 29, .pos 24, .neg 21, .neg 1, .pos 25, .pos 21, .neg 27, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨6, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 87, .pos 65, .pos 48, .pos 41, .neg 21, .neg 25, .neg 28, .neg 31, .neg 1, .pos 8, .neg 7, .pos 1, .pos 31, .pos 28, .pos 25, .pos 21, .neg 42, .neg 1, .pos 53, .pos 42, .neg 41, .neg 48, .pos 1, .pos 41, .neg 21, .neg 25, .neg 28, .neg 31, .pos 1, .pos 28, .pos 25, .pos 21, .neg 33, .neg 47, .neg 59, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 33, .neg 21, .neg 25, .neg 28, .pos 1, .pos 25, .pos 21, .neg 27, .neg 37, .pos 1, .pos 27, .neg 21, .neg 25, .pos 1, .pos 21, .neg 24, .neg 29, .neg 111, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 124, .pos 111, .neg 110, .neg 117]

def m7U : Fin 5 → Word
  | ⟨0, _⟩ => [.pos 3, .neg 5, .pos 1, .pos 1, .pos 1, .pos 35, .neg 20, .neg 28, .pos 1, .pos 20, .neg 27, .neg 42, .neg 1, .pos 63, .pos 42, .pos 27, .neg 20, .neg 1, .pos 28, .pos 20, .neg 35, .neg 1, .pos 48, .pos 35, .neg 20, .neg 28, .neg 1, .pos 36, .pos 28, .pos 20, .neg 15, .neg 43, .pos 1, .pos 15, .neg 23, .neg 31, .neg 56, .pos 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1]
  | ⟨1, _⟩ => [.pos 3, .neg 5, .pos 1, .pos 1, .pos 1, .pos 23, .neg 33, .neg 40, .neg 1, .pos 53, .pos 40, .pos 33, .neg 23, .neg 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 44, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .pos 1, .pos 23, .neg 33, .neg 40, .neg 60, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .pos 60, .pos 40, .pos 33, .neg 23, .neg 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 44, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .pos 1, .pos 23, .neg 33, .neg 40, .neg 53, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .pos 53, .pos 40, .pos 33, .neg 23, .neg 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 44, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .neg 1, .pos 56, .pos 31, .pos 23, .neg 15, .neg 1, .pos 43, .pos 15, .neg 20, .neg 28, .neg 36, .pos 1, .pos 28, .pos 20, .neg 35, .neg 48, .pos 1, .pos 35, .neg 20, .neg 28, .pos 1, .pos 20, .neg 27, .neg 42, .neg 63]
  | ⟨2, _⟩ => [.pos 3, .neg 5, .pos 1, .pos 1, .pos 1, .pos 35, .neg 20, .neg 28, .pos 1, .pos 20, .neg 27, .neg 42, .pos 1, .pos 27, .neg 20, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 41, .pos 1, .pos 36, .pos 28, .pos 20, .neg 15, .neg 43, .neg 62, .neg 1, .pos 44, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .neg 1, .pos 56, .pos 31, .pos 23, .neg 15, .neg 1, .pos 43, .pos 15, .neg 20, .neg 28, .neg 36, .pos 1, .pos 28, .pos 20, .neg 35, .neg 48, .pos 1, .pos 35, .neg 20, .neg 28, .pos 1, .pos 20, .neg 27, .neg 42, .neg 63]
  | ⟨3, _⟩ => [.pos 3, .neg 5, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .neg 1, .pos 56, .pos 31, .pos 23, .neg 15, .neg 1, .pos 43, .pos 15, .neg 20, .neg 28, .neg 36, .pos 1, .pos 28, .pos 20, .neg 35, .neg 48, .pos 1, .pos 35, .neg 20, .neg 28, .pos 1, .pos 20, .neg 27, .neg 42, .neg 63]
  | ⟨4, _⟩ => [.pos 3, .neg 5, .pos 1, .pos 1, .pos 1, .pos 23, .neg 33, .neg 40, .neg 1, .pos 60, .pos 40, .pos 33, .neg 23, .neg 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 44, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .pos 1, .pos 23, .neg 33, .neg 40, .neg 53, .pos 1, .pos 40, .pos 33, .neg 23, .neg 1, .neg 1, .neg 1, .pos 51, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 23, .neg 33, .neg 40, .pos 1, .pos 33, .neg 39, .neg 59, .neg 71, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .pos 71, .pos 59, .pos 39, .neg 33, .neg 1, .pos 40, .pos 33, .neg 23, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 51, .pos 1, .pos 1, .pos 1, .pos 23, .neg 33, .neg 40, .neg 1, .pos 53, .pos 40, .pos 33, .neg 23, .neg 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 44, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .pos 1, .pos 23, .neg 33, .neg 40, .neg 60, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .pos 60, .pos 40, .pos 33, .neg 23, .neg 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 44, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .pos 1, .pos 23, .neg 33, .neg 40, .neg 53, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .pos 53, .pos 40, .pos 33, .neg 23, .neg 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 44, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .neg 1, .pos 56, .pos 31, .pos 23, .neg 15, .neg 1, .pos 43, .pos 15, .neg 20, .neg 28, .neg 36, .pos 1, .pos 28, .pos 20, .neg 35, .neg 48, .pos 1, .pos 35, .neg 20, .neg 28, .pos 1, .pos 20, .neg 27, .neg 42, .neg 63]

def m7V : Fin 5 → Word
  | ⟨0, _⟩ => [.neg 1, .pos 44, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .pos 1, .pos 23, .neg 33, .neg 40, .neg 53, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 53, .pos 40, .pos 33, .neg 23, .neg 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 44, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .pos 1, .pos 23, .neg 33, .neg 40, .neg 60, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 60, .pos 40, .pos 33, .neg 23, .neg 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 44, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .pos 1, .pos 23, .neg 33, .neg 40, .neg 53, .pos 1, .pos 40, .pos 33, .neg 23, .neg 1, .neg 1, .neg 1, .pos 51, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 23, .neg 33, .neg 40, .pos 1, .pos 33, .neg 39, .neg 59, .neg 71, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 71, .pos 59, .pos 39, .neg 33, .neg 1, .pos 40, .pos 33, .neg 23, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 51, .pos 1, .pos 1, .pos 1, .pos 23, .neg 33, .neg 40, .neg 1, .pos 53, .pos 40, .pos 33, .neg 23, .neg 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 44, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .pos 1, .pos 23, .neg 33, .neg 40, .neg 60, .pos 1, .pos 40, .pos 33, .neg 23, .neg 1, .neg 1, .neg 1, .pos 5, .neg 3]
  | ⟨1, _⟩ => [.neg 1, .pos 5, .neg 3]
  | ⟨2, _⟩ => [.neg 1, .pos 61, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 27, .neg 20, .neg 1, .neg 1, .neg 1, .pos 41, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 20, .neg 27, .neg 1, .neg 1, .neg 1, .pos 5, .neg 3]
  | ⟨3, _⟩ => [.pos 1, .pos 42, .pos 27, .neg 20, .neg 1, .pos 28, .pos 20, .neg 35, .neg 1, .neg 1, .neg 1, .pos 5, .neg 3]
  | ⟨4, _⟩ => [.neg 1, .pos 5, .neg 3]

def m7W : Fin 7 → Word
  | ⟨0, _⟩ => [.pos 3, .neg 5, .pos 1, .pos 1, .pos 1, .pos 35, .neg 20, .neg 28, .pos 1, .pos 20, .neg 27, .neg 42, .neg 1, .pos 63, .pos 42, .pos 27, .neg 20, .neg 1, .pos 28, .pos 20, .neg 35, .neg 1, .pos 48, .pos 35, .neg 20, .neg 28, .neg 1, .pos 36, .pos 28, .pos 20, .neg 15, .neg 43, .pos 1, .pos 15, .neg 23, .neg 31, .neg 56, .pos 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 44, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .pos 1, .pos 23, .neg 33, .neg 40, .neg 53, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 53, .pos 40, .pos 33, .neg 23, .neg 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 44, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .pos 1, .pos 23, .neg 33, .neg 40, .neg 60, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 60, .pos 40, .pos 33, .neg 23, .neg 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 44, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .pos 1, .pos 23, .neg 33, .neg 40, .neg 53, .pos 1, .pos 40, .pos 33, .neg 23, .neg 1, .neg 1, .neg 1, .pos 51, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 23, .neg 33, .neg 40, .pos 1, .pos 33, .neg 39, .neg 59, .neg 71, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 71, .pos 59, .pos 39, .neg 33, .neg 1, .pos 40, .pos 33, .neg 23, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 51, .pos 1, .pos 1, .pos 1, .pos 23, .neg 33, .neg 40, .neg 1, .pos 53, .pos 40, .pos 33, .neg 23, .neg 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 44, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .pos 1, .pos 23, .neg 33, .neg 40, .neg 60, .pos 1, .pos 40, .pos 33, .neg 23, .neg 1, .neg 1, .neg 1, .pos 5, .neg 3]
  | ⟨1, _⟩ => [.pos 3, .neg 5, .pos 1, .pos 1, .pos 1, .pos 23, .neg 33, .neg 40, .neg 1, .pos 53, .pos 40, .pos 33, .neg 23, .neg 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 44, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .pos 1, .pos 23, .neg 33, .neg 40, .neg 60, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .pos 60, .pos 40, .pos 33, .neg 23, .neg 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 44, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .pos 1, .pos 23, .neg 33, .neg 40, .neg 53, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .pos 53, .pos 40, .pos 33, .neg 23, .neg 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 44, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .neg 1, .pos 56, .pos 31, .pos 23, .neg 15, .neg 1, .pos 43, .pos 15, .neg 20, .neg 28, .neg 36, .pos 1, .pos 28, .pos 20, .neg 35, .neg 48, .pos 1, .pos 35, .neg 20, .neg 28, .pos 1, .pos 20, .neg 27, .neg 42, .neg 63, .neg 1, .pos 5, .neg 3]
  | ⟨2, _⟩ => [.pos 3, .neg 5, .pos 1, .pos 1, .pos 1, .pos 35, .neg 20, .neg 28, .pos 1, .pos 20, .neg 27, .neg 42, .pos 1, .pos 27, .neg 20, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 41, .pos 1, .pos 36, .pos 28, .pos 20, .neg 15, .neg 43, .neg 62, .neg 1, .pos 44, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .neg 1, .pos 56, .pos 31, .pos 23, .neg 15, .neg 1, .pos 43, .pos 15, .neg 20, .neg 28, .neg 36, .pos 1, .pos 28, .pos 20, .neg 35, .neg 48, .pos 1, .pos 35, .neg 20, .neg 28, .pos 1, .pos 20, .neg 27, .neg 42, .neg 63, .neg 1, .pos 61, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 27, .neg 20, .neg 1, .neg 1, .neg 1, .pos 41, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 20, .neg 27, .neg 1, .neg 1, .neg 1, .pos 5, .neg 3]
  | ⟨3, _⟩ => [.pos 3, .neg 5, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .neg 1, .pos 56, .pos 31, .pos 23, .neg 15, .neg 1, .pos 43, .pos 15, .neg 20, .neg 28, .neg 36, .pos 1, .pos 28, .pos 20, .neg 35, .neg 48, .pos 1, .pos 35, .neg 20, .neg 28, .pos 1, .pos 20, .neg 27, .neg 42, .neg 63, .pos 1, .pos 42, .pos 27, .neg 20, .neg 1, .pos 28, .pos 20, .neg 35, .neg 1, .neg 1, .neg 1, .pos 5, .neg 3]
  | ⟨4, _⟩ => [.pos 3, .neg 5, .pos 1, .pos 1, .pos 1, .pos 23, .neg 33, .neg 40, .neg 1, .pos 60, .pos 40, .pos 33, .neg 23, .neg 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 44, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .pos 1, .pos 23, .neg 33, .neg 40, .neg 53, .pos 1, .pos 40, .pos 33, .neg 23, .neg 1, .neg 1, .neg 1, .pos 51, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 23, .neg 33, .neg 40, .pos 1, .pos 33, .neg 39, .neg 59, .neg 71, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .pos 71, .pos 59, .pos 39, .neg 33, .neg 1, .pos 40, .pos 33, .neg 23, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 51, .pos 1, .pos 1, .pos 1, .pos 23, .neg 33, .neg 40, .neg 1, .pos 53, .pos 40, .pos 33, .neg 23, .neg 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 44, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .pos 1, .pos 23, .neg 33, .neg 40, .neg 60, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .pos 60, .pos 40, .pos 33, .neg 23, .neg 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 44, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .pos 1, .pos 23, .neg 33, .neg 40, .neg 53, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .pos 53, .pos 40, .pos 33, .neg 23, .neg 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 44, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .neg 1, .pos 56, .pos 31, .pos 23, .neg 15, .neg 1, .pos 43, .pos 15, .neg 20, .neg 28, .neg 36, .pos 1, .pos 28, .pos 20, .neg 35, .neg 48, .pos 1, .pos 35, .neg 20, .neg 28, .pos 1, .pos 20, .neg 27, .neg 42, .neg 63, .neg 1, .pos 5, .neg 3]
  | ⟨5, _⟩ => [.pos 3, .neg 5, .pos 1, .pos 1, .pos 1, .pos 27, .neg 20, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 41, .pos 1, .pos 1, .pos 1, .pos 20, .neg 27, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 61, .pos 1, .pos 63, .pos 42, .pos 27, .neg 20, .neg 1, .pos 28, .pos 20, .neg 35, .neg 1, .pos 48, .pos 35, .neg 20, .neg 28, .neg 1, .pos 36, .pos 28, .pos 20, .neg 15, .neg 43, .pos 1, .pos 15, .neg 23, .neg 31, .neg 56, .pos 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 44, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .pos 1, .pos 23, .neg 33, .neg 40, .neg 53, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 53, .pos 40, .pos 33, .neg 23, .neg 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 44, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .pos 1, .pos 23, .neg 33, .neg 40, .neg 60, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 60, .pos 40, .pos 33, .neg 23, .neg 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 44, .neg 3, .neg 2, .pos 1, .pos 3, .neg 7, .pos 1, .pos 1, .pos 1, .pos 15, .neg 23, .neg 31, .pos 1, .pos 23, .neg 33, .neg 40, .neg 53, .pos 1, .pos 40, .pos 33, .neg 23, .neg 1, .neg 1, .neg 1, .pos 5, .neg 3]
  | ⟨6, _⟩ => [.pos 3, .neg 5, .pos 1, .pos 1, .pos 1, .pos 27, .neg 20, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 41, .pos 1, .pos 1, .pos 1, .pos 20, .neg 27, .neg 1, .neg 1, .neg 1, .pos 7, .neg 3, .neg 1, .pos 2, .pos 3, .neg 61, .pos 1, .pos 63, .pos 42, .pos 27, .neg 20, .neg 1, .pos 28, .pos 20, .neg 35, .neg 1, .pos 48, .pos 35, .neg 20, .neg 28, .neg 1, .pos 36, .pos 28, .pos 20, .neg 15, .neg 43, .pos 1, .pos 15, .neg 23, .neg 31, .neg 56, .pos 1, .pos 31, .pos 23, .neg 15, .neg 1, .neg 1, .neg 1, .pos 5, .neg 3]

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

-- 5A-1: Pure-kernel certification of `utNestLK4D5E1` FIFO step-1464 7-word involution-symmetric C_5!
def W_N7_sym (w : Word) : Prop := ∃ i : Fin 7, w = n7W i
def B_N7_sym (w : Word) : Prop := ∃ i : Fin 7, w = invWord (n7W i)

theorem N7_sym_inv_iff (w : Word) : B_N7_sym w ↔ W_N7_sym (invWord w) := by
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i, invWord_invWord _⟩
  · rintro ⟨i, h⟩; exact ⟨i, by rw [← invWord_invWord w, h]⟩

def parikhWtN7 : SignedLetter → Int
  | .neg 124 => 3
  | .neg 111 => -7
  | .neg 68 => -5
  | .neg 49 => -3
  | .neg 45 => -2
  | .neg 39 => -3
  | .neg 21 => 1
  | _ => 0

private def checkN7Words : Bool :=
  checkAllFin 7 (fun i =>
    validWordBool (n7W i) && isInPdBool (n7W i) && isNotInPdBool (invWord (n7W i)))

section
set_option maxRecDepth 4096
private theorem checkN7Words_ok : checkN7Words = true := rfl
private theorem n7_u3_ne_u1 : n7U 3 ≠ n7U 1 := by decide
private theorem n7_v4_eq_v1 : n7V 4 = n7V 1 := rfl
private theorem n7_w0 : n7U 0 ++ n7V 0 = n7W 0 := rfl
private theorem n7_w1 : n7U 1 ++ n7V 1 = n7W 1 := rfl
private theorem n7_w2 : n7U 2 ++ n7V 2 = n7W 2 := rfl
private theorem n7_w3 : n7U 3 ++ n7V 3 = n7W 3 := rfl
private theorem n7_w4 : n7U 4 ++ n7V 4 = n7W 4 := rfl
private theorem n7_b01 : n7U 0 ++ n7V 1 = invWord (n7W 2) := rfl
private theorem n7_b12 : n7U 1 ++ n7V 2 = invWord (n7W 0) := rfl
private theorem n7_b32 : n7U 3 ++ n7V 2 = invWord (n7W 5) := rfl
private theorem n7_b43 : n7U 4 ++ n7V 3 = invWord (n7W 6) := rfl
private theorem n7_pw_vals :
    parikhSum parikhWtN7 (n7W 0) = -1 ∧ parikhSum parikhWtN7 (n7W 1) = -2 ∧
    parikhSum parikhWtN7 (n7W 2) = 2  ∧ parikhSum parikhWtN7 (n7W 3) = 2  ∧
    parikhSum parikhWtN7 (n7W 4) = -4 ∧ parikhSum parikhWtN7 (n7W 5) = 2  ∧
    parikhSum parikhWtN7 (n7W 6) = -3 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem n7_bw_vals :
    checkAllFin 7 (fun i => parikhSum parikhWtN7 (invWord (n7W i)) == 0) = true := rfl
end

/-- `[机证]` FIRST REAL CLOSED-UTLC INVOLUTION-SYMMETRIC TRIANGLE-FREE `C_5` SEPARATION (Witness A):
    On the 32-cell closed UTLC term `utNestLK4D5E1` (FIFO step 1464, 0 diffs vs exact RationalNet),
    its 9-word-origin Type-IIB `C_5` (`u 3 ≠ u 1, v 4 = v 1`) closes under `w ↦ w⁻¹` to the
    14-word involution-symmetric promise `(W_N7_sym, B_N7_sym)` (`B w ↔ W (invWord w)`) satisfying:
      1. 100% `P_d` soundness of all 7 positive + 7 negative words,
      2. Exact `r_K(W_N7_sym; B_N7_sym) = 2` over EVERY `[OrderedFieldK K]` (explicit 7-letter 2D Parikh WFA),
      3. UNCONDITIONAL TRIANGLE-FREENESS AT ALL SPLITS (zero `K_3` anywhere in the involution closure!),
      4. Strict separation `r_K = 2 < 3 <= r_+` and `3 <= r_NFA` over EVERY `[OrderedFieldK K]`! -/
theorem theorem_nestLK4D5E1_involution_symmetric_C5_separation (K : Type) [OrderedFieldK K] :
    utNestLK4D5E1.isClosed 0 = true ∧
    (n7U 3 ≠ n7U 1 ∧ n7V 4 = n7V 1) ∧
    (∀ w, B_N7_sym w ↔ W_N7_sym (invWord w)) ∧
    (∀ w, W_N7_sym w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_N7_sym w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ rep : LinearRep K 1, ¬ SignedPromiseCertifies rep W_N7_sym B_N7_sym) ∧
    SignedPromiseCertifies (parikhRep2Gen K parikhWtN7) W_N7_sym B_N7_sym ∧
    (∀ u3 v3 : Fin 3 → Word, ¬ ((∀ i, W_N7_sym (u3 i ++ v3 i)) ∧ (∀ i j, i.val < j.val → B_N7_sym (u3 i ++ v3 j)))) ∧
    (∀ nn : NonNegLinearRep K 2, ¬ NonNegPromiseCertifies nn W_N7_sym B_N7_sym) ∧
    (∀ A : PromiseSafeNFA 2, ¬ NFAPromiseCertifies A W_N7_sym B_N7_sym) := by
  have hrow := checkAllFin_true checkN7Words_ok
  have hparikh : SignedPromiseCertifies (parikhRep2Gen K parikhWtN7) W_N7_sym B_N7_sym := by
    constructor
    · rintro w ⟨⟨i, hi⟩, rfl⟩
      rw [parikhRep2Gen_eval]
      have h7 : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by omega
      rcases h7 with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · change OrderedFieldK.intCast K (parikhSum parikhWtN7 (n7W 0)) ≠ FieldK.zero
        rw [n7_pw_vals.1]; exact OrderedFieldK.intCast_ne_zero_of_ne_zero (by decide)
      · change OrderedFieldK.intCast K (parikhSum parikhWtN7 (n7W 1)) ≠ FieldK.zero
        rw [n7_pw_vals.2.1]; exact OrderedFieldK.intCast_ne_zero_of_ne_zero (by decide)
      · change OrderedFieldK.intCast K (parikhSum parikhWtN7 (n7W 2)) ≠ FieldK.zero
        rw [n7_pw_vals.2.2.1]; exact OrderedFieldK.intCast_ne_zero_of_ne_zero (by decide)
      · change OrderedFieldK.intCast K (parikhSum parikhWtN7 (n7W 3)) ≠ FieldK.zero
        rw [n7_pw_vals.2.2.2.1]; exact OrderedFieldK.intCast_ne_zero_of_ne_zero (by decide)
      · change OrderedFieldK.intCast K (parikhSum parikhWtN7 (n7W 4)) ≠ FieldK.zero
        rw [n7_pw_vals.2.2.2.2.1]; exact OrderedFieldK.intCast_ne_zero_of_ne_zero (by decide)
      · change OrderedFieldK.intCast K (parikhSum parikhWtN7 (n7W 5)) ≠ FieldK.zero
        rw [n7_pw_vals.2.2.2.2.2.1]; exact OrderedFieldK.intCast_ne_zero_of_ne_zero (by decide)
      · change OrderedFieldK.intCast K (parikhSum parikhWtN7 (n7W 6)) ≠ FieldK.zero
        rw [n7_pw_vals.2.2.2.2.2.2]; exact OrderedFieldK.intCast_ne_zero_of_ne_zero (by decide)
    · rintro w ⟨i, rfl⟩
      rw [parikhRep2Gen_eval]
      have hb0 : parikhSum parikhWtN7 (invWord (n7W i)) = 0 := beq_iff_eq.mp (checkAllFin_true n7_bw_vals i)
      rw [hb0]; rfl
  have hc5 := theorem_c5_nonneg_and_nfa_ge_3 K W_N7_sym B_N7_sym n7U n7V
    (fun ⟨i, hi⟩ => by
      have h5 : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
      rcases h5 with rfl|rfl|rfl|rfl|rfl
      · exact ⟨0, n7_w0⟩
      · exact ⟨1, n7_w1⟩
      · exact ⟨2, n7_w2⟩
      · exact ⟨3, n7_w3⟩
      · exact ⟨4, n7_w4⟩)
    (Or.inl ⟨2, n7_b01⟩)
    (Or.inl ⟨0, n7_b12⟩)
    (Or.inr ⟨5, n7_b32⟩)
    (Or.inr ⟨6, n7_b43⟩)
    (Or.inr ⟨2, by rw [n7_v4_eq_v1]; exact n7_b01⟩)
  refine ⟨utNestLK4D5E1_isClosed, ⟨n7_u3_ne_u1, n7_v4_eq_v1⟩, N7_sym_inv_iff, ?_, ?_, ?_,
    hparikh, triangle_free_of_rank2 K W_N7_sym B_N7_sym _ hparikh, hc5.1, hc5.2⟩
  · rintro w ⟨i, rfl⟩
    have hi := hrow i; simp only [Bool.and_eq_true] at hi
    exact ⟨validWord_of_bool hi.1.1, inPd_of_isInPdBool hi.1.2⟩
  · rintro w ⟨i, rfl⟩
    have hi := hrow i; simp only [Bool.and_eq_true] at hi
    exact ⟨invWord_valid (validWord_of_bool hi.1.1), not_inPd_of_isNotInPdBool hi.2⟩
  · intro rep
    let u2 : Fin 2 → Word | ⟨0, _⟩ => n7U 0 | ⟨1, _⟩ => n7U 1
    let v2 : Fin 2 → Word | ⟨0, _⟩ => n7V 0 | ⟨1, _⟩ => n7V 1
    exact (theorem_triangular_Km_rank_ge_m K 2 W_N7_sym B_N7_sym u2 v2
      (fun ⟨i, hi⟩ => by have h2 : i=0∨i=1 := (by omega); rcases h2 with rfl|rfl; exact ⟨0, n7_w0⟩; exact ⟨1, n7_w1⟩)
      (fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
        dsimp only at hij
        have hi0 : i = 0 := by omega
        have hj1 : j = 1 := by omega
        subst hi0; subst hj1; exact ⟨2, n7_b01⟩)).1 1 (by decide) rep

-- 5A-2: Pure-kernel certification of ZERO-CHURCH-NUMERAL 28-cell `utMut9_MixL3R4_Dkeep1` FIFO step 466!
def W_M7_sym (w : Word) : Prop := ∃ i : Fin 7, w = m7W i
def B_M7_sym (w : Word) : Prop := ∃ i : Fin 7, w = invWord (m7W i)

theorem M7_sym_inv_iff (w : Word) : B_M7_sym w ↔ W_M7_sym (invWord w) := by
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i, invWord_invWord _⟩
  · rintro ⟨i, h⟩; exact ⟨i, by rw [← invWord_invWord w, h]⟩

def parikhWtM7 : SignedLetter → Int
  | .neg 71 => -9
  | .neg 63 => -9
  | .neg 61 => -3
  | .neg 60 => 6
  | .neg 56 => -7
  | .neg 53 => -3
  | .neg 44 => -11
  | .neg 1 => 1
  | _ => 0

private def checkM7Words : Bool :=
  checkAllFin 7 (fun i =>
    validWordBool (m7W i) && isInPdBool (m7W i) && isNotInPdBool (invWord (m7W i)))

section
set_option maxRecDepth 8192
private theorem checkM7Words_ok : checkM7Words = true := rfl
private theorem m7_u3_ne_u1 : m7U 3 ≠ m7U 1 := by decide
private theorem m7_v4_eq_v1 : m7V 4 = m7V 1 := rfl
private theorem m7_w0 : m7U 0 ++ m7V 0 = m7W 0 := rfl
private theorem m7_w1 : m7U 1 ++ m7V 1 = m7W 1 := rfl
private theorem m7_w2 : m7U 2 ++ m7V 2 = m7W 2 := rfl
private theorem m7_w3 : m7U 3 ++ m7V 3 = m7W 3 := rfl
private theorem m7_w4 : m7U 4 ++ m7V 4 = m7W 4 := rfl
private theorem m7_b01 : m7U 0 ++ m7V 1 = invWord (m7W 3) := rfl
private theorem m7_b12 : m7U 1 ++ m7V 2 = invWord (m7W 5) := rfl
private theorem m7_b32 : m7U 3 ++ m7V 2 = invWord (m7W 6) := rfl
private theorem m7_b43 : m7U 4 ++ m7V 3 = invWord (m7W 0) := rfl
private theorem m7_pw_vals :
    parikhSum parikhWtM7 (m7W 0) = 1  ∧ parikhSum parikhWtM7 (m7W 1) = -6 ∧
    parikhSum parikhWtM7 (m7W 2) = 5  ∧ parikhSum parikhWtM7 (m7W 3) = -3 ∧
    parikhSum parikhWtM7 (m7W 4) = -3 ∧ parikhSum parikhWtM7 (m7W 5) = 5  ∧
    parikhSum parikhWtM7 (m7W 6) = 4 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem m7_bw_vals :
    checkAllFin 7 (fun i => parikhSum parikhWtM7 (invWord (m7W i)) == 0) = true := rfl
end

/-- `[机证]` SECOND INDEPENDENT REAL CLOSED-UTLC INVOLUTION-SYMMETRIC TRIANGLE-FREE `C_5` (Witness B, ZERO Church Numerals!):
    On the 28-cell zero-Church-numeral closed UTLC term `utMut9_MixL3R4_Dkeep1` (FIFO step 466,
    0 diffs vs exact RationalNet), its 9-word-origin Type-IIB `C_5` (`u 3 ≠ u 1, v 4 = v 1`)
    closes under `w ↦ w⁻¹` to `(W_M7_sym, B_M7_sym)` with 100% `P_d` soundness, 100% triangle-freeness
    at ALL splits, and exact `r_K = 2 < 3 <= r_+ = r_NFA` via an explicit 8-letter 2D Parikh WFA! -/
theorem theorem_mut9_zeroChurch_involution_symmetric_C5_separation (K : Type) [OrderedFieldK K] :
    utMut9_MixL3R4_Dkeep1.isClosed 0 = true ∧
    (m7U 3 ≠ m7U 1 ∧ m7V 4 = m7V 1) ∧
    (∀ w, B_M7_sym w ↔ W_M7_sym (invWord w)) ∧
    (∀ w, W_M7_sym w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_M7_sym w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ rep : LinearRep K 1, ¬ SignedPromiseCertifies rep W_M7_sym B_M7_sym) ∧
    SignedPromiseCertifies (parikhRep2Gen K parikhWtM7) W_M7_sym B_M7_sym ∧
    (∀ u3 v3 : Fin 3 → Word, ¬ ((∀ i, W_M7_sym (u3 i ++ v3 i)) ∧ (∀ i j, i.val < j.val → B_M7_sym (u3 i ++ v3 j)))) ∧
    (∀ nn : NonNegLinearRep K 2, ¬ NonNegPromiseCertifies nn W_M7_sym B_M7_sym) ∧
    (∀ A : PromiseSafeNFA 2, ¬ NFAPromiseCertifies A W_M7_sym B_M7_sym) := by
  have hrow := checkAllFin_true checkM7Words_ok
  have hparikh : SignedPromiseCertifies (parikhRep2Gen K parikhWtM7) W_M7_sym B_M7_sym := by
    constructor
    · rintro w ⟨⟨i, hi⟩, rfl⟩
      rw [parikhRep2Gen_eval]
      have h7 : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by omega
      rcases h7 with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · change OrderedFieldK.intCast K (parikhSum parikhWtM7 (m7W 0)) ≠ FieldK.zero
        rw [m7_pw_vals.1]; exact OrderedFieldK.intCast_ne_zero_of_ne_zero (by decide)
      · change OrderedFieldK.intCast K (parikhSum parikhWtM7 (m7W 1)) ≠ FieldK.zero
        rw [m7_pw_vals.2.1]; exact OrderedFieldK.intCast_ne_zero_of_ne_zero (by decide)
      · change OrderedFieldK.intCast K (parikhSum parikhWtM7 (m7W 2)) ≠ FieldK.zero
        rw [m7_pw_vals.2.2.1]; exact OrderedFieldK.intCast_ne_zero_of_ne_zero (by decide)
      · change OrderedFieldK.intCast K (parikhSum parikhWtM7 (m7W 3)) ≠ FieldK.zero
        rw [m7_pw_vals.2.2.2.1]; exact OrderedFieldK.intCast_ne_zero_of_ne_zero (by decide)
      · change OrderedFieldK.intCast K (parikhSum parikhWtM7 (m7W 4)) ≠ FieldK.zero
        rw [m7_pw_vals.2.2.2.2.1]; exact OrderedFieldK.intCast_ne_zero_of_ne_zero (by decide)
      · change OrderedFieldK.intCast K (parikhSum parikhWtM7 (m7W 5)) ≠ FieldK.zero
        rw [m7_pw_vals.2.2.2.2.2.1]; exact OrderedFieldK.intCast_ne_zero_of_ne_zero (by decide)
      · change OrderedFieldK.intCast K (parikhSum parikhWtM7 (m7W 6)) ≠ FieldK.zero
        rw [m7_pw_vals.2.2.2.2.2.2]; exact OrderedFieldK.intCast_ne_zero_of_ne_zero (by decide)
    · rintro w ⟨i, rfl⟩
      rw [parikhRep2Gen_eval]
      have hb0 : parikhSum parikhWtM7 (invWord (m7W i)) = 0 := beq_iff_eq.mp (checkAllFin_true m7_bw_vals i)
      rw [hb0]; rfl
  have hc5 := theorem_c5_nonneg_and_nfa_ge_3 K W_M7_sym B_M7_sym m7U m7V
    (fun ⟨i, hi⟩ => by
      have h5 : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
      rcases h5 with rfl|rfl|rfl|rfl|rfl
      · exact ⟨0, m7_w0⟩
      · exact ⟨1, m7_w1⟩
      · exact ⟨2, m7_w2⟩
      · exact ⟨3, m7_w3⟩
      · exact ⟨4, m7_w4⟩)
    (Or.inl ⟨3, m7_b01⟩)
    (Or.inl ⟨5, m7_b12⟩)
    (Or.inr ⟨6, m7_b32⟩)
    (Or.inr ⟨0, m7_b43⟩)
    (Or.inr ⟨3, by rw [m7_v4_eq_v1]; exact m7_b01⟩)
  refine ⟨utMut9_isClosed, ⟨m7_u3_ne_u1, m7_v4_eq_v1⟩, M7_sym_inv_iff, ?_, ?_, ?_,
    hparikh, triangle_free_of_rank2 K W_M7_sym B_M7_sym _ hparikh, hc5.1, hc5.2⟩
  · rintro w ⟨i, rfl⟩
    have hi := hrow i; simp only [Bool.and_eq_true] at hi
    exact ⟨validWord_of_bool hi.1.1, inPd_of_isInPdBool hi.1.2⟩
  · rintro w ⟨i, rfl⟩
    have hi := hrow i; simp only [Bool.and_eq_true] at hi
    exact ⟨invWord_valid (validWord_of_bool hi.1.1), not_inPd_of_isNotInPdBool hi.2⟩
  · intro rep
    let u2 : Fin 2 → Word | ⟨0, _⟩ => m7U 0 | ⟨1, _⟩ => m7U 1
    let v2 : Fin 2 → Word | ⟨0, _⟩ => m7V 0 | ⟨1, _⟩ => m7V 1
    exact (theorem_triangular_Km_rank_ge_m K 2 W_M7_sym B_M7_sym u2 v2
      (fun ⟨i, hi⟩ => by have h2 : i=0∨i=1 := (by omega); rcases h2 with rfl|rfl; exact ⟨0, m7_w0⟩; exact ⟨1, m7_w1⟩)
      (fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
        dsimp only at hij
        have hi0 : i = 0 := by omega
        have hj1 : j = 1 := by omega
        subst hi0; subst hj1; exact ⟨3, m7_b01⟩)).1 1 (by decide) rep

-- 5B: 7-Vertex, 12-Edge, `K_4`-Free 4-Critical Graph `H_7` (Global Unfiltered FIFO Step-1464 `omega = 3 < 4 = chi`!)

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

theorem h7_k4_free (a b c d : Fin 7)
    (hab : H7Edge a b) (hac : H7Edge a c) (had : H7Edge a d)
    (hbc : H7Edge b c) (hbd : H7Edge b d) (hcd : H7Edge c d) : False := by
  have h1 : ∀ x y : Fin 7, H7Edge x y → H7EdgeBool x y = true := by
    intro x y h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  have hno : ∀ x y z w : Fin 7,
      (H7EdgeBool x y && H7EdgeBool x z && H7EdgeBool x w &&
       H7EdgeBool y z && H7EdgeBool y w && H7EdgeBool z w) = false := by decide
  have hall := hno a b c d
  rw [h1 a b hab, h1 a c hac, h1 a d had, h1 b c hbc, h1 b d hbd, h1 c d hcd] at hall
  cases hall

/-- `[机证]` UNIVERSAL `H_7` 4-CHROMATIC RANK LOWER BOUND:
    ANY promise `(W, B)` containing an embedding of the 7-vertex, 12-edge, `K_4`-free
    4-critical graph `H_7` satisfies `r_+(W; B) >= 4` and `r_NFA(W; B) >= 4` over EVERY `[OrderedFieldK K]`! -/
theorem theorem_H7_4critical_nonneg_and_nfa_ge_4 (K : Type) [OrderedFieldK K]
    (W B : Word → Prop) (u v : Fin 7 → Word)
    (hdiag : ∀ i : Fin 7, W (u i ++ v i))
    (hedge : ∀ i j : Fin 7, H7Edge i j → B (u i ++ v j)) :
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B) := by
  have hnn : ∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B := by
    intro r hr nn hcert
    rcases theorem_nonneg_promise_ge_chromatic K nn W B u v H7Edge hcert hdiag hedge with ⟨c, hc⟩
    exact h7_not_3_colorable (fun i => ⟨(c i).val, by have := (c i).isLt; omega⟩)
      (fun i j hij heq => hc i j hij (Fin.ext (by simpa using congrArg Fin.val heq)))
  exact ⟨hnn, fun r hr A hA => hnn r hr (nfaToNonNeg K A) (theorem_nfa_compiles_to_nonneg K A W B hA)⟩

def vec3 {α : Type} (a b c : α) : Fin 3 → α
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c

theorem FieldK.dot3_eq {K : Type} [FieldK K] (u v : Fin 3 → K) :
    FieldK.dot u v = FieldK.add (FieldK.mul (u 0) (v 0))
      (FieldK.add (FieldK.mul (u 1) (v 1)) (FieldK.mul (u 2) (v 2))) := by
  change FieldK.add (FieldK.mul (u 0) (v 0))
    (FieldK.add (FieldK.mul (u 1) (v 1))
      (FieldK.add (FieldK.mul (u 2) (v 2)) FieldK.zero)) = _
  rw [FieldK.add_zero]

def h7Row3 (K : Type) [FieldK K] : Fin 7 → Fin 3 → K
  | ⟨0,_⟩ => vec3 FieldK.one FieldK.zero FieldK.zero
  | ⟨1,_⟩ => vec3 FieldK.zero FieldK.zero FieldK.one
  | ⟨2,_⟩ => vec3 FieldK.zero FieldK.one FieldK.zero
  | ⟨3,_⟩ => vec3 FieldK.one FieldK.zero FieldK.zero
  | ⟨4,_⟩ => vec3 FieldK.zero FieldK.one (FieldK.neg FieldK.one)
  | ⟨5,_⟩ => vec3 FieldK.zero FieldK.one FieldK.zero
  | ⟨6,_⟩ => vec3 FieldK.zero FieldK.zero FieldK.one

def h7Col3 (K : Type) [FieldK K] : Fin 7 → Fin 3 → K
  | ⟨0,_⟩ => vec3 FieldK.one FieldK.zero FieldK.zero
  | ⟨1,_⟩ => vec3 FieldK.zero FieldK.one FieldK.one
  | ⟨2,_⟩ => vec3 FieldK.zero FieldK.one FieldK.zero
  | ⟨3,_⟩ => vec3 FieldK.one FieldK.zero FieldK.zero
  | ⟨4,_⟩ => vec3 FieldK.zero FieldK.one FieldK.zero
  | ⟨5,_⟩ => vec3 FieldK.zero FieldK.one FieldK.one
  | ⟨6,_⟩ => vec3 FieldK.zero FieldK.zero FieldK.one

/-- `[机证]` ABSTRACT `H_7` SIGNED-RANK-3 vs NONNEG-RANK-4 SEPARATION:
    The 7-vertex, 12-edge, `K_4`-free 4-critical graph `H_7` has exact signed bilinear rank 3
    over EVERY field `K` (`[FieldK K]`, arbitrary characteristic!), while forbidding EVERY
    3-coloring (`chi(H_7) = 4`) and every 3-state NFA / 3D nonnegative representation! -/
theorem theorem_H7_abstract_signed_rank_3_vs_nonneg_4 :
    (∀ a b c d : Fin 7, H7Edge a b → H7Edge a c → H7Edge a d → H7Edge b c → H7Edge b d → H7Edge c d → False) ∧
    (∀ c : Fin 7 → Fin 3, (∀ i j, H7Edge i j → c i ≠ c j) → False) ∧
    (∀ (K : Type) [FieldK K],
      (∀ i : Fin 7, FieldK.dot (h7Row3 K i) (h7Col3 K i) = FieldK.one) ∧
      (∀ i j : Fin 7, H7Edge i j → FieldK.dot (h7Row3 K i) (h7Col3 K j) = FieldK.zero)) := by
  refine ⟨h7_k4_free, h7_not_3_colorable, fun K _ => ⟨?_, ?_⟩⟩
  · intro ⟨i, hi⟩
    have h7 : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by omega
    rcases h7 with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [h7Row3, h7Col3, FieldK.dot3_eq, vec3, FieldK.mul_zero,
            FieldK.mul_one, FieldK.zero_add, FieldK.add_zero]
  · intro i j he
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [h7Row3, h7Col3, FieldK.dot3_eq, vec3, FieldK.mul_zero,
            FieldK.mul_one, FieldK.zero_add, FieldK.add_neg]

def W_H7_Nest1464 (w : Word) : Prop := ∃ i : Fin 7, w = h7U i ++ h7V i
def B_H7_Nest1464 (w : Word) : Prop := ∃ i j : Fin 7, H7Edge i j ∧ w = h7U i ++ h7V j

private def checkH7NestWords : Bool :=
  checkAllFin 7 (fun i =>
    validWordBool (h7U i ++ h7V i) && isInPdBool (h7U i ++ h7V i) &&
    checkAllFin 7 (fun j =>
      if H7EdgeBool i j then validWordBool (h7U i ++ h7V j) && isNotInPdBool (h7U i ++ h7V j)
      else true))

section
set_option maxRecDepth 8192
private theorem checkH7NestWords_ok : checkH7NestWords = true := rfl
end

/-- `[机证]` REAL CLOSED-UTLC GLOBAL UNFILTERED FIFO STEP-1464 `H_7` CERTIFICATION (`chi >= 4, r_+ >= 4, r_NFA >= 4`!):
    Pure-kernel certifies ALL 7 positive words (`∈ P_d^+`) and ALL 12 directed conflict edges (`∉ P_d`)
    of the 4-critical `K_4`-free graph `H_7` embedded inside the unfiltered FIFO step-1464 trace
    of `utNestLK4D5E1` (where exact empirical `omega = 3 < 4 = chi` with 0 diffs vs RationalNet!).
    Hence EVERY superset promise `(W, B)` containing `(W_H7_Nest1464, B_H7_Nest1464)` — in particular,
    the FULL unfiltered FIFO step-1464 trace `(W_reach(1464), B_reach(1464))` — satisfies
    `r_+(W; B) >= 4` and `r_NFA(W; B) >= 4` over EVERY `[OrderedFieldK K]`! -/
theorem theorem_nestLK4D5E1_step1464_H7_chi_ge_4_and_rplus_ge_4 (K : Type) [OrderedFieldK K] :
    utNestLK4D5E1.isClosed 0 = true ∧
    (∀ w, W_H7_Nest1464 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_H7_Nest1464 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ (W B : Word → Prop),
      (∀ w, W_H7_Nest1464 w → W w) → (∀ w, B_H7_Nest1464 w → B w) →
      (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
      (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B)) := by
  have hrow := checkAllFin_true checkH7NestWords_ok
  have hEb : ∀ i j : Fin 7, H7Edge i j → H7EdgeBool i j = true := by
    intro i j h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  refine ⟨utNestLK4D5E1_isClosed, ?_, ?_, ?_⟩
  · rintro w ⟨i, rfl⟩
    have hi := hrow i; simp only [Bool.and_eq_true] at hi
    exact ⟨validWord_of_bool hi.1.1, inPd_of_isInPdBool hi.1.2⟩
  · rintro w ⟨i, j, he, rfl⟩
    have hi := hrow i; simp only [Bool.and_eq_true] at hi
    have hj := checkAllFin_true hi.2 j
    rw [hEb i j he] at hj
    simp only [ite_true, Bool.and_eq_true] at hj
    exact ⟨validWord_of_bool hj.1, not_inPd_of_isNotInPdBool hj.2⟩
  · intro W B hW hB
    exact theorem_H7_4critical_nonneg_and_nfa_ge_4 K W B h7U h7V
      (fun i => hW _ ⟨i, rfl⟩) (fun i j he => hB _ ⟨i, j, he, rfl⟩)

-- ============================================================================
-- SECTION 6: UNIFIED SPRINT 51E MASTER THEOREM
-- ============================================================================

/-- `[机证]` SPRINT 51E MASTER THEOREM:
    1. Complete 8-word vs 9-word vs 10-word Involution-Closure `C_5` Survival over `P_d`:
       all four non-8-word patterns (9-word Type-IIA, 9-word Type-IIB, 10-word Type-II, 10-word Type-I)
       stay 100% triangle-free under full involution closure with exact `r_K = 2 < 3 = r_+ = r_NFA`.
    2. Universal all-`k` (`k >= 1`) Involution-Symmetric Induced `Join^k C_5` over `P_d`
       with exact `r_K = 2*k < 3*k = r_+ = r_NFA` (all intra-block non-edges genuinely absent!).
    3. Real closed-UTLC involution-symmetric triangle-free `C_5` separations (`r_K = 2 < 3 <= r_+ = r_NFA`)
       on BOTH 32-cell `utNestLK4D5E1` (step 1464) AND 28-cell zero-Church `utMut9_MixL3R4_Dkeep1` (step 466).
    4. Real closed-UTLC `H_7` 4-critical embedding inside unfiltered FIFO step 1464 of `utNestLK4D5E1`
       forcing `r_+ >= 4` and `r_NFA >= 4` (strictly above empirical `omega = 3`)! -/
theorem track51e_master (K : Type) [OrderedFieldK K] :
    (∀ k : Nat, 1 ≤ k →
      (∀ w, B_joinSym k w ↔ W_joinSym k (invWord w)) ∧
      (∀ i j : Fin (5 * k), i.val / 5 = j.val / 5 →
        ¬ C5Edge ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩ ⟨j.val % 5, Nat.mod_lt _ (by decide)⟩ →
        ¬ B_joinSym k [.pos (aTS k i), .neg (bTS k j)]) ∧
      (∀ r < 2 * k, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep (W_joinSym k) (B_joinSym k)) ∧
      SignedPromiseCertifies (pairRep K (2 * k) (rowJoinSym K k) (colJoinSym K k)) (W_joinSym k) (B_joinSym k) ∧
      (∀ r < 3 * k, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn (W_joinSym k) (B_joinSym k)) ∧
      NFAPromiseCertifies (pairNFA (3 * k) (allowRJoinSym k) (allowCJoinSym k)) (W_joinSym k) (B_joinSym k)) ∧
    (utNestLK4D5E1.isClosed 0 = true ∧
      (∀ w, B_N7_sym w ↔ W_N7_sym (invWord w)) ∧
      SignedPromiseCertifies (parikhRep2Gen K parikhWtN7) W_N7_sym B_N7_sym ∧
      (∀ nn : NonNegLinearRep K 2, ¬ NonNegPromiseCertifies nn W_N7_sym B_N7_sym)) ∧
    (utMut9_MixL3R4_Dkeep1.isClosed 0 = true ∧
      (∀ w, B_M7_sym w ↔ W_M7_sym (invWord w)) ∧
      SignedPromiseCertifies (parikhRep2Gen K parikhWtM7) W_M7_sym B_M7_sym ∧
      (∀ nn : NonNegLinearRep K 2, ¬ NonNegPromiseCertifies nn W_M7_sym B_M7_sym)) ∧
    (∀ (W B : Word → Prop),
      (∀ w, W_H7_Nest1464 w → W w) → (∀ w, B_H7_Nest1464 w → B w) →
      (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
      (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B)) := by
  have hN := theorem_nestLK4D5E1_involution_symmetric_C5_separation K
  have hM := theorem_mut9_zeroChurch_involution_symmetric_C5_separation K
  have hH := theorem_nestLK4D5E1_step1464_H7_chi_ge_4_and_rplus_ge_4 K
  refine ⟨fun k hk => ?_,
    ⟨hN.1, hN.2.2.1, hN.2.2.2.2.2.2.1, hN.2.2.2.2.2.2.2.2.1⟩,
    ⟨hM.1, hM.2.2.1, hM.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.1⟩,
    hH.2.2.2⟩
  have hJ := theorem_all_k_involution_symmetric_induced_join_c5 k hk
  exact ⟨hJ.1, hJ.2.2.2.1, hJ.2.2.2.2.1 K, hJ.2.2.2.2.2.1 K, hJ.2.2.2.2.2.2.1 K, hJ.2.2.2.2.2.2.2.2.1⟩

end Track51E

