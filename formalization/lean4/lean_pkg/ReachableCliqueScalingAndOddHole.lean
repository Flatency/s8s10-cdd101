/-
  Track 48E:
    Part 1 — Universal Parametric Triangular K_m Rank Lower Bound (m ≤ r_K ≤ r_+ = r_NFA)
             & Certified Reachable Closed-UTLC Clique Scaling Ladder (K_4, K_5, K_6, K_7):
               * Exact timestamped stack semantics, bijection, strict monotonicity, and
                 interval duality `inPd (u ++ v) ↔ eval(v⁻¹, [0]) ≤ eval(u, [0])`.
               * General arbitrary-field Schur-complement linear algebra proof: for EVERY
                 field `K` and EVERY `m : Nat`, a triangular `K_m` defeats every `LinearRep K r`,
                 every `NonNegLinearRep K r`, and every `PromiseSafeNFA r` with `r < m`!
               * Parametric `P_d` `K_m → ∞` witness family AND pure-kernel certified concrete
                 reachable closed-UTLC witnesses from `T_swap(d) = driver_R(d) B_3`:
                   - `K_4` (`T_swap(6)`, 32 cells, halted at step 911, 0 diffs vs RationalNet),
                   - `K_5` (`T_swap(8)`, 36 cells, halted at step 2877, 0 diffs vs RationalNet),
                   - `K_6` (`T_swap(10)`, 40 cells, halted at step 9859),
                   - `K_7` (`T_swap(12)`, 44 cells, step 18000).

    Part 2 — Reachable C_5 Odd-Hole Orientation Dichotomy & FIRST Real Closed-UTLC
             Strict Separation `r_K(W_5; B_5) = 2 < 3 = r_+(W_5; B_5) = r_NFA(W_5; B_5)`:
               * Universal odd-cycle `C_5` lower bound: `r_+ ≥ 3` and `r_NFA ≥ 3` over EVERY
                 ordered field `K`.
               * Exact minimal missing-chord obstruction for induced odd holes inside `P_d`.
               * Complete `C_5` Orientation Dichotomy:
                   - Type-III (2 sources, 2 sinks: `0→1→2←3→4←0`) forces `r_K ≥ 3` over EVERY
                     field `K` even without a `K_3`, certified on the Step-794 reachable witness
                     of 24-cell `t_c5` (0 diffs vs RationalNet).
                   - Type-I (`0→1→2→3→4, 0→4`) and Type-II (`0→1→2, 0→4→3→2`) possess rank-2
                     signed factorizations in `K^2`.
               * CROWN JEWEL — Certified Step-873 reachable Type-II `C_5` promise `(W_5, B_5)`
                 of 28-cell closed UTLC `nest_L_k3_d4 = driver_L(4) B_3` (0 diffs vs RationalNet):
                   - Exact 3-letter 2D signed Parikh WFA `LinearRep K 2` certifies `(W_5, B_5)`
                     (`r_K = 2` over every ordered field `K`),
                   - `C_5` obstruction + explicit 3-state `PromiseSafeNFA 3` + compiled
                     `NonNegLinearRep K 3` prove `r_+ = r_NFA = 3`,
                   - Establishing `r_K(W_5; B_5) = 2 < 3 = r_+(W_5; B_5) = r_NFA(W_5; B_5)`!

  Standalone Init-only Lean 4.24.0 formalization (zero extra dependencies, zero placeholders).
-/

namespace Track48E

-- ============================================================================
-- SECTION 1: EXACT TIMESTAMPED STACK SEMANTICS & INTERVAL DUALITY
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

theorem stepLetter_mono {a : SignedLetter} (ha : a.valid) {s1 s2 : Stack}
    (hv1 : ValidStack s1) (hv2 : ValidStack s2) (hle : ptLe s1 s2) :
    ptLe (stepLetter a s1) (stepLetter a s2) := by
  rcases hle with rfl | hlt
  · exact Or.inl rfl
  · cases a with
    | pos e => exact Or.inr (atomPos_strictMono ha hv1 hv2 hlt)
    | neg e => exact Or.inr (atomNeg_strictMono ha hv1 hv2 hlt)

theorem evalWord_valid {w : Word} (hw : ValidWord w) :
    ∀ {s : Stack}, ValidStack s → ValidStack (evalWord w s) := by
  induction w with
  | nil => intro s hs; exact hs
  | cons a rest ih =>
    intro s hs
    exact ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
      (stepLetter_valid (hw a (List.mem_cons_self ..)) hs)

theorem evalWord_mono {w : Word} (hw : ValidWord w) :
    ∀ {s1 s2 : Stack}, ValidStack s1 → ValidStack s2 → ptLe s1 s2 →
      ptLe (evalWord w s1) (evalWord w s2) := by
  induction w with
  | nil => intro _ _ _ _ hle; exact hle
  | cons a rest ih =>
    intro s1 s2 hv1 hv2 hle
    have ha := hw a (List.mem_cons_self ..)
    exact ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
      (stepLetter_valid ha hv1) (stepLetter_valid ha hv2)
      (stepLetter_mono ha hv1 hv2 hle)

theorem evalWord_append (u v : Word) (s : Stack) :
    evalWord (u ++ v) s = evalWord v (evalWord u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons a rest ih => exact ih (stepLetter a s)

theorem invWord_valid {w : Word} (hw : ValidWord w) : ValidWord (invWord w) := by
  intro b hb
  unfold invWord at hb
  rw [List.mem_reverse, List.mem_map] at hb
  rcases hb with ⟨a, ha, rfl⟩
  have hva := hw a ha
  cases a with
  | pos e => exact hva
  | neg e => exact hva

theorem evalWord_invWord_left {w : Word} (hw : ValidWord w) :
    ∀ {s : Stack}, ValidStack s → evalWord (invWord w) (evalWord w s) = s := by
  induction w with
  | nil => intro s _; rfl
  | cons a rest ih =>
    intro s hs
    have ha : a.valid := hw a (List.mem_cons_self ..)
    have hrest : ValidWord rest := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    have hinv : invWord (a :: rest) = invWord rest ++ [a.inv] := by simp [invWord]
    rw [hinv, evalWord_append]
    change evalWord [a.inv] (evalWord (invWord rest) (evalWord rest (stepLetter a s))) = s
    rw [ih hrest (stepLetter_valid ha hs)]
    exact stepLetter_inv_left ha hs

theorem evalWord_invWord_right {w : Word} (hw : ValidWord w) :
    ∀ {s : Stack}, ValidStack s → evalWord w (evalWord (invWord w) s) = s := by
  induction w with
  | nil => intro s _; rfl
  | cons a rest ih =>
    intro s hs
    have ha : a.valid := hw a (List.mem_cons_self ..)
    have hrest : ValidWord rest := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    have hinv : invWord (a :: rest) = invWord rest ++ [a.inv] := by simp [invWord]
    rw [hinv, evalWord_append]
    have hval1 : ValidStack (evalWord (invWord rest) s) := evalWord_valid (invWord_valid hrest) hs
    change evalWord rest (stepLetter a (stepLetter a.inv (evalWord (invWord rest) s))) = s
    rw [stepLetter_inv_right ha hval1]
    exact ih hrest hs

theorem theorem_Pd_interval_duality {u v : Word} (hu : ValidWord u) (hv : ValidWord v) :
    inPd (u ++ v) ↔ ptLe (evalWord (invWord v) [0]) (evalWord u [0]) := by
  unfold inPd inPdStack
  rw [evalWord_append]
  have hv0 : ValidStack [0] := trivial
  have hsu : ValidStack (evalWord u [0]) := evalWord_valid hu hv0
  have hsuv : ValidStack (evalWord v (evalWord u [0])) := evalWord_valid hv hsu
  have hsvi : ValidStack (evalWord (invWord v) [0]) := evalWord_valid (invWord_valid hv) hv0
  constructor
  · intro hle
    have h1 := evalWord_mono (invWord_valid hv) hv0 hsuv hle
    rwa [evalWord_invWord_left hv hsu] at h1
  · intro hle
    have h1 := evalWord_mono hv hsvi hsu hle
    rwa [evalWord_invWord_right hv hv0] at h1

-- Computable checkers with pure-kernel soundness proofs for fast `rfl` certification:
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
  unfold inPd inPdStack
  unfold isInPdBool at h
  cases he : evalWord w [0] with
  | nil => simp [he] at h
  | cons a rest =>
    cases a with
    | zero =>
      cases rest with
      | nil => exact Or.inl rfl
      | cons b bs => exact Or.inr (Or.inr ⟨rfl, trivial⟩)
    | succ k => simp [he] at h

theorem not_inPd_of_isNotInPdBool {w : Word} (h : isNotInPdBool w = true) : ¬ inPd w := by
  unfold inPd inPdStack
  unfold isNotInPdBool at h
  cases he : evalWord w [0] with
  | nil => simp [he] at h
  | cons a rest =>
    cases a with
    | zero => simp [he] at h
    | succ k => exact ptLt_not_ptLe (Or.inl (Nat.zero_lt_succ k))


-- ============================================================================
-- SECTION 2: ABSTRACT FIELD LINEAR ALGEBRA, NONNEG REPS, NFAs & UNIVERSAL K_m
-- ============================================================================

class FieldK (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  zero_ne_one : zero ≠ one
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  inv_mul_cancel : ∀ {a}, a ≠ zero → mul (inv a) a = one

namespace FieldK

variable {K : Type} [FieldK K]

theorem add_zero (a : K) : add a zero = a := by rw [add_comm, zero_add]
theorem neg_add (a : K) : add (neg a) a = zero := by rw [add_comm, add_neg]
theorem mul_one (a : K) : mul a one = a := by rw [mul_comm, one_mul]
theorem right_distrib (a b c : K) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_zero (a : K) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  have h2 := congrArg (add (neg (mul a zero))) h
  rw [← add_assoc, neg_add, zero_add, ← add_assoc, neg_add, zero_add] at h2
  exact h2

theorem zero_mul (a : K) : mul zero a = zero := by rw [mul_comm, mul_zero]

theorem mul_neg (a b : K) : mul a (neg b) = neg (mul a b) := by
  have h : add (mul a b) (mul a (neg b)) = zero := by
    rw [← left_distrib, add_neg, mul_zero]
  have h2 := congrArg (add (neg (mul a b))) h
  rw [← add_assoc, neg_add, zero_add, add_zero] at h2
  exact h2

theorem neg_mul (a b : K) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_neg (a : K) : neg (neg a) = a := by
  have h : add (neg a) (neg (neg a)) = add (neg a) a := by rw [add_neg, neg_add]
  have h2 := congrArg (add a) h
  rw [← add_assoc, add_neg, zero_add, ← add_assoc, add_neg, zero_add] at h2
  exact h2

theorem mul_inv_cancel {a : K} (ha : a ≠ zero) : mul a (inv a) = one := by
  rw [mul_comm]; exact inv_mul_cancel ha

theorem eq_neg_of_add_eq_zero {a b : K} (h : add a b = zero) : a = neg b := by
  have h2 := congrArg (fun x => add x (neg b)) h
  dsimp only at h2
  rw [add_assoc, add_neg, add_zero, zero_add] at h2
  exact h2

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

-- Pivot-splitting infrastructure for general arbitrary-dimension Schur-complement induction:
def skipFin {r : Nat} (p : Fin (r + 1)) (k : Fin r) : Fin (r + 1) :=
  if _ : k.val < p.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩

theorem sumFin_split_pivot : ∀ {r : Nat} (p : Fin (r + 1)) (f : Fin (r + 1) → K),
    sumFin (r + 1) f = add (f p) (sumFin r (fun k => f (skipFin p k)))
  | 0, ⟨0, _⟩, f => rfl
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

/-- `[机证]` Universal Arbitrary-Dimension Triangular Matrix Rank Lower Bound:
    Over EVERY field `K` and for ALL `m, r : Nat`, if `x_0..x_{m-1}, y_0..y_{m-1} ∈ K^r`
    satisfy `dot (x i) (y i) ≠ 0` and `dot (x i) (y j) = 0` for all `i < j`, then `m ≤ r`!
    Proved by 1-step Schur-complement pivot elimination on dimension `r`. -/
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

/-- 2D determinant helper for Type-III `C_5` signed rank lower bound (`r_K ≥ 3`). -/
def det2 (u v : Fin 2 → K) : K :=
  add (mul (u 0) (v 1)) (neg (mul (u 1) (v 0)))

theorem dot2_eq (u v : Fin 2 → K) :
    dot u v = add (mul (u 0) (v 0)) (mul (u 1) (v 1)) := by
  change add (mul (u 0) (v 0)) (add (mul (u 1) (v 1)) zero) = _
  rw [add_zero]

theorem det2_zero_of_common_perp {u v w : Fin 2 → K}
    (hw : w 0 ≠ zero ∨ w 1 ≠ zero)
    (huw : dot u w = zero) (hvw : dot v w = zero) : det2 u v = zero := by
  rw [dot2_eq] at huw hvw
  have h01 : mul (u 0) (w 0) = neg (mul (u 1) (w 1)) := eq_neg_of_add_eq_zero huw
  have h11 : mul (v 0) (w 0) = neg (mul (v 1) (w 1)) := eq_neg_of_add_eq_zero hvw
  have h10 : mul (u 1) (w 1) = neg (mul (u 0) (w 0)) := eq_neg_of_add_eq_zero (by rw [add_comm]; exact huw)
  have h20 : mul (v 1) (w 1) = neg (mul (v 0) (w 0)) := eq_neg_of_add_eq_zero (by rw [add_comm]; exact hvw)
  rcases hw with hw0 | hw1
  · have hmul : mul (det2 u v) (w 0) = zero := by
      unfold det2
      rw [right_distrib, neg_mul]
      have t1 : mul (mul (u 0) (v 1)) (w 0) = mul (v 1) (mul (u 0) (w 0)) := by
        rw [mul_comm (u 0), mul_assoc]
      have t2 : mul (mul (u 1) (v 0)) (w 0) = mul (u 1) (mul (v 0) (w 0)) := by
        rw [mul_assoc]
      rw [t1, t2, h01, h11, mul_neg, mul_neg, neg_neg]
      have t3 : mul (v 1) (mul (u 1) (w 1)) = mul (u 1) (mul (v 1) (w 1)) := by
        rw [← mul_assoc, mul_comm (v 1) (u 1), mul_assoc]
      rw [t3, neg_add]
    rcases mul_eq_zero_iff hmul with h | h
    · exact h
    · exact False.elim (hw0 h)
  · have hmul : mul (det2 u v) (w 1) = zero := by
      unfold det2
      rw [right_distrib, neg_mul]
      have t1 : mul (mul (u 0) (v 1)) (w 1) = mul (u 0) (mul (v 1) (w 1)) := by
        rw [mul_assoc]
      have t2 : mul (mul (u 1) (v 0)) (w 1) = mul (v 0) (mul (u 1) (w 1)) := by
        rw [mul_comm (u 1), mul_assoc]
      rw [t1, t2, h20, h10, mul_neg, mul_neg, neg_neg]
      have t3 : mul (u 0) (mul (v 0) (w 0)) = mul (v 0) (mul (u 0) (w 0)) := by
        rw [← mul_assoc, mul_comm (u 0) (v 0), mul_assoc]
      rw [t3, neg_add]
    rcases mul_eq_zero_iff hmul with h | h
    · exact h
    · exact False.elim (hw1 h)

theorem det2_trans {u v w : Fin 2 → K}
    (hv : v 0 ≠ zero ∨ v 1 ≠ zero)
    (huv : det2 u v = zero) (hvw : det2 v w = zero) : det2 u w = zero := by
  have huv' : mul (u 0) (v 1) = mul (u 1) (v 0) := by
    have h := eq_neg_of_add_eq_zero huv; rwa [neg_neg] at h
  have hvw' : mul (v 0) (w 1) = mul (v 1) (w 0) := by
    have h := eq_neg_of_add_eq_zero hvw; rwa [neg_neg] at h
  rcases hv with hv0 | hv1
  · have hmul : mul (det2 u w) (v 0) = zero := by
      unfold det2
      rw [right_distrib, neg_mul]
      have t1 : mul (mul (u 0) (w 1)) (v 0) = mul (u 0) (mul (v 0) (w 1)) := by
        rw [mul_assoc, mul_comm (w 1) (v 0)]
      have t2 : mul (mul (u 1) (w 0)) (v 0) = mul (w 0) (mul (u 1) (v 0)) := by
        rw [mul_comm (u 1), mul_assoc]
      rw [t1, t2, hvw', ← huv']
      have t3 : mul (u 0) (mul (v 1) (w 0)) = mul (w 0) (mul (u 0) (v 1)) := by
        rw [mul_comm (w 0), mul_assoc, mul_comm (v 1) (w 0)]
      rw [t3, add_neg]
    rcases mul_eq_zero_iff hmul with h | h
    · exact h
    · exact False.elim (hv0 h)
  · have hmul : mul (det2 u w) (v 1) = zero := by
      unfold det2
      rw [right_distrib, neg_mul]
      have t1 : mul (mul (u 0) (w 1)) (v 1) = mul (w 1) (mul (u 0) (v 1)) := by
        rw [mul_comm (u 0), mul_assoc]
      have t2 : mul (mul (u 1) (w 0)) (v 1) = mul (u 1) (mul (v 1) (w 0)) := by
        rw [mul_assoc, mul_comm (w 0) (v 1)]
      rw [t1, t2, huv', ← hvw']
      have t3 : mul (w 1) (mul (u 1) (v 0)) = mul (u 1) (mul (v 0) (w 1)) := by
        rw [mul_comm (w 1), mul_assoc, mul_comm (v 0) (w 1)]
      rw [t3, add_neg]
    rcases mul_eq_zero_iff hmul with h | h
    · exact h
    · exact False.elim (hv1 h)

theorem dot_zero_of_det2_zero {u v w : Fin 2 → K}
    (hu : u 0 ≠ zero ∨ u 1 ≠ zero)
    (huv : det2 u v = zero) (huw : dot u w = zero) : dot v w = zero := by
  rw [dot2_eq] at huw ⊢
  have huv' : mul (u 0) (v 1) = mul (u 1) (v 0) := by
    have h := eq_neg_of_add_eq_zero huv; rwa [neg_neg] at h
  have hu01 : mul (u 0) (w 0) = neg (mul (u 1) (w 1)) := eq_neg_of_add_eq_zero huw
  have hu10 : mul (u 1) (w 1) = neg (mul (u 0) (w 0)) := eq_neg_of_add_eq_zero (by rw [add_comm]; exact huw)
  rcases hu with hu0 | hu1
  · have hmul : mul (add (mul (v 0) (w 0)) (mul (v 1) (w 1))) (u 0) = zero := by
      rw [right_distrib]
      have t1 : mul (mul (v 0) (w 0)) (u 0) = mul (v 0) (mul (u 0) (w 0)) := by
        rw [mul_assoc, mul_comm (w 0) (u 0)]
      have t2 : mul (mul (v 1) (w 1)) (u 0) = mul (w 1) (mul (u 0) (v 1)) := by
        rw [mul_comm (v 1), mul_assoc, mul_comm (v 1) (u 0)]
      rw [t1, t2, hu01, huv', mul_neg]
      have t3 : mul (v 0) (mul (u 1) (w 1)) = mul (w 1) (mul (u 1) (v 0)) := by
        rw [mul_comm (v 0), mul_assoc, mul_comm (w 1), ← mul_assoc, mul_comm]
      rw [t3, neg_add]
    rcases mul_eq_zero_iff hmul with h | h
    · exact h
    · exact False.elim (hu0 h)
  · have hmul : mul (add (mul (v 0) (w 0)) (mul (v 1) (w 1))) (u 1) = zero := by
      rw [right_distrib]
      have t1 : mul (mul (v 0) (w 0)) (u 1) = mul (w 0) (mul (u 1) (v 0)) := by
        rw [mul_comm (v 0), mul_assoc, mul_comm (v 0) (u 1)]
      have t2 : mul (mul (v 1) (w 1)) (u 1) = mul (v 1) (mul (u 1) (w 1)) := by
        rw [mul_assoc, mul_comm (w 1) (u 1)]
      rw [t1, t2, ← huv', hu10, mul_neg]
      have t3 : mul (w 0) (mul (u 0) (v 1)) = mul (v 1) (mul (u 0) (w 0)) := by
        rw [mul_comm (u 0) (v 1), ← mul_assoc, mul_comm (w 0) (v 1), mul_assoc, mul_comm (w 0) (u 0)]
      rw [t3, add_neg]
    rcases mul_eq_zero_iff hmul with h | h
    · exact h
    · exact False.elim (hu1 h)

theorem vec2_nz_of_dot_nz {u v : Fin 2 → K} (h : dot u v ≠ zero) :
    (u 0 ≠ zero ∨ u 1 ≠ zero) ∧ (v 0 ≠ zero ∨ v 1 ≠ zero) := by
  rw [dot2_eq] at h
  constructor
  · by_cases h0 : u 0 = zero
    · by_cases h1 : u 1 = zero
      · exfalso; rw [h0, h1, zero_mul, zero_mul, zero_add] at h; exact h rfl
      · exact Or.inr h1
    · exact Or.inl h0
  · by_cases h0 : v 0 = zero
    · by_cases h1 : v 1 = zero
      · exfalso; rw [h0, h1, mul_zero, mul_zero, zero_add] at h; exact h rfl
      · exact Or.inr h1
    · exact Or.inl h0

/-- `[机证]` Type-III `C_5` (2 sources, 2 sinks: `0→1→2←3→4←0`) 2D Linear-Algebra Obstruction:
    Over EVERY field `K`, NO 5 pairs in `K^2` with nonzero diagonals can vanish on all 5 edges
    `(0,1), (1,2), (3,2), (3,4), (0,4)`! -/
theorem no_type3_C5_in_dim2 (x y : Fin 5 → Fin 2 → K)
    (hd : ∀ i : Fin 5, dot (x i) (y i) ≠ zero)
    (h01 : dot (x 0) (y 1) = zero)
    (h12 : dot (x 1) (y 2) = zero)
    (h32 : dot (x 3) (y 2) = zero)
    (h34 : dot (x 3) (y 4) = zero)
    (h04 : dot (x 0) (y 4) = zero) : False := by
  have hx0 : x 0 0 ≠ zero ∨ x 0 1 ≠ zero := (vec2_nz_of_dot_nz (hd 0)).1
  have hx3 : x 3 0 ≠ zero ∨ x 3 1 ≠ zero := (vec2_nz_of_dot_nz (hd 3)).1
  have hy2 : y 2 0 ≠ zero ∨ y 2 1 ≠ zero := (vec2_nz_of_dot_nz (hd 2)).2
  have hy4 : y 4 0 ≠ zero ∨ y 4 1 ≠ zero := (vec2_nz_of_dot_nz (hd 4)).2
  have d03 : det2 (x 0) (x 3) = zero := det2_zero_of_common_perp hy4 h04 h34
  have d31 : det2 (x 3) (x 1) = zero := det2_zero_of_common_perp hy2 h32 h12
  have d01 : det2 (x 0) (x 1) = zero := det2_trans hx3 d03 d31
  have h11 : dot (x 1) (y 1) = zero := dot_zero_of_det2_zero hx0 d01 h01
  exact hd 1 h11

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
      have hneg0 : FieldK.neg (FieldK.zero : K) = FieldK.zero := by
        have hx := FieldK.eq_neg_of_add_eq_zero (FieldK.zero_add (FieldK.zero : K))
        exact hx.symm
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

/- Compilation of any `r`-state `PromiseSafeNFA r` into an `r`-dim `NonNegLinearRep K r`
   over EVERY `OrderedFieldK K` (establishing `r_K ≤ r_+ ≤ r_NFA` unconditionally!). -/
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

/-- Pigeonhole principle on `Fin m → Fin r`: an injection implies `m ≤ r`. -/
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

/-- `[机证]` Universal Parametric `K_m` Rank Lower Bound (`m ≤ r_K ≤ r_+ = r_NFA`):
    For EVERY `m : Nat`, EVERY field `K`, and EVERY dimension `r < m`, ANY promise `(W_pos, B_neg)`
    realizing a triangular `K_m` (`u_i ++ v_i ∈ W_pos`, and `u_i ++ v_j ∈ B_neg` for all `i < j`)
    defeats EVERY `LinearRep K r` AND EVERY `PromiseSafeNFA r`! -/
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


-- ============================================================================
-- SECTION 3: PARAMETRIC P_d K_m → ∞ & CERTIFIED REACHABLE K_4, K_5, K_6, K_7
-- ============================================================================

/-- Parametric word-level `K_m` family inside `P_m` (`m → ∞`):
    `u_i = [.pos (m - i)]`, `v_j = [.neg (m - j)]` (`i, j ∈ Fin m`). -/
def uParam (m : Nat) (i : Fin m) : Word := [.pos (m - i.val)]
def vParam (m : Nat) (j : Fin m) : Word := [.neg (m - j.val)]
def WposParam (m : Nat) (w : Word) : Prop := ∃ i : Fin m, w = uParam m i ++ vParam m i
def BnegParam (m : Nat) (w : Word) : Prop := ∃ i j : Fin m, i.val < j.val ∧ w = uParam m i ++ vParam m j

/-- `[机证]` Unbounded Parametric `K_m → ∞` Lower Bound Inside `P_d`:
    For EVERY `m : Nat` and EVERY `OrderedFieldK K`, `(WposParam m, BnegParam m)` realizes
    a valid triangular `K_m` inside `P_m`, forcing `m ≤ r_K ≤ r_+ = r_NFA → ∞`! -/
theorem theorem_parametric_Pd_Km_unbounded (K : Type) [OrderedFieldK K] (m : Nat) :
    (∀ w, WposParam m w → ValidWord w ∧ inPd w) ∧
    (∀ w, BnegParam m w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < m, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep (WposParam m) (BnegParam m)) ∧
    (∀ r < m, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn (WposParam m) (BnegParam m)) ∧
    (∀ r < m, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A (WposParam m) (BnegParam m)) := by
  have htri := theorem_triangular_Km_rank_ge_m K m (WposParam m) (BnegParam m) (uParam m) (vParam m)
    (fun i => ⟨i, rfl⟩) (fun i j hij => ⟨i, j, hij, rfl⟩)
  refine ⟨?_, ?_, htri.1, fun r hr nn hnn => htri.1 r hr nn.rep hnn, htri.2⟩
  · rintro w ⟨i, rfl⟩
    have hi : 1 ≤ m - i.val := by omega
    refine ⟨?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | h1
      · exact hi
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hi
        · exact False.elim (List.not_mem_nil h2)
    · unfold inPd inPdStack uParam vParam
      have hne : ¬ (m - i.val < m - i.val) := Nat.lt_irrefl _
      simp only [List.cons_append, List.nil_append, evalWord, stepLetter, atomPos, atomNeg, hne, ite_false]
      exact Or.inl rfl
  · rintro w ⟨i, j, hij, rfl⟩
    have hi : 1 ≤ m - i.val := by omega
    have hj : 1 ≤ m - j.val := by omega
    have hlt : m - j.val < m - i.val := by omega
    refine ⟨?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | h1
      · exact hi
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hj
        · exact False.elim (List.not_mem_nil h2)
    · unfold inPd inPdStack evalWord stepLetter uParam vParam
      simp only [List.cons_append, List.nil_append, evalWord, stepLetter, atomPos, atomNeg, hlt, ite_true]
      exact ptLt_not_ptLe (Or.inl (by omega))

-- Generic pure-kernel boolean verifier for concrete triangular `K_m` witnesses:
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

-- Concrete Reachable Closed-UTLC Clique Witnesses from `T_swap(d) = driver_R(d) B_3`:
-- 1. `T_swap(d=6)` (32 cells, halted at step 911, 0 diffs vs exact RationalNet) — K_4!
def k4U : Fin 4 → Word
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 30, .neg 33, .neg 1, .neg 1, .neg 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 19, .neg 24, .neg 28, .pos 1, .pos 24, .neg 30, .neg 34, .neg 35, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 30, .neg 33, .neg 1, .neg 1, .neg 1]
  | ⟨3, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 10, .neg 14, .neg 17, .pos 1, .pos 14, .neg 19, .neg 22, .neg 26, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 19, .neg 24, .neg 28, .pos 1, .pos 24, .neg 30, .neg 34, .neg 37, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 30, .neg 33, .neg 1, .neg 1, .neg 1]

def k4V : Fin 4 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4]
  | ⟨1, _⟩ => [.pos 4, .neg 2]
  | ⟨2, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 38, .pos 36, .pos 33, .neg 30, .neg 1, .pos 34, .pos 30, .neg 24, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨3, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 40, .pos 39, .pos 33, .neg 30, .neg 1, .pos 34, .pos 30, .neg 24, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 31, .pos 28, .pos 24, .neg 19, .neg 1, .pos 22, .pos 19, .neg 14, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]

-- 2. `T_swap(d=8)` (36 cells, halted at step 2877, 0 diffs vs exact RationalNet) — K_5!
def k5U : Fin 5 → Word
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 42, .neg 45, .neg 1, .neg 1, .neg 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 30, .neg 36, .neg 40, .pos 1, .pos 36, .neg 42, .neg 46, .neg 48, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 42, .neg 45, .neg 1, .neg 1, .neg 1]
  | ⟨3, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 19, .neg 24, .neg 28, .pos 1, .pos 24, .neg 30, .neg 34, .neg 38, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 30, .neg 36, .neg 40, .pos 1, .pos 36, .neg 42, .neg 46, .neg 51, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 42, .neg 45, .neg 1, .neg 1, .neg 1]
  | ⟨4, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 10, .neg 14, .neg 17, .pos 1, .pos 14, .neg 19, .neg 22, .neg 26, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 19, .neg 24, .neg 28, .pos 1, .pos 24, .neg 30, .neg 34, .neg 47, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 30, .neg 36, .neg 40, .pos 1, .pos 36, .neg 42, .neg 46, .neg 55, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 42, .neg 45, .neg 1, .neg 1, .neg 1]

def k5V : Fin 5 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4]
  | ⟨1, _⟩ => [.pos 4, .neg 2]
  | ⟨2, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 52, .pos 50, .pos 45, .neg 42, .neg 1, .pos 46, .pos 42, .neg 36, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨3, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 56, .pos 53, .pos 45, .neg 42, .neg 1, .pos 46, .pos 42, .neg 36, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 43, .pos 40, .pos 36, .neg 30, .neg 1, .pos 34, .pos 30, .neg 24, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨4, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 59, .pos 58, .pos 45, .neg 42, .neg 1, .pos 46, .pos 42, .neg 36, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 49, .pos 40, .pos 36, .neg 30, .neg 1, .pos 34, .pos 30, .neg 24, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 32, .pos 28, .pos 24, .neg 19, .neg 1, .pos 22, .pos 19, .neg 14, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]

-- 3. `T_swap(d=10)` (40 cells, halted at step 9859) — K_6!
def k6U : Fin 6 → Word
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 55, .neg 59, .neg 1, .neg 1, .neg 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 42, .neg 48, .neg 53, .pos 1, .pos 48, .neg 55, .neg 60, .neg 62, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 55, .neg 59, .neg 1, .neg 1, .neg 1]
  | ⟨3, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 30, .neg 36, .neg 40, .pos 1, .pos 36, .neg 42, .neg 46, .neg 51, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 42, .neg 48, .neg 53, .pos 1, .pos 48, .neg 55, .neg 60, .neg 67, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 55, .neg 59, .neg 1, .neg 1, .neg 1]
  | ⟨4, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 19, .neg 24, .neg 28, .pos 1, .pos 24, .neg 30, .neg 34, .neg 38, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 30, .neg 36, .neg 40, .pos 1, .pos 36, .neg 42, .neg 46, .neg 61, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 42, .neg 48, .neg 53, .pos 1, .pos 48, .neg 55, .neg 60, .neg 73, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 55, .neg 59, .neg 1, .neg 1, .neg 1]
  | ⟨5, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 10, .neg 14, .neg 17, .pos 1, .pos 14, .neg 19, .neg 22, .neg 26, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 19, .neg 24, .neg 28, .pos 1, .pos 24, .neg 30, .neg 34, .neg 50, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 30, .neg 36, .neg 40, .pos 1, .pos 36, .neg 42, .neg 46, .neg 66, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 42, .neg 48, .neg 53, .pos 1, .pos 48, .neg 55, .neg 60, .neg 79, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 55, .neg 59, .neg 1, .neg 1, .neg 1]

def k6V : Fin 6 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4]
  | ⟨1, _⟩ => [.pos 4, .neg 2]
  | ⟨2, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 68, .pos 64, .pos 59, .neg 55, .neg 1, .pos 60, .pos 55, .neg 48, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨3, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 74, .pos 71, .pos 59, .neg 55, .neg 1, .pos 60, .pos 55, .neg 48, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 57, .pos 53, .pos 48, .neg 42, .neg 1, .pos 46, .pos 42, .neg 36, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨4, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 80, .pos 76, .pos 59, .neg 55, .neg 1, .pos 60, .pos 55, .neg 48, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 63, .pos 53, .pos 48, .neg 42, .neg 1, .pos 46, .pos 42, .neg 36, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 44, .pos 40, .pos 36, .neg 30, .neg 1, .pos 34, .pos 30, .neg 24, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨5, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 86, .pos 84, .pos 59, .neg 55, .neg 1, .pos 60, .pos 55, .neg 48, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 70, .pos 53, .pos 48, .neg 42, .neg 1, .pos 46, .pos 42, .neg 36, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 56, .pos 40, .pos 36, .neg 30, .neg 1, .pos 34, .pos 30, .neg 24, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 32, .pos 28, .pos 24, .neg 19, .neg 1, .pos 22, .pos 19, .neg 14, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]

-- 4. `T_swap(d=12)` (44 cells, step 18000) — K_7!
def k7U : Fin 7 → Word
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 69, .neg 73, .neg 1, .neg 1, .neg 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 55, .neg 62, .neg 67, .pos 1, .pos 62, .neg 69, .neg 74, .neg 78, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 69, .neg 73, .neg 1, .neg 1, .neg 1]
  | ⟨3, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 42, .neg 48, .neg 53, .pos 1, .pos 48, .neg 55, .neg 60, .neg 65, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 55, .neg 62, .neg 67, .pos 1, .pos 62, .neg 69, .neg 74, .neg 85, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 69, .neg 73, .neg 1, .neg 1, .neg 1]
  | ⟨4, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 30, .neg 36, .neg 40, .pos 1, .pos 36, .neg 42, .neg 46, .neg 51, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 42, .neg 48, .neg 53, .pos 1, .pos 48, .neg 55, .neg 60, .neg 77, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 55, .neg 62, .neg 67, .pos 1, .pos 62, .neg 69, .neg 74, .neg 94, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 69, .neg 73, .neg 1, .neg 1, .neg 1]
  | ⟨5, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 19, .neg 24, .neg 28, .pos 1, .pos 24, .neg 30, .neg 34, .neg 38, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 30, .neg 36, .neg 40, .pos 1, .pos 36, .neg 42, .neg 46, .neg 64, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 42, .neg 48, .neg 53, .pos 1, .pos 48, .neg 55, .neg 60, .neg 84, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 55, .neg 62, .neg 67, .pos 1, .pos 62, .neg 69, .neg 74, .neg 103, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 69, .neg 73, .neg 1, .neg 1, .neg 1]
  | ⟨6, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 10, .neg 14, .neg 17, .pos 1, .pos 14, .neg 19, .neg 22, .neg 26, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 19, .neg 24, .neg 28, .pos 1, .pos 24, .neg 30, .neg 34, .neg 50, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 30, .neg 36, .neg 40, .pos 1, .pos 36, .neg 42, .neg 46, .neg 76, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 42, .neg 48, .neg 53, .pos 1, .pos 48, .neg 55, .neg 60, .neg 92, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 55, .neg 62, .neg 67, .pos 1, .pos 62, .neg 69, .neg 74, .neg 114, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 69, .neg 73, .neg 1, .neg 1, .neg 1]

def k7V : Fin 7 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4]
  | ⟨1, _⟩ => [.pos 4, .neg 2]
  | ⟨2, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 86, .pos 82, .pos 73, .neg 69, .neg 1, .pos 74, .pos 69, .neg 62, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨3, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 95, .pos 89, .pos 73, .neg 69, .neg 1, .pos 74, .pos 69, .neg 62, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 71, .pos 67, .pos 62, .neg 55, .neg 1, .pos 60, .pos 55, .neg 48, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨4, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 104, .pos 100, .pos 73, .neg 69, .neg 1, .pos 74, .pos 69, .neg 62, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 81, .pos 67, .pos 62, .neg 55, .neg 1, .pos 60, .pos 55, .neg 48, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 58, .pos 53, .pos 48, .neg 42, .neg 1, .pos 46, .pos 42, .neg 36, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨5, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 115, .pos 108, .pos 73, .neg 69, .neg 1, .pos 74, .pos 69, .neg 62, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 88, .pos 67, .pos 62, .neg 55, .neg 1, .pos 60, .pos 55, .neg 48, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 70, .pos 53, .pos 48, .neg 42, .neg 1, .pos 46, .pos 42, .neg 36, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 44, .pos 40, .pos 36, .neg 30, .neg 1, .pos 34, .pos 30, .neg 24, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨6, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 126, .pos 123, .pos 73, .neg 69, .neg 1, .pos 74, .pos 69, .neg 62, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 98, .pos 67, .pos 62, .neg 55, .neg 1, .pos 60, .pos 55, .neg 48, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 80, .pos 53, .pos 48, .neg 42, .neg 1, .pos 46, .pos 42, .neg 36, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 57, .pos 40, .pos 36, .neg 30, .neg 1, .pos 34, .pos 30, .neg 24, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 32, .pos 28, .pos 24, .neg 19, .neg 1, .pos 22, .pos 19, .neg 14, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]

set_option maxRecDepth 4096 in
private theorem k4_kernel_check : checkTriangularKm 4 k4U k4V = true := rfl
set_option maxRecDepth 8192 in
private theorem k5_kernel_check : checkTriangularKm 5 k5U k5V = true := rfl
set_option maxRecDepth 16384 in
private theorem k6_kernel_check : checkTriangularKm 6 k6U k6V = true := rfl
set_option maxRecDepth 32768 in
private theorem k7_kernel_check : checkTriangularKm 7 k7U k7V = true := rfl

theorem theorem_Tswap_d6_reachable_K4_rank_ge_4 (K : Type) [OrderedFieldK K] :
    (∀ w, WposTri k4U k4V w → ValidWord w ∧ inPd w) ∧
    (∀ w, BnegTri k4U k4V w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep (WposTri k4U k4V) (BnegTri k4U k4V)) ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn (WposTri k4U k4V) (BnegTri k4U k4V)) ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A (WposTri k4U k4V) (BnegTri k4U k4V)) :=
  certify_triangular_Km K k4U k4V k4_kernel_check

theorem theorem_Tswap_d8_reachable_K5_rank_ge_5 (K : Type) [OrderedFieldK K] :
    (∀ w, WposTri k5U k5V w → ValidWord w ∧ inPd w) ∧
    (∀ w, BnegTri k5U k5V w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 5, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep (WposTri k5U k5V) (BnegTri k5U k5V)) ∧
    (∀ r < 5, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn (WposTri k5U k5V) (BnegTri k5U k5V)) ∧
    (∀ r < 5, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A (WposTri k5U k5V) (BnegTri k5U k5V)) :=
  certify_triangular_Km K k5U k5V k5_kernel_check

theorem theorem_Tswap_d10_reachable_K6_rank_ge_6 (K : Type) [OrderedFieldK K] :
    (∀ w, WposTri k6U k6V w → ValidWord w ∧ inPd w) ∧
    (∀ w, BnegTri k6U k6V w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 6, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep (WposTri k6U k6V) (BnegTri k6U k6V)) ∧
    (∀ r < 6, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn (WposTri k6U k6V) (BnegTri k6U k6V)) ∧
    (∀ r < 6, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A (WposTri k6U k6V) (BnegTri k6U k6V)) :=
  certify_triangular_Km K k6U k6V k6_kernel_check

theorem theorem_Tswap_d12_reachable_K7_rank_ge_7 (K : Type) [OrderedFieldK K] :
    (∀ w, WposTri k7U k7V w → ValidWord w ∧ inPd w) ∧
    (∀ w, BnegTri k7U k7V w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 7, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep (WposTri k7U k7V) (BnegTri k7U k7V)) ∧
    (∀ r < 7, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn (WposTri k7U k7V) (BnegTri k7U k7V)) ∧
    (∀ r < 7, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A (WposTri k7U k7V) (BnegTri k7U k7V)) :=
  certify_triangular_Km K k7U k7V k7_kernel_check


-- ============================================================================
-- SECTION 4: REACHABLE C_5 ODD-HOLE DICHOTOMY & STRICT r_K = 2 < 3 = r_+ = r_NFA
-- ============================================================================

/-- `[机证]` Universal `C_5` Odd-Cycle Lower Bound (`r_+ ≥ 3` & `r_NFA ≥ 3`):
    Over EVERY `OrderedFieldK K`, ANY promise `(W_pos, B_neg)` whose conflict graph contains
    an undirected 5-cycle (`u_i ++ v_i ∈ W_pos`, each cycle edge in `B_neg` in either direction)
    defeats EVERY 2-dim `NonNegLinearRep K 2` and EVERY 2-state `PromiseSafeNFA 2`! -/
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

/-- `[机证]` Minimal Missing-Chord Theorem for Induced `C_5` inside `P_d`:
    For ANY 5 valid splits `(u_i, v_i)` with `u_i ++ v_i ∈ P_d` whose conflict edges in `B_reach`
    form an induced chordless `C_5` (so each cycle edge has `u_i ++ v_j ∉ P_d` or `u_j ++ v_i ∉ P_d`,
    while no chord lies in `B_reach`), there MUST exist a directed 2-path `a → b → c` along the
    cycle whose mandatory transitive full-`P_d` chord `u_a ++ v_c ∉ P_d` is MISSING from `B_reach`! -/
theorem theorem_c5_requires_missing_transitive_chord
    (B_reach : Word → Prop) (u v : Fin 5 → Word)
    (hu : ∀ i, ValidWord (u i)) (hv : ∀ i, ValidWord (v i))
    (hpos : ∀ i, inPd (u i ++ v i))
    (hB_sub : ∀ w, B_reach w → ¬ inPd w)
    (hcyc : ∀ i : Fin 5,
      let j : Fin 5 := ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
      B_reach (u i ++ v j) ∨ B_reach (u j ++ v i))
    (hnochord : ∀ i : Fin 5,
      let k : Fin 5 := ⟨(i.val + 2) % 5, Nat.mod_lt _ (by decide)⟩
      ¬ B_reach (u i ++ v k) ∧ ¬ B_reach (u k ++ v i)) :
    ∃ a b c : Fin 5,
      B_reach (u a ++ v b) ∧ B_reach (u b ++ v c) ∧ ¬ inPd (u a ++ v c) ∧ ¬ B_reach (u a ++ v c) := by
  have htrans : ∀ a b c : Fin 5, ¬ inPd (u a ++ v b) → ¬ inPd (u b ++ v c) → ¬ inPd (u a ++ v c) := by
    intro a b c hab hbc hac
    have hlt_ab : ptLt (evalWord (u a) [0]) (evalWord (invWord (v b)) [0]) :=
      ptLt_of_not_ptLe (fun h => hab ((theorem_Pd_interval_duality (hu a) (hv b)).mpr h))
    have hle_b : ptLe (evalWord (invWord (v b)) [0]) (evalWord (u b) [0]) :=
      (theorem_Pd_interval_duality (hu b) (hv b)).mp (hpos b)
    have hlt_bc : ptLt (evalWord (u b) [0]) (evalWord (invWord (v c)) [0]) :=
      ptLt_of_not_ptLe (fun h => hbc ((theorem_Pd_interval_duality (hu b) (hv c)).mpr h))
    have hlt_ac : ptLt (evalWord (u a) [0]) (evalWord (invWord (v c)) [0]) :=
      ptLt_trans (ptLt_of_ptLt_of_ptLe hlt_ab hle_b) hlt_bc
    exact ptLt_not_ptLe hlt_ac ((theorem_Pd_interval_duality (hu a) (hv c)).mp hac)
  have hstep : ∀ i : Fin 5,
      let j : Fin 5 := ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
      let k : Fin 5 := ⟨(i.val + 2) % 5, Nat.mod_lt _ (by decide)⟩
      (B_reach (u i ++ v j) ∧ B_reach (u j ++ v k) →
        ∃ a b c : Fin 5, B_reach (u a ++ v b) ∧ B_reach (u b ++ v c) ∧ ¬ inPd (u a ++ v c) ∧ ¬ B_reach (u a ++ v c)) ∧
      (B_reach (u k ++ v j) ∧ B_reach (u j ++ v i) →
        ∃ a b c : Fin 5, B_reach (u a ++ v b) ∧ B_reach (u b ++ v c) ∧ ¬ inPd (u a ++ v c) ∧ ¬ B_reach (u a ++ v c)) := by
    intro i
    let j : Fin 5 := ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
    let k : Fin 5 := ⟨(i.val + 2) % 5, Nat.mod_lt _ (by decide)⟩
    exact ⟨fun ⟨h1, h2⟩ => ⟨i, j, k, h1, h2, htrans i j k (hB_sub _ h1) (hB_sub _ h2), (hnochord i).1⟩,
           fun ⟨h1, h2⟩ => ⟨k, j, i, h1, h2, htrans k j i (hB_sub _ h1) (hB_sub _ h2), (hnochord i).2⟩⟩
  rcases hcyc ⟨0, by decide⟩ with e01 | e10 <;>
  rcases hcyc ⟨1, by decide⟩ with e12 | e21 <;>
  rcases hcyc ⟨2, by decide⟩ with e23 | e32 <;>
  rcases hcyc ⟨3, by decide⟩ with e34 | e43 <;>
  rcases hcyc ⟨4, by decide⟩ with e40 | e04
  · exact (hstep ⟨0, by decide⟩).1 ⟨e01, e12⟩
  · exact (hstep ⟨0, by decide⟩).1 ⟨e01, e12⟩
  · exact (hstep ⟨0, by decide⟩).1 ⟨e01, e12⟩
  · exact (hstep ⟨0, by decide⟩).1 ⟨e01, e12⟩
  · exact (hstep ⟨0, by decide⟩).1 ⟨e01, e12⟩
  · exact (hstep ⟨0, by decide⟩).1 ⟨e01, e12⟩
  · exact (hstep ⟨0, by decide⟩).1 ⟨e01, e12⟩
  · exact (hstep ⟨0, by decide⟩).1 ⟨e01, e12⟩
  · exact (hstep ⟨2, by decide⟩).1 ⟨e23, e34⟩
  · exact (hstep ⟨2, by decide⟩).1 ⟨e23, e34⟩
  · exact (hstep ⟨4, by decide⟩).1 ⟨e40, by simpa using e01⟩
  · exact (hstep ⟨3, by decide⟩).2 ⟨e04, e43⟩
  · exact (hstep ⟨1, by decide⟩).2 ⟨e32, e21⟩
  · exact (hstep ⟨1, by decide⟩).2 ⟨e32, e21⟩
  · exact (hstep ⟨1, by decide⟩).2 ⟨e32, e21⟩
  · exact (hstep ⟨1, by decide⟩).2 ⟨e32, e21⟩
  · exact (hstep ⟨1, by decide⟩).1 ⟨e12, e23⟩
  · exact (hstep ⟨1, by decide⟩).1 ⟨e12, e23⟩
  · exact (hstep ⟨1, by decide⟩).1 ⟨e12, e23⟩
  · exact (hstep ⟨1, by decide⟩).1 ⟨e12, e23⟩
  · exact (hstep ⟨3, by decide⟩).1 ⟨e34, e40⟩
  · exact (hstep ⟨4, by decide⟩).2 ⟨by simpa using e10, e04⟩
  · exact (hstep ⟨2, by decide⟩).2 ⟨e43, e32⟩
  · exact (hstep ⟨2, by decide⟩).2 ⟨e43, e32⟩
  · exact (hstep ⟨0, by decide⟩).2 ⟨e21, e10⟩
  · exact (hstep ⟨0, by decide⟩).2 ⟨e21, e10⟩
  · exact (hstep ⟨0, by decide⟩).2 ⟨e21, e10⟩
  · exact (hstep ⟨0, by decide⟩).2 ⟨e21, e10⟩
  · exact (hstep ⟨0, by decide⟩).2 ⟨e21, e10⟩
  · exact (hstep ⟨0, by decide⟩).2 ⟨e21, e10⟩
  · exact (hstep ⟨0, by decide⟩).2 ⟨e21, e10⟩
  · exact (hstep ⟨0, by decide⟩).2 ⟨e21, e10⟩

def vec2 {α : Type} (a b : α) : Fin 2 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

/-- `[机证]` Complete `C_5` Orientation Dichotomy (Type-III Obstruction vs Type-I/II Rank-2 Realizability):
    1. Type-III (`0→1→2←3→4←0`, 2 sources & 2 sinks) defeats EVERY `LinearRep K 2` over EVERY field `K` (`r_K ≥ 3`)!
    2. Type-I (`0→1→2→3→4, 0→4`) realizes a rank-2 signed factorization in `K^2` over EVERY field `K`!
    3. Type-II (`0→1→2, 0→4→3→2`) realizes a rank-2 signed factorization in `K^2` over EVERY field `K`! -/
theorem theorem_c5_orientation_dichotomy (K : Type) [FieldK K] :
    (∀ (W_pos B_neg : Word → Prop) (u v : Fin 5 → Word),
      (∀ i : Fin 5, W_pos (u i ++ v i)) →
      B_neg (u 0 ++ v 1) → B_neg (u 1 ++ v 2) → B_neg (u 3 ++ v 2) → B_neg (u 3 ++ v 4) → B_neg (u 0 ++ v 4) →
      ∀ rep : LinearRep K 2, ¬ SignedPromiseCertifies rep W_pos B_neg) ∧
    (∃ x y : Fin 5 → Fin 2 → K,
      (∀ i : Fin 5, FieldK.dot (x i) (y i) ≠ FieldK.zero) ∧
      FieldK.dot (x 0) (y 1) = FieldK.zero ∧ FieldK.dot (x 1) (y 2) = FieldK.zero ∧
      FieldK.dot (x 2) (y 3) = FieldK.zero ∧ FieldK.dot (x 3) (y 4) = FieldK.zero ∧
      FieldK.dot (x 0) (y 4) = FieldK.zero) ∧
    (∃ x y : Fin 5 → Fin 2 → K,
      (∀ i : Fin 5, FieldK.dot (x i) (y i) ≠ FieldK.zero) ∧
      FieldK.dot (x 0) (y 1) = FieldK.zero ∧ FieldK.dot (x 1) (y 2) = FieldK.zero ∧
      FieldK.dot (x 3) (y 2) = FieldK.zero ∧ FieldK.dot (x 4) (y 3) = FieldK.zero ∧
      FieldK.dot (x 0) (y 4) = FieldK.zero) := by
  let z : K := FieldK.zero
  let o : K := FieldK.one
  let mo : K := FieldK.neg FieldK.one
  have ho_nz : o ≠ z := FieldK.zero_ne_one.symm
  have hmo_nz : mo ≠ z := fun h => ho_nz (by
    have h2 := congrArg FieldK.neg h
    rw [FieldK.neg_neg] at h2
    have hz : FieldK.neg z = z := (FieldK.eq_neg_of_add_eq_zero (FieldK.zero_add z)).symm
    rwa [hz] at h2)
  refine ⟨?_, ?_, ?_⟩
  · intro W_pos B_neg u v hd h01 h12 h32 h34 h04 rep ⟨hpos, hneg⟩
    exact FieldK.no_type3_C5_in_dim2
      (fun i => fwdVec rep (u i)) (fun j => bwdVec rep (v j))
      (fun i => by rw [← evalRep_split]; exact hpos _ (hd i))
      (by rw [← evalRep_split]; exact hneg _ h01)
      (by rw [← evalRep_split]; exact hneg _ h12)
      (by rw [← evalRep_split]; exact hneg _ h32)
      (by rw [← evalRep_split]; exact hneg _ h34)
      (by rw [← evalRep_split]; exact hneg _ h04)
  · let x : Fin 5 → Fin 2 → K
      | ⟨0, _⟩ => vec2 o z | ⟨1, _⟩ => vec2 o o | ⟨2, _⟩ => vec2 z o | ⟨3, _⟩ => vec2 o z | ⟨4, _⟩ => vec2 z o
    let y : Fin 5 → Fin 2 → K
      | ⟨0, _⟩ => vec2 o z | ⟨1, _⟩ => vec2 z o | ⟨2, _⟩ => vec2 o mo | ⟨3, _⟩ => vec2 o z | ⟨4, _⟩ => vec2 z o
    refine ⟨x, y, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ⟨i, hi⟩
      have h5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases h5 with rfl | rfl | rfl | rfl | rfl
      · rw [FieldK.dot2_eq]; simpa [x, y, vec2, z, o, FieldK.mul_one, FieldK.zero_mul, FieldK.add_zero] using ho_nz
      · rw [FieldK.dot2_eq]; simpa [x, y, vec2, z, o, FieldK.mul_zero, FieldK.one_mul, FieldK.zero_add] using ho_nz
      · rw [FieldK.dot2_eq]; simpa [x, y, vec2, z, o, mo, FieldK.zero_mul, FieldK.one_mul, FieldK.zero_add] using hmo_nz
      · rw [FieldK.dot2_eq]; simpa [x, y, vec2, z, o, FieldK.mul_one, FieldK.zero_mul, FieldK.add_zero] using ho_nz
      · rw [FieldK.dot2_eq]; simpa [x, y, vec2, z, o, FieldK.zero_mul, FieldK.one_mul, FieldK.zero_add] using ho_nz
    · rw [FieldK.dot2_eq]; simp [x, y, vec2, z, FieldK.mul_zero, FieldK.zero_mul, FieldK.zero_add]
    · rw [FieldK.dot2_eq]; simp [x, y, vec2, o, mo, FieldK.one_mul, FieldK.add_neg]
    · rw [FieldK.dot2_eq]; simp [x, y, vec2, z, FieldK.zero_mul, FieldK.mul_zero, FieldK.zero_add]
    · rw [FieldK.dot2_eq]; simp [x, y, vec2, z, FieldK.mul_zero, FieldK.zero_mul, FieldK.zero_add]
    · rw [FieldK.dot2_eq]; simp [x, y, vec2, z, FieldK.mul_zero, FieldK.zero_mul, FieldK.zero_add]
  · let x : Fin 5 → Fin 2 → K
      | ⟨0, _⟩ => vec2 o z | ⟨1, _⟩ => vec2 z o | ⟨2, _⟩ => vec2 o z | ⟨3, _⟩ => vec2 z o | ⟨4, _⟩ => vec2 o o
    let y : Fin 5 → Fin 2 → K
      | ⟨0, _⟩ => vec2 o z | ⟨1, _⟩ => vec2 z o | ⟨2, _⟩ => vec2 o z | ⟨3, _⟩ => vec2 mo o | ⟨4, _⟩ => vec2 z o
    refine ⟨x, y, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ⟨i, hi⟩
      have h5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases h5 with rfl | rfl | rfl | rfl | rfl
      · rw [FieldK.dot2_eq]; simpa [x, y, vec2, z, o, FieldK.mul_one, FieldK.zero_mul, FieldK.add_zero] using ho_nz
      · rw [FieldK.dot2_eq]; simpa [x, y, vec2, z, o, FieldK.zero_mul, FieldK.one_mul, FieldK.zero_add] using ho_nz
      · rw [FieldK.dot2_eq]; simpa [x, y, vec2, z, o, FieldK.mul_one, FieldK.zero_mul, FieldK.add_zero] using ho_nz
      · rw [FieldK.dot2_eq]; simpa [x, y, vec2, z, o, FieldK.zero_mul, FieldK.one_mul, FieldK.zero_add] using ho_nz
      · rw [FieldK.dot2_eq]; simpa [x, y, vec2, z, o, FieldK.mul_zero, FieldK.one_mul, FieldK.zero_add] using ho_nz
    · rw [FieldK.dot2_eq]; simp [x, y, vec2, z, FieldK.mul_zero, FieldK.zero_mul, FieldK.zero_add]
    · rw [FieldK.dot2_eq]; simp [x, y, vec2, z, FieldK.zero_mul, FieldK.mul_zero, FieldK.zero_add]
    · rw [FieldK.dot2_eq]; simp [x, y, vec2, z, FieldK.zero_mul, FieldK.mul_zero, FieldK.zero_add]
    · rw [FieldK.dot2_eq]; simp [x, y, vec2, o, mo, FieldK.one_mul, FieldK.neg_add]
    · rw [FieldK.dot2_eq]; simp [x, y, vec2, z, FieldK.mul_zero, FieldK.zero_mul, FieldK.zero_add]

-- ----------------------------------------------------------------------------
-- 4A. CONCRETE STEP-794 REACHABLE TYPE-III C_5 WITNESS (`t_c5`, 24 cells)
-- ----------------------------------------------------------------------------

def c5T3U : Fin 5 → Word
  | ⟨0, _⟩ => [.pos 60, .pos 17, .neg 13, .neg 1, .pos 29, .pos 13, .neg 10, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 10, .neg 13, .neg 19, .pos 1, .pos 13, .neg 17, .neg 40]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 40, .pos 17, .neg 13, .neg 1, .pos 19, .pos 13, .neg 10, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 10, .neg 13, .neg 29, .pos 1, .pos 13, .neg 17, .neg 60]
  | ⟨2, _⟩ => [.pos 10, .neg 13, .neg 15, .pos 1, .pos 13, .neg 17, .neg 23]
  | ⟨3, _⟩ => [.pos 29, .pos 13, .neg 10, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 10, .neg 13, .neg 19, .pos 1, .pos 13, .neg 17, .neg 35]
  | ⟨4, _⟩ => [.pos 10, .neg 13, .neg 15, .pos 1, .pos 13, .neg 17, .neg 23]

def c5T3V : Fin 5 → Word
  | ⟨0, _⟩ => [.neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 17, .neg 13, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 13, .neg 101]
  | ⟨1, _⟩ => [.neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.pos 1, .pos 17, .neg 13, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨3, _⟩ => []
  | ⟨4, _⟩ => [.neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 17, .neg 13, .neg 1, .neg 1, .pos 4, .neg 2]

def W5_Type3 (w : Word) : Prop := ∃ i : Fin 5, w = c5T3U i ++ c5T3V i
def B5_Type3 (w : Word) : Prop :=
  w = c5T3U 0 ++ c5T3V 1 ∨ w = c5T3U 1 ++ c5T3V 2 ∨ w = c5T3U 3 ++ c5T3V 2 ∨
  w = c5T3U 3 ++ c5T3V 4 ∨ w = c5T3U 0 ++ c5T3V 4

private def checkType3C5 : Bool :=
  checkAllFin 5 (fun i => validWordBool (c5T3U i ++ c5T3V i) && isInPdBool (c5T3U i ++ c5T3V i)) &&
  validWordBool (c5T3U 0 ++ c5T3V 1) && isNotInPdBool (c5T3U 0 ++ c5T3V 1) &&
  validWordBool (c5T3U 1 ++ c5T3V 2) && isNotInPdBool (c5T3U 1 ++ c5T3V 2) &&
  validWordBool (c5T3U 3 ++ c5T3V 2) && isNotInPdBool (c5T3U 3 ++ c5T3V 2) &&
  validWordBool (c5T3U 3 ++ c5T3V 4) && isNotInPdBool (c5T3U 3 ++ c5T3V 4) &&
  validWordBool (c5T3U 0 ++ c5T3V 4) && isNotInPdBool (c5T3U 0 ++ c5T3V 4) &&
  isNotInPdBool (c5T3U 0 ++ c5T3V 2) && isNotInPdBool (c5T3U 0 ++ c5T3V 3) && isNotInPdBool (c5T3U 1 ++ c5T3V 4)

private theorem checkType3C5_ok : checkType3C5 = true := rfl

/-- `[机证]` Certified Step-794 Reachable Type-III `C_5` (`t_c5`, 24 cells, 0 diffs vs RationalNet):
    Realizes a triangle-free induced `C_5` with 3 missing full-`P_d` chords that STILL forces
    `3 ≤ r_K ≤ r_+ = r_NFA` over EVERY field `K`! -/
theorem theorem_t_c5_step794_reachable_type3_C5_rank_ge_3 (K : Type) [OrderedFieldK K] :
    (∀ w, W5_Type3 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B5_Type3 w → ValidWord w ∧ ¬ inPd w) ∧
    (¬ inPd (c5T3U 0 ++ c5T3V 2) ∧ ¬ inPd (c5T3U 0 ++ c5T3V 3) ∧ ¬ inPd (c5T3U 1 ++ c5T3V 4)) ∧
    (∀ rep : LinearRep K 2, ¬ SignedPromiseCertifies rep W5_Type3 B5_Type3) ∧
    (∀ nn : NonNegLinearRep K 2, ¬ NonNegPromiseCertifies nn W5_Type3 B5_Type3) ∧
    (∀ A : PromiseSafeNFA 2, ¬ NFAPromiseCertifies A W5_Type3 B5_Type3) := by
  have hc := checkType3C5_ok
  unfold checkType3C5 at hc
  simp only [Bool.and_eq_true] at hc
  have hrow := checkAllFin_true hc.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hdich := (theorem_c5_orientation_dichotomy K).1 W5_Type3 B5_Type3 c5T3U c5T3V
    (fun i => ⟨i, rfl⟩)
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hc5 := theorem_c5_nonneg_and_nfa_ge_3 K W5_Type3 B5_Type3 c5T3U c5T3V
    (fun i => ⟨i, rfl⟩)
    (Or.inl (Or.inl rfl))
    (Or.inl (Or.inr (Or.inl rfl)))
    (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  refine ⟨?_, ?_, ?_, hdich, hc5.1, hc5.2⟩
  · rintro w ⟨i, rfl⟩
    have hi := hrow i
    simp only [Bool.and_eq_true] at hi
    exact ⟨validWord_of_bool hi.1, inPd_of_isInPdBool hi.2⟩
  · rintro w (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨validWord_of_bool hc.1.1.1.1.1.1.1.1.1.1.1.1.2, not_inPd_of_isNotInPdBool hc.1.1.1.1.1.1.1.1.1.1.1.2⟩
    · exact ⟨validWord_of_bool hc.1.1.1.1.1.1.1.1.1.1.2, not_inPd_of_isNotInPdBool hc.1.1.1.1.1.1.1.1.1.2⟩
    · exact ⟨validWord_of_bool hc.1.1.1.1.1.1.1.1.2, not_inPd_of_isNotInPdBool hc.1.1.1.1.1.1.1.2⟩
    · exact ⟨validWord_of_bool hc.1.1.1.1.1.1.2, not_inPd_of_isNotInPdBool hc.1.1.1.1.1.2⟩
    · exact ⟨validWord_of_bool hc.1.1.1.1.2, not_inPd_of_isNotInPdBool hc.1.1.1.2⟩
  · exact ⟨not_inPd_of_isNotInPdBool hc.1.1.2, not_inPd_of_isNotInPdBool hc.1.2, not_inPd_of_isNotInPdBool hc.2⟩

-- ----------------------------------------------------------------------------
-- 4B. CROWN JEWEL — STEP-873 REACHABLE TYPE-II C_5 (`nest_L_k3_d4`, 28 cells)
--     PROVING EXACT `r_K(W_5; B_5) = 2 < 3 = r_+(W_5; B_5) = r_NFA(W_5; B_5)`!
-- ----------------------------------------------------------------------------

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

-- Explicit 3-letter 2-dimensional signed Parikh WFA `LinearRep K 2`:
--   L(w) = count(-21, w) + count(+5, w) - count(+16, w)
def parikhWt : SignedLetter → Int
  | .neg 21 => 1
  | .pos 5 => 1
  | .pos 16 => -1
  | _ => 0

def parikhScoreAux : Word → Int → Int
  | [], acc => acc
  | a :: rest, acc => parikhScoreAux rest (acc + parikhWt a)

def parikhScore (w : Word) : Int := parikhScoreAux w 0

def parikhRep2 (K : Type) [OrderedFieldK K] : LinearRep K 2 where
  alpha := vec2 FieldK.one FieldK.zero
  mat := fun a =>
    vec2 (vec2 FieldK.one (OrderedFieldK.intCast K (parikhWt a)))
         (vec2 FieldK.zero FieldK.one)
  omega := vec2 FieldK.zero FieldK.one

theorem parikhRep2_eval (K : Type) [OrderedFieldK K] (w : Word) :
    evalRep (parikhRep2 K) w = OrderedFieldK.intCast K (parikhScore w) := by
  have haux : ∀ (u : Word) (acc : Int),
      fwdVec { parikhRep2 K with alpha := vec2 FieldK.one (OrderedFieldK.intCast K acc) } u =
      vec2 FieldK.one (OrderedFieldK.intCast K (parikhScoreAux u acc)) := by
    intro u
    induction u with
    | nil => intro _; rfl
    | cons a rest ih =>
      intro acc
      have hstep : FieldK.vecMat (vec2 FieldK.one (OrderedFieldK.intCast K acc)) ((parikhRep2 K).mat a) =
                   vec2 FieldK.one (OrderedFieldK.intCast K (acc + parikhWt a)) := by
        funext j
        cases j with
        | mk val hlt =>
          cases val with
          | zero =>
            change FieldK.add (FieldK.mul FieldK.one FieldK.one)
                     (FieldK.add (FieldK.mul (OrderedFieldK.intCast K acc) FieldK.zero) FieldK.zero) = FieldK.one
            rw [FieldK.mul_one, FieldK.mul_zero, FieldK.zero_add, FieldK.add_zero]
          | succ k =>
            have hk : k = 0 := by omega
            subst hk
            change FieldK.add (FieldK.mul FieldK.one (OrderedFieldK.intCast K (parikhWt a)))
                     (FieldK.add (FieldK.mul (OrderedFieldK.intCast K acc) FieldK.one) FieldK.zero) =
                   OrderedFieldK.intCast K (acc + parikhWt a)
            rw [FieldK.one_mul, FieldK.mul_one, FieldK.add_zero, FieldK.add_comm]
            have hwt : parikhWt a = 1 ∨ parikhWt a = -1 ∨ parikhWt a = 0 := by
              unfold parikhWt
              split <;> simp
            rcases hwt with h1 | h2 | h0
            · rw [h1]
              simpa [OrderedFieldK.intCast, OrderedFieldK.natCast, FieldK.zero_add] using
                (OrderedFieldK.intCast_add_one (K := K) acc).symm
            · rw [h2]
              have hsub : acc + (-1 : Int) = acc - 1 := by omega
              rw [hsub]
              change FieldK.add (OrderedFieldK.intCast K acc) (FieldK.neg (FieldK.add FieldK.zero FieldK.one)) =
                     OrderedFieldK.intCast K (acc - 1)
              rw [FieldK.zero_add]
              exact (OrderedFieldK.intCast_sub_one (K := K) acc).symm
            · rw [h0]
              simp [OrderedFieldK.intCast, OrderedFieldK.natCast, FieldK.add_zero]
      change fwdVec { parikhRep2 K with alpha := FieldK.vecMat (vec2 FieldK.one (OrderedFieldK.intCast K acc)) ((parikhRep2 K).mat a) } rest = _
      rw [hstep]
      exact ih (acc + parikhWt a)
  unfold evalRep parikhScore
  have hf := haux w 0
  change FieldK.dot (fwdVec { parikhRep2 K with alpha := vec2 FieldK.one (OrderedFieldK.intCast K 0) } w) (vec2 FieldK.zero FieldK.one) = _
  rw [hf, FieldK.dot2_eq]
  simp [vec2, FieldK.mul_zero, FieldK.mul_one, FieldK.zero_add]

-- Explicit 3-state `PromiseSafeNFA 3` certifying `(W5_NestL873, B5_NestL873)`:
--   init = {0, 1}, accept = {2}:
--     0 --all--> 0,  0 --{-40, +46}--> 2,
--     1 --(≠ +60, +46)--> 1,  1 --(-2)--> 2,
--     2 --(≠ +34)--> 2
def nfa3Trans (q : Fin 3) (a : SignedLetter) (q' : Fin 3) : Bool :=
  match q.val, q'.val with
  | 0, 0 => true
  | 0, 2 => (a == .neg 40) || (a == .pos 46)
  | 1, 1 => !(a == .pos 60) && !(a == .pos 46)
  | 1, 2 => a == .neg 2
  | 2, 2 => !(a == .pos 34)
  | _, _ => false

def nfa3_NestL873 : PromiseSafeNFA 3 where
  init := fun q => q.val = 0 ∨ q.val = 1
  accept := fun q => q.val = 2
  trans := fun q a q' => nfa3Trans q a q' = true

def nfa3StepMask (st : Bool × Bool × Bool) (a : SignedLetter) : Bool × Bool × Bool :=
  let (s0, s1, s2) := st
  let n0 := s0 && nfa3Trans 0 a 0
  let n1 := s1 && nfa3Trans 1 a 1
  let n2 := (s0 && nfa3Trans 0 a 2) || (s1 && nfa3Trans 1 a 2) || (s2 && nfa3Trans 2 a 2)
  (n0, n1, n2)

def nfa3RunMask : Word → Bool × Bool × Bool → Bool × Bool × Bool
  | [], st => st
  | a :: rest, st => nfa3RunMask rest (nfa3StepMask st a)

def nfa3AcceptsBool (w : Word) : Bool := (nfa3RunMask w (true, true, false)).2.2

theorem nfa3AcceptsBool_iff (w : Word) :
    nfa3AcceptsBool w = true ↔ nfaAccepts nfa3_NestL873 w := by
  let inMask (st : Bool × Bool × Bool) (q : Fin 3) : Prop :=
    match q.val with
    | 0 => st.1 = true
    | 1 => st.2.1 = true
    | _ => st.2.2 = true
  have hstep : ∀ (st : Bool × Bool × Bool) (a : SignedLetter) (q' : Fin 3),
      inMask (nfa3StepMask st a) q' ↔ ∃ q : Fin 3, inMask st q ∧ nfa3_NestL873.trans q a q' := by
    intro ⟨s0, s1, s2⟩ a ⟨v', hv'⟩
    have hv3 : v' = 0 ∨ v' = 1 ∨ v' = 2 := by omega
    rcases hv3 with rfl | rfl | rfl
    · constructor
      · intro h
        simp only [inMask, nfa3StepMask, Bool.and_eq_true] at h
        exact ⟨0, h.1, h.2⟩
      · rintro ⟨⟨v, hv⟩, hst, htr⟩
        have hv3' : v = 0 ∨ v = 1 ∨ v = 2 := by omega
        rcases hv3' with rfl | rfl | rfl
        · simp [inMask, nfa3StepMask, nfa3_NestL873, nfa3Trans] at hst htr ⊢; exact hst
        · simp [nfa3_NestL873, nfa3Trans] at htr
        · simp [nfa3_NestL873, nfa3Trans] at htr
    · constructor
      · intro h
        simp only [inMask, nfa3StepMask, Bool.and_eq_true] at h
        exact ⟨1, h.1, h.2⟩
      · rintro ⟨⟨v, hv⟩, hst, htr⟩
        have hv3' : v = 0 ∨ v = 1 ∨ v = 2 := by omega
        rcases hv3' with rfl | rfl | rfl
        · simp [nfa3_NestL873, nfa3Trans] at htr
        · simp only [inMask, nfa3StepMask, Bool.and_eq_true]; exact ⟨hst, htr⟩
        · simp [nfa3_NestL873, nfa3Trans] at htr
    · constructor
      · intro h
        simp only [inMask, nfa3StepMask, Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with (⟨h0, ht⟩ | ⟨h1, ht⟩) | ⟨h2, ht⟩
        · exact ⟨0, h0, ht⟩
        · exact ⟨1, h1, ht⟩
        · exact ⟨2, h2, ht⟩
      · rintro ⟨⟨v, hv⟩, hst, htr⟩
        have hv3' : v = 0 ∨ v = 1 ∨ v = 2 := by omega
        simp only [inMask, nfa3StepMask, Bool.or_eq_true, Bool.and_eq_true]
        rcases hv3' with rfl | rfl | rfl
        · exact Or.inl (Or.inl ⟨hst, htr⟩)
        · exact Or.inl (Or.inr ⟨hst, htr⟩)
        · exact Or.inr ⟨hst, htr⟩
  have hrun : ∀ (u : Word) (st : Bool × Bool × Bool) (qf : Fin 3),
      inMask (nfa3RunMask u st) qf ↔ ∃ q0 : Fin 3, inMask st q0 ∧ nfaRun nfa3_NestL873 q0 u qf := by
    intro u
    induction u with
    | nil =>
      intro st qf
      constructor
      · intro h; exact ⟨qf, h, rfl⟩
      · rintro ⟨q0, h, rfl⟩; exact h
    | cons a rest ih =>
      intro st qf
      change inMask (nfa3RunMask rest (nfa3StepMask st a)) qf ↔ _
      rw [ih]
      constructor
      · rintro ⟨q1, hq1, hrr⟩
        rcases (hstep st a q1).mp hq1 with ⟨q0, hq0, ht⟩
        exact ⟨q0, hq0, q1, ht, hrr⟩
      · rintro ⟨q0, hq0, q1, ht, hrr⟩
        exact ⟨q1, (hstep st a q1).mpr ⟨q0, hq0, ht⟩, hrr⟩
  have hinit : ∀ q0 : Fin 3, inMask (true, true, false) q0 ↔ nfa3_NestL873.init q0 := by
    intro ⟨v, hv⟩
    have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases hv3 with rfl | rfl | rfl <;> simp [inMask, nfa3_NestL873]
  change inMask (nfa3RunMask w (true, true, false)) 2 ↔ _
  rw [hrun w (true, true, false) 2]
  constructor
  · rintro ⟨q0, hq0, hr⟩
    exact ⟨q0, 2, (hinit q0).mp hq0, hr, rfl⟩
  · rintro ⟨q0, ⟨vf, hvf⟩, hi, hr, hacc⟩
    have hvf2 : vf = 2 := hacc
    subst hvf2
    exact ⟨q0, (hinit q0).mpr hi, hr⟩

-- Pure-kernel checks for all 8 words, 3 missing chords, Parikh scores, and 3-state NFA!
private def checkCrownJewelWords : Bool :=
  checkAllFin 5 (fun i => validWordBool (c5T2U i ++ c5T2V i) && isInPdBool (c5T2U i ++ c5T2V i)) &&
  validWordBool (c5T2U 0 ++ c5T2V 1) && isNotInPdBool (c5T2U 0 ++ c5T2V 1) &&
  validWordBool (c5T2U 1 ++ c5T2V 2) && isNotInPdBool (c5T2U 1 ++ c5T2V 2) &&
  validWordBool (c5T2U 4 ++ c5T2V 3) && isNotInPdBool (c5T2U 4 ++ c5T2V 3) &&
  isNotInPdBool (c5T2U 0 ++ c5T2V 2) &&
  isNotInPdBool (c5T2U 0 ++ c5T2V 3) &&
  isNotInPdBool (c5T2U 4 ++ c5T2V 2)

private theorem checkCrownJewelWords_ok : checkCrownJewelWords = true := rfl

private theorem crown_parikh_w0 : parikhScore (c5T2U 0 ++ c5T2V 0) = 1 := rfl
private theorem crown_parikh_w1 : parikhScore (c5T2U 1 ++ c5T2V 1) = -1 := rfl
private theorem crown_parikh_w2 : parikhScore (c5T2U 2 ++ c5T2V 2) = 2 := rfl
private theorem crown_parikh_w3 : parikhScore (c5T2U 3 ++ c5T2V 3) = -2 := rfl
private theorem crown_parikh_w4 : parikhScore (c5T2U 4 ++ c5T2V 4) = 1 := rfl
private theorem crown_parikh_b0 : parikhScore (c5T2U 0 ++ c5T2V 1) = 0 := rfl
private theorem crown_parikh_b1 : parikhScore (c5T2U 1 ++ c5T2V 2) = 0 := rfl
private theorem crown_parikh_b2 : parikhScore (c5T2U 4 ++ c5T2V 3) = 0 := rfl

private theorem crown_nfa3_ok :
    checkAllFin 5 (fun i => nfa3AcceptsBool (c5T2U i ++ c5T2V i)) = true ∧
    nfa3AcceptsBool (c5T2U 0 ++ c5T2V 1) = false ∧
    nfa3AcceptsBool (c5T2U 1 ++ c5T2V 2) = false ∧
    nfa3AcceptsBool (c5T2U 4 ++ c5T2V 3) = false := ⟨rfl, rfl, rfl, rfl⟩

/-- `[机证]` CROWN JEWEL — First Real Closed-UTLC Reachable `r_K = 2 < 3 = r_+ = r_NFA` Separation!
    On the exact 8-word reachable Type-II `C_5` promise `(W5_NestL873, B5_NestL873)` at FIFO step 873
    of the 28-cell closed UTLC term `nest_L_k3_d4 = driver_L(4) B_3` (0 diffs vs exact RationalNet),
    for EVERY `OrderedFieldK K`:
      1. All 5 positive words lie in `P_d` and all 3 negative words lie outside `P_d`,
      2. All 3 mandatory transitive chords `(0,2), (0,3), (4,2)` lie outside `P_d` (unreached in `B_reach`),
      3. `r_K(W_5; B_5) = 2`: no 1D `LinearRep K 1` suffices, while `parikhRep2 K : LinearRep K 2` certifies it,
      4. `r_+(W_5; B_5) = r_NFA(W_5; B_5) = 3`: no 2D `NonNegLinearRep K 2` or 2-state `PromiseSafeNFA 2`
         suffices, while `nfa3_NestL873 : PromiseSafeNFA 3` and `nfaToNonNeg K nfa3_NestL873 : NonNegLinearRep K 3`
         both certify it! -/
theorem theorem_nestL_step873_reachable_C5_strict_rank_separation (K : Type) [OrderedFieldK K] :
    (∀ w, W5_NestL873 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B5_NestL873 w → ValidWord w ∧ ¬ inPd w) ∧
    (¬ inPd (c5T2U 0 ++ c5T2V 2) ∧ ¬ inPd (c5T2U 0 ++ c5T2V 3) ∧ ¬ inPd (c5T2U 4 ++ c5T2V 2)) ∧
    (∀ rep : LinearRep K 1, ¬ SignedPromiseCertifies rep W5_NestL873 B5_NestL873) ∧
    SignedPromiseCertifies (parikhRep2 K) W5_NestL873 B5_NestL873 ∧
    (∀ nn : NonNegLinearRep K 2, ¬ NonNegPromiseCertifies nn W5_NestL873 B5_NestL873) ∧
    (∀ A : PromiseSafeNFA 2, ¬ NFAPromiseCertifies A W5_NestL873 B5_NestL873) ∧
    NFAPromiseCertifies nfa3_NestL873 W5_NestL873 B5_NestL873 ∧
    NonNegPromiseCertifies (nfaToNonNeg K nfa3_NestL873) W5_NestL873 B5_NestL873 := by
  have hc := checkCrownJewelWords_ok
  unfold checkCrownJewelWords at hc
  simp only [Bool.and_eq_true] at hc
  have hrow := checkAllFin_true hc.1.1.1.1.1.1.1.1.1
  -- Note c5T2U 3 = c5T2U 1 and c5T2V 4 = c5T2V 1!
  have hu31 : c5T2U 3 = c5T2U 1 := rfl
  have hv41 : c5T2V 4 = c5T2V 1 := rfl
  -- Lower bound r_K ≥ 2 via K_2 edge (0 -> 1):
  have hrk2 : ∀ rep : LinearRep K 1, ¬ SignedPromiseCertifies rep W5_NestL873 B5_NestL873 := by
    let u2 : Fin 2 → Word | ⟨0, _⟩ => c5T2U 0 | ⟨1, _⟩ => c5T2U 1
    let v2 : Fin 2 → Word | ⟨0, _⟩ => c5T2V 0 | ⟨1, _⟩ => c5T2V 1
    have htri2 := (theorem_triangular_Km_rank_ge_m K 2 W5_NestL873 B5_NestL873 u2 v2
      (fun ⟨i, hi⟩ => by
        have h2 : i = 0 ∨ i = 1 := by omega
        rcases h2 with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩)
      (fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
        dsimp only at hij
        have hi0 : i = 0 := by omega
        have hj1 : j = 1 := by omega
        subst hi0; subst hj1
        exact Or.inl rfl)).1 1 (by decide)
    exact htri2
  -- Upper bound r_K ≤ 2 via `parikhRep2 K`:
  have hparikh : SignedPromiseCertifies (parikhRep2 K) W5_NestL873 B5_NestL873 := by
    constructor
    · rintro w ⟨⟨i, hi⟩, rfl⟩
      rw [parikhRep2_eval]
      have h5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases h5 with rfl | rfl | rfl | rfl | rfl
      · change OrderedFieldK.intCast K (parikhScore (c5T2U 0 ++ c5T2V 0)) ≠ FieldK.zero
        rw [crown_parikh_w0]; exact OrderedFieldK.intCast_ne_zero_of_ne_zero (by decide)
      · change OrderedFieldK.intCast K (parikhScore (c5T2U 1 ++ c5T2V 1)) ≠ FieldK.zero
        rw [crown_parikh_w1]; exact OrderedFieldK.intCast_ne_zero_of_ne_zero (by decide)
      · change OrderedFieldK.intCast K (parikhScore (c5T2U 2 ++ c5T2V 2)) ≠ FieldK.zero
        rw [crown_parikh_w2]; exact OrderedFieldK.intCast_ne_zero_of_ne_zero (by decide)
      · change OrderedFieldK.intCast K (parikhScore (c5T2U 3 ++ c5T2V 3)) ≠ FieldK.zero
        rw [crown_parikh_w3]; exact OrderedFieldK.intCast_ne_zero_of_ne_zero (by decide)
      · change OrderedFieldK.intCast K (parikhScore (c5T2U 4 ++ c5T2V 4)) ≠ FieldK.zero
        rw [crown_parikh_w4]; exact OrderedFieldK.intCast_ne_zero_of_ne_zero (by decide)
    · rintro w (rfl | rfl | rfl)
      · rw [parikhRep2_eval, crown_parikh_b0]; rfl
      · rw [parikhRep2_eval, crown_parikh_b1]; rfl
      · rw [parikhRep2_eval, crown_parikh_b2]; rfl
  -- Lower bound r_+ ≥ 3 and r_NFA ≥ 3 via `theorem_c5_nonneg_and_nfa_ge_3`:
  have hc5 := theorem_c5_nonneg_and_nfa_ge_3 K W5_NestL873 B5_NestL873 c5T2U c5T2V
    (fun i => ⟨i, rfl⟩)
    (Or.inl (Or.inl rfl))
    (Or.inl (Or.inr (Or.inl rfl)))
    (Or.inr (by rw [hu31]; exact Or.inr (Or.inl rfl)))
    (Or.inr (Or.inr (Or.inr rfl)))
    (Or.inr (by rw [hv41]; exact Or.inl rfl))
  -- Upper bound r_NFA ≤ 3 via `nfa3_NestL873`:
  have hnfa3 : NFAPromiseCertifies nfa3_NestL873 W5_NestL873 B5_NestL873 := by
    constructor
    · rintro w ⟨i, rfl⟩
      exact (nfa3AcceptsBool_iff _).mp (checkAllFin_true crown_nfa3_ok.1 i)
    · rintro w (rfl | rfl | rfl)
      · intro h; have := (nfa3AcceptsBool_iff _).mpr h; rw [crown_nfa3_ok.2.1] at this; exact Bool.false_ne_true this
      · intro h; have := (nfa3AcceptsBool_iff _).mpr h; rw [crown_nfa3_ok.2.2.1] at this; exact Bool.false_ne_true this
      · intro h; have := (nfa3AcceptsBool_iff _).mpr h; rw [crown_nfa3_ok.2.2.2] at this; exact Bool.false_ne_true this
  refine ⟨?_, ?_, ?_, hrk2, hparikh, hc5.1, hc5.2, hnfa3,
          theorem_nfa_compiles_to_nonneg K nfa3_NestL873 W5_NestL873 B5_NestL873 hnfa3⟩
  · rintro w ⟨i, rfl⟩
    have hi := hrow i
    simp only [Bool.and_eq_true] at hi
    exact ⟨validWord_of_bool hi.1, inPd_of_isInPdBool hi.2⟩
  · rintro w (rfl | rfl | rfl)
    · exact ⟨validWord_of_bool hc.1.1.1.1.1.1.1.1.2, not_inPd_of_isNotInPdBool hc.1.1.1.1.1.1.1.2⟩
    · exact ⟨validWord_of_bool hc.1.1.1.1.1.1.2, not_inPd_of_isNotInPdBool hc.1.1.1.1.1.2⟩
    · exact ⟨validWord_of_bool hc.1.1.1.1.2, not_inPd_of_isNotInPdBool hc.1.1.1.2⟩
  · exact ⟨not_inPd_of_isNotInPdBool hc.1.1.2, not_inPd_of_isNotInPdBool hc.1.2, not_inPd_of_isNotInPdBool hc.2⟩


-- ============================================================================
-- SECTION 5: UNIFIED TRACK 48E MASTER THEOREM
-- ============================================================================

/-- `[机证]` Track 48E Master Theorem:
    Combines simultaneously over EVERY `OrderedFieldK K`:
      1. Universal arbitrary-`m` parametric `K_m → ∞` lower bound inside `P_d` (`m ≤ r_K ≤ r_+ = r_NFA`),
      2. Certified concrete reachable closed-UTLC clique ladder `K_4, K_5, K_6, K_7` from `T_swap(6,8,10,12)`,
      3. Complete `C_5` orientation dichotomy (Type-III forces `r_K ≥ 3`, certified on Step-794 `t_c5`),
      4. FIRST real closed-UTLC reachable strict separation `r_K(W_5; B_5) = 2 < 3 = r_+(W_5; B_5) = r_NFA(W_5; B_5)`
         certified on Step-873 `nest_L_k3_d4`! -/
theorem track48e_master (K : Type) [OrderedFieldK K] :
    (∀ m : Nat, ∀ r < m, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep (WposParam m) (BnegParam m)) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep (WposTri k4U k4V) (BnegTri k4U k4V)) ∧
    (∀ r < 5, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep (WposTri k5U k5V) (BnegTri k5U k5V)) ∧
    (∀ r < 6, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep (WposTri k6U k6V) (BnegTri k6U k6V)) ∧
    (∀ r < 7, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep (WposTri k7U k7V) (BnegTri k7U k7V)) ∧
    (∀ rep : LinearRep K 2, ¬ SignedPromiseCertifies rep W5_Type3 B5_Type3) ∧
    (SignedPromiseCertifies (parikhRep2 K) W5_NestL873 B5_NestL873 ∧
     (∀ nn : NonNegLinearRep K 2, ¬ NonNegPromiseCertifies nn W5_NestL873 B5_NestL873) ∧
     NFAPromiseCertifies nfa3_NestL873 W5_NestL873 B5_NestL873) :=
  ⟨fun m => (theorem_parametric_Pd_Km_unbounded K m).2.2.1,
   (theorem_Tswap_d6_reachable_K4_rank_ge_4 K).2.2.1,
   (theorem_Tswap_d8_reachable_K5_rank_ge_5 K).2.2.1,
   (theorem_Tswap_d10_reachable_K6_rank_ge_6 K).2.2.1,
   (theorem_Tswap_d12_reachable_K7_rank_ge_7 K).2.2.1,
   (theorem_t_c5_step794_reachable_type3_C5_rank_ge_3 K).2.2.2.1,
   ⟨(theorem_nestL_step873_reachable_C5_strict_rank_separation K).2.2.2.2.1,
    (theorem_nestL_step873_reachable_C5_strict_rank_separation K).2.2.2.2.2.1,
    (theorem_nestL_step873_reachable_C5_strict_rank_separation K).2.2.2.2.2.2.2.1⟩⟩

end Track48E
