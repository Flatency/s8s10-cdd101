/-
  Track 46E:
    Part 1 — Reachable-Only Promise Rank Separation r_K(W_pos; B_neg) < r_+(W_pos; B_neg)
             Inside the Timestamped Word Monoid P_d:
               * Full P_d obeys the Ferrers property (hence NO direct 4x4 M_4 can embed
                 with all 16 entries specified inside (W_pos ⊆ P_d, B_neg ⊆ Σ_d^* \ P_d)).
               * Dropping all-word safety to a finite non-right-closed promise (W_pos, B_neg)
                 BREAKS 45C's collapse via incomplete-Ferrers non-perfect conflict graphs:
                   - Fixed 2-letter Σ_2 C_5 witness:   r_K ≤ 2 < 3 ≤ r_+ = r_NFA
                   - Length-2 Σ_6 5-wheel W_5 witness: r_K ≤ 3 < 4 ≤ r_+ = r_NFA
                   - Unbounded Σ_{5k} k-fold join:     r_K ≤ 2k < 3k ≤ r_+ = r_NFA (∀ k ≥ 1)
    Part 2 — Concrete Closed-UTLC Active-Front Boolean Gate & Shared-DAG Circuit Witnesses
             for Interface 2 (COMM direction) & Interface 3 (ANN/COMM) + QBF Lifting Obstructions.

  Standalone Init-only Lean 4.24.0 formalization (zero external dependencies, zero placeholders).
-/

namespace Track46E

-- ============================================================================
-- SECTION 1: EXACT TIMESTAMPED STACK SEMANTICS, ORDER LAWS & FERRERS PROPERTY
-- ============================================================================

abbrev Stack := List Nat

/-- Valid timestamp stacks: non-empty lists of natural numbers ending in `0`,
    with every contiguous positive run weakly decreasing. -/
def ValidStack : Stack → Prop
  | [] => False
  | [0] => True
  | [_ + 1] => False
  | 0 :: rest => ValidStack rest
  | (h + 1) :: t :: rest => t ≤ h + 1 ∧ ValidStack (t :: rest)

/-- Strict point order `pt(s1) < pt(s2)`: smaller symbol = LARGER point;
    sentinel `[]` is +∞ (smallest point). -/
def ptLt : Stack → Stack → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | a :: as, b :: bs => b < a ∨ (a = b ∧ ptLt as bs)

def ptLe (s1 s2 : Stack) : Prop := s1 = s2 ∨ ptLt s1 s2

def inPdStack (s : Stack) : Prop := ptLe [0] s

/-- Executable 3-way stack comparison (`-1` if s1 < s2, `0` if equal, `+1` if s1 > s2). -/
def stackCmp : Stack → Stack → Int
  | [], [] => 0
  | [], _ :: _ => -1
  | _ :: _, [] => 1
  | a :: as, b :: bs =>
      if b < a then -1
      else if a < b then 1
      else stackCmp as bs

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

theorem ptLe_total (s1 s2 : Stack) : ptLe s1 s2 ∨ ptLe s2 s1 := by
  rcases ptLt_trichotomy s1 s2 with h | h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem ptLt_not_ptLe {s1 s2 : Stack} (h : ptLt s1 s2) : ¬ ptLe s2 s1 := by
  intro hle
  rcases hle with rfl | h2
  · exact ptLt_irrefl _ h
  · exact ptLt_irrefl _ (ptLt_trans h h2)

theorem inPdStack_iff_head_zero {s : Stack} (hv : ValidStack s) :
    inPdStack s ↔ ∃ rest, s = 0 :: rest := by
  constructor
  · intro h
    cases s with
    | nil => exact False.elim hv
    | cons a rest =>
      cases a with
      | zero => exact ⟨rest, rfl⟩
      | succ k =>
        rcases h with heq | hlt
        · injection heq with h0; omega
        · rcases hlt with h0 | ⟨h0, _⟩ <;> omega
  · rintro ⟨rest, rfl⟩
    cases rest with
    | nil => exact Or.inl rfl
    | cons b bs => exact Or.inr (Or.inr ⟨rfl, trivial⟩)

/-- Atomic positive timestamp action X_e (e ≥ 1). -/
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

/-- Atomic inverse timestamp action X_e^{-1} (e ≥ 1). -/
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

/-- Signed timestamp letter: `pos e` = `X_e`, `neg e` = `X_e^{-1}`. -/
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

/-- Full `P_d` satisfies the Ferrers property! -/
theorem theorem_Pd_satisfies_ferrers {u1 u2 v1 v2 : Word}
    (hu1 : ValidWord u1) (hu2 : ValidWord u2) (hv1 : ValidWord v1) (hv2 : ValidWord v2)
    (h11 : inPd (u1 ++ v1)) (h22 : inPd (u2 ++ v2)) :
    inPd (u1 ++ v2) ∨ inPd (u2 ++ v1) := by
  unfold inPd at *
  rw [evalWord_append] at h11 h22 ⊢
  rw [evalWord_append]
  have hsu1 : ValidStack (evalWord u1 [0]) := evalWord_valid hu1 trivial
  have hsu2 : ValidStack (evalWord u2 [0]) := evalWord_valid hu2 trivial
  rcases ptLe_total (evalWord u1 [0]) (evalWord u2 [0]) with hle | hle
  · right; exact ptLe_trans h11 (evalWord_mono hv1 hsu1 hsu2 hle)
  · left; exact ptLe_trans h22 (evalWord_mono hv2 hsu2 hsu1 hle)

/-- Classic 4×4 cyclic slack matrix `M4` indicator. -/
def M4Bool (i j : Fin 4) : Bool :=
  (i.val = j.val) || ((i.val + 1) % 4 = j.val)

/-- `[机证]` + `[证伪]` Sharp Ferrers Obstruction for Direct `M4` Embedding:
    NO four valid prefixes `u_0..u_3` and four valid suffixes `v_0..v_3` can realize
    ALL 16 entries of `M4` inside a `P_d`-promise `(W_pos ⊆ P_d, B_neg ⊆ Σ_d^* \ P_d)`,
    because `(0,0),(2,2) ∈ P_d` and `(0,2),(2,0) ∉ P_d` violates `theorem_Pd_satisfies_ferrers`!
    This pinpoints WHY incomplete-Ferrers non-perfect conflict graphs (`C_5`, `W_5`, joins)
    are the exact structural mechanism breaking `45C`'s collapse under promise safety. -/
theorem theorem_no_direct_M4_in_Pd_promise
    (u v : Fin 4 → Word)
    (hu : ∀ i, ValidWord (u i)) (hv : ∀ j, ValidWord (v j))
    (hpos : ∀ i j, M4Bool i j = true → inPd (u i ++ v j))
    (hneg : ∀ i j, M4Bool i j = false → ¬ inPd (u i ++ v j)) : False := by
  have h00 : inPd (u 0 ++ v 0) := hpos 0 0 (by decide)
  have h22 : inPd (u 2 ++ v 2) := hpos 2 2 (by decide)
  have h02 : ¬ inPd (u 0 ++ v 2) := hneg 0 2 (by decide)
  have h20 : ¬ inPd (u 2 ++ v 0) := hneg 2 0 (by decide)
  rcases theorem_Pd_satisfies_ferrers (hu 0) (hu 2) (hv 0) (hv 2) h00 h22 with h | h
  · exact h02 h
  · exact h20 h


-- ============================================================================
-- SECTION 2: ABSTRACT ORDERED FIELDS, PROMISE REPS & CHROMATIC LOWER BOUND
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
  have h : add (neg a) (neg (neg a)) = zero := add_neg (neg a)
  have h2 := congrArg (add a) h
  rw [← add_assoc, add_neg, zero_add, add_zero] at h2
  exact h2

theorem neg_zero : neg (zero : K) = zero := by
  have h := add_neg (zero : K)
  rw [zero_add] at h; exact h

/-- Finite sum `∑_{i : Fin n} f i`. -/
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

/-- Single non-zero term lemma for `sumFin`. -/
theorem sumFin_single : ∀ (n : Nat) (k : Fin n) (f : Fin n → K),
    (∀ i, i ≠ k → f i = zero) → sumFin n f = f k
  | 0, k, _, _ => Fin.elim0 k
  | n + 1, k, f, h => by
      cases k using Fin.cases with
      | zero =>
        simp only [sumFin]
        have hrest : sumFin n (fun i => f i.succ) = zero := by
          rw [sumFin_ext n _ (fun _ => zero) (fun i => h i.succ (Fin.succ_ne_zero i))]
          exact sumFin_zero n
        rw [hrest, add_zero]
        rfl
      | succ k' =>
        simp only [sumFin]
        have h0 : f ⟨0, Nat.zero_lt_succ n⟩ = zero := h ⟨0, Nat.zero_lt_succ n⟩ (Fin.succ_ne_zero k').symm
        rw [h0, zero_add]
        exact sumFin_single n k' (fun i => f i.succ) (fun i hi => h i.succ (fun heq => hi (Fin.succ_inj.mp heq)))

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

end FieldK

/-- Ordered field extending `FieldK K` (e.g., ℚ or ℝ). -/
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

def lt (a b : K) : Prop := le a b ∧ a ≠ b

theorem zero_lt_one : lt (FieldK.zero : K) FieldK.one :=
  ⟨zero_le_one, FieldK.zero_ne_one⟩

theorem mul_pos {a b : K} (ha : lt FieldK.zero a) (hb : lt FieldK.zero b) :
    lt FieldK.zero (FieldK.mul a b) := by
  refine ⟨mul_nonneg ha.1 hb.1, ?_⟩
  intro heq
  have ha_nz : a ≠ FieldK.zero := fun h => ha.2 h.symm
  have h1 := congrArg (FieldK.mul (FieldK.inv a)) heq
  rw [FieldK.mul_zero, ← FieldK.mul_assoc, FieldK.inv_mul_cancel ha_nz, FieldK.one_mul] at h1
  exact hb.2 h1

theorem add_pos_nonneg {a b : K} (ha : lt FieldK.zero a) (hb : le FieldK.zero b) :
    lt FieldK.zero (FieldK.add a b) := by
  have hle : le FieldK.zero (FieldK.add a b) := by
    have := add_le_add ha.1 hb; rwa [FieldK.zero_add] at this
  refine ⟨hle, ?_⟩
  intro heq
  have h1 : le a (FieldK.add a b) := by
    have := add_le_add (le_refl a) hb; rwa [FieldK.add_zero] at this
  rw [← heq] at h1
  exact ha.2 (le_antisymm ha.1 h1)

theorem sumFin_nonneg : ∀ {n : Nat} {f : Fin n → K},
    (∀ i, le FieldK.zero (f i)) → le FieldK.zero (FieldK.sumFin n f)
  | 0, _, _ => le_refl _
  | n + 1, f, hf => by
      simp only [FieldK.sumFin]
      have h := add_le_add (hf ⟨0, Nat.zero_lt_succ n⟩) (sumFin_nonneg (fun i => hf i.succ))
      rwa [FieldK.zero_add] at h

theorem sumFin_pos_of_exists : ∀ {n : Nat} {f : Fin n → K},
    (∀ i, le FieldK.zero (f i)) → (∃ k, lt FieldK.zero (f k)) →
    lt FieldK.zero (FieldK.sumFin n f)
  | 0, _, _, ⟨k, _⟩ => Fin.elim0 k
  | n + 1, f, hf, ⟨k, hk⟩ => by
      simp only [FieldK.sumFin]
      cases k using Fin.cases with
      | zero => exact add_pos_nonneg hk (sumFin_nonneg (fun i => hf i.succ))
      | succ k' =>
        rw [FieldK.add_comm]
        exact add_pos_nonneg
          (sumFin_pos_of_exists (fun i => hf i.succ) ⟨k', hk⟩)
          (hf ⟨0, Nat.zero_lt_succ n⟩)

theorem exists_pos_of_sumFin_pos : ∀ {n : Nat} {f : Fin n → K},
    (∀ i, le FieldK.zero (f i)) → lt FieldK.zero (FieldK.sumFin n f) →
    ∃ k, lt FieldK.zero (f k)
  | 0, _, _, hpos => False.elim (hpos.2 rfl)
  | n + 1, f, hf, hpos => by
      simp only [FieldK.sumFin] at hpos
      by_cases h0 : f ⟨0, Nat.zero_lt_succ n⟩ = FieldK.zero
      · rw [h0, FieldK.zero_add] at hpos
        rcases exists_pos_of_sumFin_pos (fun i => hf i.succ) hpos with ⟨k', hk'⟩
        exact ⟨k'.succ, hk'⟩
      · exact ⟨⟨0, Nat.zero_lt_succ n⟩, hf ⟨0, Nat.zero_lt_succ n⟩, fun h => h0 h.symm⟩

end OrderedFieldK

/-- An `r`-dimensional signed weighted finite automaton (`LinearRep K r`) over `Σ^*`. -/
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

/-- Non-negative `r`-dimensional representation over an ordered field `K`. -/
structure NonNegLinearRep (K : Type) [OrderedFieldK K] (r : Nat) where
  rep : LinearRep K r
  alpha_nonneg : ∀ i, OrderedFieldK.le FieldK.zero (rep.alpha i)
  mat_nonneg : ∀ a i j, OrderedFieldK.le FieldK.zero (rep.mat a i j)
  omega_nonneg : ∀ i, OrderedFieldK.le FieldK.zero (rep.omega i)

theorem vecMat_nonneg {K : Type} [OrderedFieldK K] {r : Nat}
    {v : Fin r → K} {M : Fin r → Fin r → K}
    (hv : ∀ i, OrderedFieldK.le FieldK.zero (v i))
    (hM : ∀ i j, OrderedFieldK.le FieldK.zero (M i j)) (j : Fin r) :
    OrderedFieldK.le FieldK.zero (FieldK.vecMat v M j) :=
  OrderedFieldK.sumFin_nonneg (fun i => OrderedFieldK.mul_nonneg (hv i) (hM i j))

theorem matVec_nonneg {K : Type} [OrderedFieldK K] {r : Nat}
    {M : Fin r → Fin r → K} {v : Fin r → K}
    (hM : ∀ i j, OrderedFieldK.le FieldK.zero (M i j))
    (hv : ∀ j, OrderedFieldK.le FieldK.zero (v j)) (i : Fin r) :
    OrderedFieldK.le FieldK.zero (FieldK.matVec M v i) :=
  OrderedFieldK.sumFin_nonneg (fun j => OrderedFieldK.mul_nonneg (hM i j) (hv j))

theorem fwdVec_nonneg {K : Type} [OrderedFieldK K] {r : Nat}
    (nn : NonNegLinearRep K r) : ∀ (u : Word) (i : Fin r),
    OrderedFieldK.le FieldK.zero (fwdVec nn.rep u i) := by
  have haux : ∀ (u : Word) (vec : Fin r → K),
      (∀ i, OrderedFieldK.le FieldK.zero (vec i)) →
      ∀ j, OrderedFieldK.le FieldK.zero (fwdVec { nn.rep with alpha := vec } u j) := by
    intro u
    induction u with
    | nil => intro vec hvec j; exact hvec j
    | cons a rest ih =>
      intro vec hvec j
      exact ih (FieldK.vecMat vec (nn.rep.mat a)) (vecMat_nonneg hvec (nn.mat_nonneg a)) j
  intro u i
  exact haux u nn.rep.alpha nn.alpha_nonneg i

theorem bwdVec_nonneg {K : Type} [OrderedFieldK K] {r : Nat}
    (nn : NonNegLinearRep K r) : ∀ (v : Word) (i : Fin r),
    OrderedFieldK.le FieldK.zero (bwdVec nn.rep v i) := by
  intro v
  induction v with
  | nil => exact nn.omega_nonneg
  | cons a rest ih =>
    intro i
    exact matVec_nonneg (nn.mat_nonneg a) ih i

/-- Promise-safe NFA with `r` states. -/
structure PromiseSafeNFA (r : Nat) where
  init : Fin r → Prop
  accept : Fin r → Prop
  trans : Fin r → SignedLetter → Fin r → Prop

def nfaRun {r : Nat} (A : PromiseSafeNFA r) : Fin r → Word → Fin r → Prop
  | q, [], q' => q = q'
  | q, a :: rest, q' => ∃ q1, A.trans q a q1 ∧ nfaRun A q1 rest q'

def nfaAccepts {r : Nat} (A : PromiseSafeNFA r) (w : Word) : Prop :=
  ∃ q0 qf, A.init q0 ∧ nfaRun A q0 w qf ∧ A.accept qf

/-- Promise certification predicates for `(W_pos, B_neg)`. -/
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

section NonNegIffNFA
open Classical

/-- `[机证]` Over every ordered field `K`, an `r`-dimensional `NonNegLinearRep K r` certifies
    a promise `(W_pos, B_neg)` iff an `r`-state `PromiseSafeNFA r` certifies `(W_pos, B_neg)`!
    Hence `r_+(W_pos; B_neg) = r_NFA(W_pos; B_neg)` for EVERY promise. -/
theorem theorem_nonneg_promise_iff_nfa (K : Type) [OrderedFieldK K] (r : Nat)
    (W_pos B_neg : Word → Prop) :
    (∃ nn : NonNegLinearRep K r, NonNegPromiseCertifies nn W_pos B_neg) ↔
    (∃ A : PromiseSafeNFA r, NFAPromiseCertifies A W_pos B_neg) := by
  constructor
  · rintro ⟨nn, hpos, hneg⟩
    let A : PromiseSafeNFA r := {
      init := fun q => OrderedFieldK.lt FieldK.zero (nn.rep.alpha q)
      accept := fun q => OrderedFieldK.lt FieldK.zero (nn.rep.omega q)
      trans := fun q a q' => OrderedFieldK.lt FieldK.zero (nn.rep.mat a q q')
    }
    -- Helper: `fwdVec nn.rep u q > 0 ↔ ∃ q0, A.init q0 ∧ nfaRun A q0 u q`
    have hfwd_pos : ∀ (u : Word) (vec : Fin r → K),
        (∀ i, OrderedFieldK.le FieldK.zero (vec i)) →
        ∀ q, OrderedFieldK.lt FieldK.zero (fwdVec { nn.rep with alpha := vec } u q) ↔
             ∃ q0, OrderedFieldK.lt FieldK.zero (vec q0) ∧ nfaRun A q0 u q := by
      intro u
      induction u with
      | nil =>
        intro vec _ q
        constructor
        · intro h; exact ⟨q, h, rfl⟩
        · rintro ⟨q0, h0, rfl⟩; exact h0
      | cons a rest ih =>
        intro vec hvec q
        change OrderedFieldK.lt FieldK.zero
            (fwdVec { nn.rep with alpha := FieldK.vecMat vec (nn.rep.mat a) } rest q) ↔ _
        rw [ih (FieldK.vecMat vec (nn.rep.mat a)) (vecMat_nonneg hvec (nn.mat_nonneg a)) q]
        constructor
        · rintro ⟨q1, hq1pos, hrun⟩
          rcases OrderedFieldK.exists_pos_of_sumFin_pos
              (fun i => OrderedFieldK.mul_nonneg (hvec i) (nn.mat_nonneg a i q1)) hq1pos with ⟨q0, hprod⟩
          have hv0 : OrderedFieldK.lt FieldK.zero (vec q0) :=
            ⟨hvec q0, fun h => hprod.2 (by rw [← h, FieldK.zero_mul])⟩
          have hm0 : OrderedFieldK.lt FieldK.zero (nn.rep.mat a q0 q1) :=
            ⟨nn.mat_nonneg a q0 q1, fun h => hprod.2 (by rw [← h, FieldK.mul_zero])⟩
          exact ⟨q0, hv0, q1, hm0, hrun⟩
        · rintro ⟨q0, hv0, q1, hm0, hrun⟩
          refine ⟨q1, ?_, hrun⟩
          exact OrderedFieldK.sumFin_pos_of_exists
            (fun i => OrderedFieldK.mul_nonneg (hvec i) (nn.mat_nonneg a i q1))
            ⟨q0, OrderedFieldK.mul_pos hv0 hm0⟩
    have heval_iff : ∀ w, OrderedFieldK.lt FieldK.zero (evalRep nn.rep w) ↔ nfaAccepts A w := by
      intro w
      unfold evalRep FieldK.dot nfaAccepts
      constructor
      · intro hlt
        rcases OrderedFieldK.exists_pos_of_sumFin_pos
            (fun q => OrderedFieldK.mul_nonneg (fwdVec_nonneg nn w q) (nn.omega_nonneg q)) hlt with ⟨qf, hprod⟩
        have hfpos : OrderedFieldK.lt FieldK.zero (fwdVec nn.rep w qf) :=
          ⟨fwdVec_nonneg nn w qf, fun h => hprod.2 (by rw [← h, FieldK.zero_mul])⟩
        have hopos : OrderedFieldK.lt FieldK.zero (nn.rep.omega qf) :=
          ⟨nn.omega_nonneg qf, fun h => hprod.2 (by rw [← h, FieldK.mul_zero])⟩
        rcases (hfwd_pos w nn.rep.alpha nn.alpha_nonneg qf).mp hfpos with ⟨q0, hinit, hrun⟩
        exact ⟨q0, qf, hinit, hrun, hopos⟩
      · rintro ⟨q0, qf, hinit, hrun, hacc⟩
        have hfpos : OrderedFieldK.lt FieldK.zero (fwdVec nn.rep w qf) :=
          (hfwd_pos w nn.rep.alpha nn.alpha_nonneg qf).mpr ⟨q0, hinit, hrun⟩
        exact OrderedFieldK.sumFin_pos_of_exists
          (fun q => OrderedFieldK.mul_nonneg (fwdVec_nonneg nn w q) (nn.omega_nonneg q))
          ⟨qf, OrderedFieldK.mul_pos hfpos hacc⟩
    refine ⟨A, ?_, ?_⟩
    · intro w hw
      have hnz := hpos w hw
      have hle : OrderedFieldK.le FieldK.zero (evalRep nn.rep w) :=
        OrderedFieldK.sumFin_nonneg (fun q => OrderedFieldK.mul_nonneg (fwdVec_nonneg nn w q) (nn.omega_nonneg q))
      exact (heval_iff w).mp ⟨hle, fun h => hnz h.symm⟩
    · intro w hw hacc
      have hlt := (heval_iff w).mpr hacc
      exact hlt.2 (hneg w hw).symm
  · rintro ⟨A, hpos, hneg⟩
    let ind : Prop → K := fun P => if P then FieldK.one else FieldK.zero
    have hind_nn : ∀ P, OrderedFieldK.le FieldK.zero (ind P) := by
      intro P; unfold ind; split
      · exact OrderedFieldK.zero_le_one
      · exact OrderedFieldK.le_refl _
    let nn : NonNegLinearRep K r := {
      rep := {
        alpha := fun q => ind (A.init q)
        mat := fun a q q' => ind (A.trans q a q')
        omega := fun q => ind (A.accept q)
      }
      alpha_nonneg := fun q => hind_nn _
      mat_nonneg := fun a q q' => hind_nn _
      omega_nonneg := fun q => hind_nn _
    }
    have hfwd_pos : ∀ (u : Word) (vec : Fin r → K),
        (∀ i, OrderedFieldK.le FieldK.zero (vec i)) →
        ∀ q, OrderedFieldK.lt FieldK.zero (fwdVec { nn.rep with alpha := vec } u q) ↔
             ∃ q0, OrderedFieldK.lt FieldK.zero (vec q0) ∧ nfaRun A q0 u q := by
      intro u
      induction u with
      | nil =>
        intro vec _ q
        constructor
        · intro h; exact ⟨q, h, rfl⟩
        · rintro ⟨q0, h0, rfl⟩; exact h0
      | cons a rest ih =>
        intro vec hvec q
        change OrderedFieldK.lt FieldK.zero
            (fwdVec { nn.rep with alpha := FieldK.vecMat vec (nn.rep.mat a) } rest q) ↔ _
        rw [ih (FieldK.vecMat vec (nn.rep.mat a)) (vecMat_nonneg hvec (nn.mat_nonneg a)) q]
        constructor
        · rintro ⟨q1, hq1pos, hrun⟩
          rcases OrderedFieldK.exists_pos_of_sumFin_pos
              (fun i => OrderedFieldK.mul_nonneg (hvec i) (nn.mat_nonneg a i q1)) hq1pos with ⟨q0, hprod⟩
          have hv0 : OrderedFieldK.lt FieldK.zero (vec q0) :=
            ⟨hvec q0, fun h => hprod.2 (by rw [← h, FieldK.zero_mul])⟩
          have htr : A.trans q0 a q1 := by
            apply Classical.byContradiction
            intro hnot
            have h0 : nn.rep.mat a q0 q1 = FieldK.zero := if_neg hnot
            exact hprod.2 (by rw [h0, FieldK.mul_zero])
          exact ⟨q0, hv0, q1, htr, hrun⟩
        · rintro ⟨q0, hv0, q1, htr, hrun⟩
          refine ⟨q1, ?_, hrun⟩
          have hm1 : OrderedFieldK.lt FieldK.zero (nn.rep.mat a q0 q1) := by
            change OrderedFieldK.lt FieldK.zero (if A.trans q0 a q1 then FieldK.one else FieldK.zero)
            rw [if_pos htr]; exact OrderedFieldK.zero_lt_one
          exact OrderedFieldK.sumFin_pos_of_exists
            (fun i => OrderedFieldK.mul_nonneg (hvec i) (nn.mat_nonneg a i q1))
            ⟨q0, OrderedFieldK.mul_pos hv0 hm1⟩
    have hinit_pos : ∀ q0, OrderedFieldK.lt FieldK.zero (nn.rep.alpha q0) ↔ A.init q0 := by
      intro q0; constructor
      · intro h; apply Classical.byContradiction; intro hn; exact h.2 (if_neg hn).symm
      · intro h; change OrderedFieldK.lt FieldK.zero (if A.init q0 then FieldK.one else FieldK.zero)
        rw [if_pos h]; exact OrderedFieldK.zero_lt_one
    have hacc_pos : ∀ qf, OrderedFieldK.lt FieldK.zero (nn.rep.omega qf) ↔ A.accept qf := by
      intro qf; constructor
      · intro h; apply Classical.byContradiction; intro hn; exact h.2 (if_neg hn).symm
      · intro h; change OrderedFieldK.lt FieldK.zero (if A.accept qf then FieldK.one else FieldK.zero)
        rw [if_pos h]; exact OrderedFieldK.zero_lt_one
    refine ⟨nn, ?_, ?_⟩
    · intro w hw
      rcases hpos w hw with ⟨q0, qf, hi, hr, ha⟩
      have hfpos : OrderedFieldK.lt FieldK.zero (fwdVec nn.rep w qf) :=
        (hfwd_pos w nn.rep.alpha nn.alpha_nonneg qf).mpr ⟨q0, (hinit_pos q0).mpr hi, hr⟩
      have hlt : OrderedFieldK.lt FieldK.zero (evalRep nn.rep w) :=
        OrderedFieldK.sumFin_pos_of_exists
          (fun q => OrderedFieldK.mul_nonneg (fwdVec_nonneg nn w q) (nn.omega_nonneg q))
          ⟨qf, OrderedFieldK.mul_pos hfpos ((hacc_pos qf).mpr ha)⟩
      exact fun h => hlt.2 h.symm
    · intro w hw
      have hle : OrderedFieldK.le FieldK.zero (evalRep nn.rep w) :=
        OrderedFieldK.sumFin_nonneg (fun q => OrderedFieldK.mul_nonneg (fwdVec_nonneg nn w q) (nn.omega_nonneg q))
      apply Classical.byContradiction
      intro hnz
      have hlt : OrderedFieldK.lt FieldK.zero (evalRep nn.rep w) := ⟨hle, fun h => hnz h.symm⟩
      rcases OrderedFieldK.exists_pos_of_sumFin_pos
          (fun q => OrderedFieldK.mul_nonneg (fwdVec_nonneg nn w q) (nn.omega_nonneg q)) hlt with ⟨qf, hprod⟩
      have hfpos : OrderedFieldK.lt FieldK.zero (fwdVec nn.rep w qf) :=
        ⟨fwdVec_nonneg nn w qf, fun h => hprod.2 (by rw [← h, FieldK.zero_mul])⟩
      have hopos : OrderedFieldK.lt FieldK.zero (nn.rep.omega qf) :=
        ⟨nn.omega_nonneg qf, fun h => hprod.2 (by rw [← h, FieldK.mul_zero])⟩
      rcases (hfwd_pos w nn.rep.alpha nn.alpha_nonneg qf).mp hfpos with ⟨q0, hi0, hr⟩
      exact hneg w hw ⟨q0, qf, (hinit_pos q0).mp hi0, hr, (hacc_pos qf).mp hopos⟩

/-- `[机证]` Universal Graph-Coloring Lower Bound for Non-Negative Promise Rank:
    If `n` positive words `u i ++ v i ∈ W_pos` have conflict edges `E i j → u i ++ v j ∈ B_neg`,
    then ANY `r`-dimensional `NonNegLinearRep K r` certifying `(W_pos, B_neg)` induces a
    proper `r`-coloring `c : Fin n → Fin r` of `(Fin n, E)`! -/
theorem theorem_nonneg_promise_ge_chromatic (K : Type) [OrderedFieldK K]
    {r n : Nat} (nn : NonNegLinearRep K r)
    (W_pos B_neg : Word → Prop)
    (u v : Fin n → Word) (E : Fin n → Fin n → Prop)
    (hcert : NonNegPromiseCertifies nn W_pos B_neg)
    (hdiag : ∀ i, W_pos (u i ++ v i))
    (hedge : ∀ i j, E i j → B_neg (u i ++ v j)) :
    ∃ c : Fin n → Fin r, ∀ i j, E i j → c i ≠ c j := by
  have hex : ∀ i : Fin n, ∃ k : Fin r,
      OrderedFieldK.lt FieldK.zero (fwdVec nn.rep (u i) k) ∧
      OrderedFieldK.lt FieldK.zero (bwdVec nn.rep (v i) k) := by
    intro i
    have hnz : evalRep nn.rep (u i ++ v i) ≠ FieldK.zero := hcert.1 _ (hdiag i)
    rw [evalRep_split] at hnz
    have hnn : ∀ k, OrderedFieldK.le FieldK.zero
        (FieldK.mul (fwdVec nn.rep (u i) k) (bwdVec nn.rep (v i) k)) :=
      fun k => OrderedFieldK.mul_nonneg (fwdVec_nonneg nn (u i) k) (bwdVec_nonneg nn (v i) k)
    have hpos : OrderedFieldK.lt FieldK.zero (FieldK.dot (fwdVec nn.rep (u i)) (bwdVec nn.rep (v i))) :=
      ⟨OrderedFieldK.sumFin_nonneg hnn, fun h => hnz h.symm⟩
    rcases OrderedFieldK.exists_pos_of_sumFin_pos hnn hpos with ⟨k, hk⟩
    refine ⟨k, ⟨fwdVec_nonneg nn (u i) k, fun h => hk.2 (by rw [← h, FieldK.zero_mul])⟩,
               ⟨bwdVec_nonneg nn (v i) k, fun h => hk.2 (by rw [← h, FieldK.mul_zero])⟩⟩
  let c : Fin n → Fin r := fun i => Classical.choose (hex i)
  have hc : ∀ i, OrderedFieldK.lt FieldK.zero (fwdVec nn.rep (u i) (c i)) ∧
                 OrderedFieldK.lt FieldK.zero (bwdVec nn.rep (v i) (c i)) :=
    fun i => Classical.choose_spec (hex i)
  refine ⟨c, ?_⟩
  intro i j hij heq
  have hzero : evalRep nn.rep (u i ++ v j) = FieldK.zero := hcert.2 _ (hedge i j hij)
  rw [evalRep_split] at hzero
  have hnn : ∀ k, OrderedFieldK.le FieldK.zero
      (FieldK.mul (fwdVec nn.rep (u i) k) (bwdVec nn.rep (v j) k)) :=
    fun k => OrderedFieldK.mul_nonneg (fwdVec_nonneg nn (u i) k) (bwdVec_nonneg nn (v j) k)
  have hterm : OrderedFieldK.lt FieldK.zero
      (FieldK.mul (fwdVec nn.rep (u i) (c i)) (bwdVec nn.rep (v j) (c i))) := by
    have hbj : OrderedFieldK.lt FieldK.zero (bwdVec nn.rep (v j) (c i)) := by
      rw [heq]; exact (hc j).2
    exact OrderedFieldK.mul_pos (hc i).1 hbj
  have hpos := OrderedFieldK.sumFin_pos_of_exists hnn ⟨c i, hterm⟩
  exact hpos.2 hzero.symm

end NonNegIffNFA


-- ============================================================================
-- SECTION 3: PART 1 CROWN JEWELS — PROMISE-SAFETY NON-FERRERS SEPARATIONS
-- ============================================================================

/-- 5-cycle edge predicate (acyclic orientation `i < j`) on `Fin 5`: `0-1-3-4-2-0`. -/
def C5Edge (i j : Fin 5) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4)

theorem C5_not_2colorable : ¬ ∃ c : Fin 5 → Fin 2, ∀ i j, C5Edge i j → c i ≠ c j := by
  rintro ⟨c, hc⟩
  have h01 : c 0 ≠ c 1 := hc 0 1 (Or.inl ⟨rfl, rfl⟩)
  have h02 : c 0 ≠ c 2 := hc 0 2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h13 : c 1 ≠ c 3 := hc 1 3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h24 : c 2 ≠ c 4 := hc 2 4 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have h34 : c 3 ≠ c 4 := hc 3 4 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  have hv0 := (c 0).isLt; have hv1 := (c 1).isLt; have hv2 := (c 2).isLt
  have hv3 := (c 3).isLt; have hv4 := (c 4).isLt
  have ne01 : (c 0).val ≠ (c 1).val := fun h => h01 (Fin.ext h)
  have ne02 : (c 0).val ≠ (c 2).val := fun h => h02 (Fin.ext h)
  have ne13 : (c 1).val ≠ (c 3).val := fun h => h13 (Fin.ext h)
  have ne24 : (c 2).val ≠ (c 4).val := fun h => h24 (Fin.ext h)
  have ne34 : (c 3).val ≠ (c 4).val := fun h => h34 (Fin.ext h)
  omega

-- ----------------------------------------------------------------------------
-- 3A. FIXED 2-LETTER ALPHABET Σ_2 SEPARATION: r_K ≤ 2 < 3 ≤ r_+ = r_NFA
-- ----------------------------------------------------------------------------

def uS2 : Fin 5 → Word
  | ⟨0, _⟩ => [.pos 2, .pos 2, .pos 2]
  | ⟨1, _⟩ => [.pos 1, .pos 2, .pos 2]
  | ⟨2, _⟩ => [.pos 1, .pos 2, .pos 1]
  | ⟨3, _⟩ => [.pos 2, .pos 1, .pos 1]
  | ⟨4, _⟩ => [.pos 1, .pos 1]

def vS2 : Fin 5 → Word
  | ⟨0, _⟩ => [.neg 2, .neg 2, .neg 2]
  | ⟨1, _⟩ => [.neg 2, .neg 2, .neg 1]
  | ⟨2, _⟩ => [.neg 1, .neg 2, .neg 1]
  | ⟨3, _⟩ => [.neg 2]
  | ⟨4, _⟩ => [.neg 1, .neg 1]

def Wpos_S2_C5 (w : Word) : Prop := ∃ i : Fin 5, w = uS2 i ++ vS2 i
def Bneg_S2_C5 (w : Word) : Prop := ∃ i j : Fin 5, C5Edge i j ∧ w = uS2 i ++ vS2 j

theorem uS2_valid (i : Fin 5) : ValidWord (uS2 i) := by
  rcases i with ⟨iv, hiv⟩
  have hi5 : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 := by omega
  rcases hi5 with rfl | rfl | rfl | rfl | rfl <;>
  (intro a ha; simp [uS2] at ha;
   first
   | (rcases ha with rfl | rfl; all_goals simp [SignedLetter.valid])
   | (rcases ha with rfl | rfl | rfl; all_goals simp [SignedLetter.valid])
   | (subst ha; simp [SignedLetter.valid]))

theorem vS2_valid (j : Fin 5) : ValidWord (vS2 j) := by
  rcases j with ⟨jv, hjv⟩
  have hj5 : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4 := by omega
  rcases hj5 with rfl | rfl | rfl | rfl | rfl <;>
  (intro a ha; simp [vS2] at ha;
   first
   | (rcases ha with rfl | rfl; all_goals simp [SignedLetter.valid])
   | (rcases ha with rfl | rfl | rfl; all_goals simp [SignedLetter.valid])
   | (subst ha; simp [SignedLetter.valid]))

theorem validWord_append {u v : Word} (hu : ValidWord u) (hv : ValidWord v) : ValidWord (u ++ v) := by
  intro a ha
  rcases List.mem_append.mp ha with h1 | h2
  · exact hu a h1
  · exact hv a h2

theorem Wpos_S2_C5_in_Pd : ∀ w, Wpos_S2_C5 w → ValidWord w ∧ inPd w := by
  rintro w ⟨⟨i, hi⟩, rfl⟩
  have hval := validWord_append (uS2_valid ⟨i, hi⟩) (vS2_valid ⟨i, hi⟩)
  have hi5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hi5 with rfl | rfl | rfl | rfl | rfl <;> exact ⟨hval, Or.inl rfl⟩

theorem Bneg_S2_C5_not_in_Pd : ∀ w, Bneg_S2_C5 w → ValidWord w ∧ ¬ inPd w := by
  rintro w ⟨i, j, hedge, rfl⟩
  have hval := validWord_append (uS2_valid i) (vS2_valid j)
  rcases hedge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  exact ⟨hval, ptLt_not_ptLe (Or.inl (by decide))⟩

/-- Explicit 2-dimensional signed WFA over `Σ_2` realizing `(Wpos_S2_C5, Bneg_S2_C5)`
    over EVERY field `K`:
      `M_1 = [[-1,0],[0,-1]]`, `M_2 = [[0,1],[-1,-1]]`,
      `M_{-1} = [[-1,-1],[0,-1]]`, `M_{-2} = [[-1,-1],[1,0]]`, `α = ω = (1, 0)`. -/
def repS2_C5 (K : Type) [FieldK K] : LinearRep K 2 where
  alpha := fun i => if i.val = 0 then FieldK.one else FieldK.zero
  omega := fun i => if i.val = 0 then FieldK.one else FieldK.zero
  mat := fun a i j =>
    match a, i.val, j.val with
    | .pos 1, 0, 0 => FieldK.neg FieldK.one
    | .pos 1, 1, 1 => FieldK.neg FieldK.one
    | .pos 2, 0, 1 => FieldK.one
    | .pos 2, 1, 0 => FieldK.neg FieldK.one
    | .pos 2, 1, 1 => FieldK.neg FieldK.one
    | .neg 1, 0, 0 => FieldK.neg FieldK.one
    | .neg 1, 0, 1 => FieldK.neg FieldK.one
    | .neg 1, 1, 1 => FieldK.neg FieldK.one
    | .neg 2, 0, 0 => FieldK.neg FieldK.one
    | .neg 2, 0, 1 => FieldK.neg FieldK.one
    | .neg 2, 1, 0 => FieldK.one
    | _, _, _ => FieldK.zero

theorem repS2_C5_eval_one_pos (K : Type) [FieldK K] (i : Fin 5) :
    evalRep (repS2_C5 K) (uS2 i ++ vS2 i) = FieldK.one := by
  rcases i with ⟨iv, hiv⟩
  have hi5 : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 := by omega
  rcases hi5 with rfl | rfl | rfl | rfl | rfl <;>
  simp [evalRep, fwdVec, FieldK.dot, FieldK.vecMat, FieldK.sumFin, repS2_C5, uS2, vS2,
        FieldK.mul_zero, FieldK.mul_one, FieldK.mul_neg, FieldK.neg_neg, FieldK.neg_zero,
        FieldK.zero_add, FieldK.add_zero, FieldK.add_neg, FieldK.neg_add]

theorem repS2_C5_eval_zero_neg (K : Type) [FieldK K] {i j : Fin 5} (h : C5Edge i j) :
    evalRep (repS2_C5 K) (uS2 i ++ vS2 j) = FieldK.zero := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  simp [evalRep, fwdVec, FieldK.dot, FieldK.vecMat, FieldK.sumFin, repS2_C5, uS2, vS2,
        FieldK.mul_zero, FieldK.mul_one, FieldK.mul_neg, FieldK.neg_neg, FieldK.neg_zero,
        FieldK.zero_add, FieldK.add_zero, FieldK.add_neg, FieldK.neg_add]

/-- `[机证]` Fixed 2-Letter Alphabet `Σ_2` Promise-Safety Separation (`r_K ≤ 2 < 3 ≤ r_+`):
    Even over the SMALLEST non-trivial timestamp alphabet `Σ_2`, dropping all-word safety to
    a 5-word negative promise `(Wpos_S2_C5 ⊆ P_2, Bneg_S2_C5 ⊆ Σ_2^* \ P_2)` breaks `45C`'s
    collapse unconditionally over EVERY ordered field `K`! -/
theorem theorem_promise_signed_beats_nonneg_Sigma2_C5 (K : Type) [OrderedFieldK K] :
    (∀ w, Wpos_S2_C5 w → ValidWord w ∧ inPd w) ∧
    (∀ w, Bneg_S2_C5 w → ValidWord w ∧ ¬ inPd w) ∧
    SignedPromiseCertifies (repS2_C5 K) Wpos_S2_C5 Bneg_S2_C5 ∧
    (∀ nn : NonNegLinearRep K 2, ¬ NonNegPromiseCertifies nn Wpos_S2_C5 Bneg_S2_C5) ∧
    (∀ A : PromiseSafeNFA 2, ¬ NFAPromiseCertifies A Wpos_S2_C5 Bneg_S2_C5) := by
  refine ⟨Wpos_S2_C5_in_Pd, Bneg_S2_C5_not_in_Pd, ?_, ?_, ?_⟩
  · constructor
    · rintro w ⟨i, rfl⟩
      rw [repS2_C5_eval_one_pos K i]
      exact FieldK.zero_ne_one.symm
    · rintro w ⟨i, j, hij, rfl⟩
      exact repS2_C5_eval_zero_neg K hij
  · intro nn hcert
    exact C5_not_2colorable
      (theorem_nonneg_promise_ge_chromatic K nn Wpos_S2_C5 Bneg_S2_C5 uS2 vS2 C5Edge
        hcert (fun i => ⟨i, rfl⟩) (fun i j hij => ⟨i, j, hij, rfl⟩))
  · intro A hA
    have ⟨nn, hnn⟩ := (theorem_nonneg_promise_iff_nfa K 2 Wpos_S2_C5 Bneg_S2_C5).mpr ⟨A, hA⟩
    exact C5_not_2colorable
      (theorem_nonneg_promise_ge_chromatic K nn Wpos_S2_C5 Bneg_S2_C5 uS2 vS2 C5Edge
        hnn (fun i => ⟨i, rfl⟩) (fun i j hij => ⟨i, j, hij, rfl⟩))

-- ----------------------------------------------------------------------------
-- 3B. PART 1 HEADLINE: 5-WHEEL W_5 IN Σ_6 — EXACT r_K ≤ 3 < 4 ≤ r_+ = r_NFA
-- ----------------------------------------------------------------------------

/-- Length-2 concrete timestamp words in `Σ_6^*`: `uW5 i = [X_{6-i}]`, `vW5 j = [X_{6-j}^{-1}]`. -/
def uW5 (i : Fin 6) : Word := [.pos (6 - i.val)]
def vW5 (j : Fin 6) : Word := [.neg (6 - j.val)]

/-- 5-wheel `W_5 = C_5 ∨ K_1` edge relation (strictly `i < j`, so EVERY edge lands outside `P_6`!). -/
def W5Edge (i j : Fin 6) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4) ∨
  (i.val < 5 ∧ j = 5)

def Wpos_W5 (w : Word) : Prop := ∃ i : Fin 6, w = uW5 i ++ vW5 i
def Bneg_W5 (w : Word) : Prop := ∃ i j : Fin 6, W5Edge i j ∧ w = uW5 i ++ vW5 j

theorem eval_pos_neg_pair (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a = b → inPd [.pos a, .neg b]) ∧ (b < a → ¬ inPd [.pos a, .neg b]) := by
  have h1 : evalWord [.pos a, .neg b] [0] = atomNeg b [a, 0] := rfl
  constructor
  · rintro rfl
    unfold inPd
    rw [h1]
    unfold atomNeg
    have hlt : ¬ (a < a) := Nat.lt_irrefl a
    simp [hlt, inPdStack, ptLe]
  · intro hlt
    unfold inPd
    rw [h1]
    unfold atomNeg
    simp only [hlt, ite_true]
    exact ptLt_not_ptLe (Or.inl (by omega))

theorem Wpos_W5_in_Pd : ∀ w, Wpos_W5 w → ValidWord w ∧ inPd w := by
  rintro w ⟨i, rfl⟩
  have hge : 1 ≤ 6 - i.val := by have := i.isLt; omega
  refine ⟨?_, (eval_pos_neg_pair (6 - i.val) (6 - i.val) hge hge).1 rfl⟩
  intro a ha
  simp [uW5, vW5] at ha
  rcases ha with rfl | rfl <;> exact hge

theorem Bneg_W5_not_in_Pd : ∀ w, Bneg_W5 w → ValidWord w ∧ ¬ inPd w := by
  rintro w ⟨i, j, hedge, rfl⟩
  have hi : 1 ≤ 6 - i.val := by have := i.isLt; omega
  have hj : 1 ≤ 6 - j.val := by have := j.isLt; omega
  have hij : i.val < j.val := by
    rcases hedge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hlt, rfl⟩ <;> omega
  refine ⟨?_, (eval_pos_neg_pair (6 - i.val) (6 - j.val) hi hj).2 (by omega)⟩
  intro a ha
  simp [uW5, vW5] at ha
  rcases ha with rfl | rfl
  · exact hi
  · exact hj

theorem W5_not_3colorable : ¬ ∃ c : Fin 6 → Fin 3, ∀ i j, W5Edge i j → c i ≠ c j := by
  rintro ⟨c, hc⟩
  have h01 : (c 0).val ≠ (c 1).val := fun h => hc 0 1 (Or.inl ⟨rfl, rfl⟩) (Fin.ext h)
  have h02 : (c 0).val ≠ (c 2).val := fun h => hc 0 2 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Fin.ext h)
  have h13 : (c 1).val ≠ (c 3).val := fun h => hc 1 3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Fin.ext h)
  have h24 : (c 2).val ≠ (c 4).val := fun h => hc 2 4 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (Fin.ext h)
  have h34 : (c 3).val ≠ (c 4).val := fun h => hc 3 4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) (Fin.ext h)
  have h05 : (c 0).val ≠ (c 5).val := fun h => hc 0 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, rfl⟩))))) (Fin.ext h)
  have h15 : (c 1).val ≠ (c 5).val := fun h => hc 1 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, rfl⟩))))) (Fin.ext h)
  have h25 : (c 2).val ≠ (c 5).val := fun h => hc 2 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, rfl⟩))))) (Fin.ext h)
  have h35 : (c 3).val ≠ (c 5).val := fun h => hc 3 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, rfl⟩))))) (Fin.ext h)
  have h45 : (c 4).val ≠ (c 5).val := fun h => hc 4 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, rfl⟩))))) (Fin.ext h)
  have hv0 := (c 0).isLt; have hv1 := (c 1).isLt; have hv2 := (c 2).isLt
  have hv3 := (c 3).isLt; have hv4 := (c 4).isLt; have hv5 := (c 5).isLt
  omega

/-- Row vector `U_W5 i ∈ K^3` and column vector `V_W5 j ∈ K^3` for the 5-wheel `W_5`. -/
def rowW5 (K : Type) [FieldK K] (e : Nat) (k : Fin 3) : K :=
  match e, k.val with
  | 6, 0 => FieldK.one                         -- i=0: (1, 0, 0)
  | 5, 0 => FieldK.one                         -- i=1: (1, 1, 0)
  | 5, 1 => FieldK.one
  | 4, 1 => FieldK.one                         -- i=2: (0, 1, 0)
  | 3, 1 => FieldK.one                         -- i=3: (0, 1, 0)
  | 2, 0 => FieldK.one                         -- i=4: (1, 0, 0)
  | 1, 2 => FieldK.one                         -- i=5: (0, 0, 1)
  | _, _ => FieldK.zero

def colW5 (K : Type) [FieldK K] (e : Nat) (k : Fin 3) : K :=
  match e, k.val with
  | 6, 0 => FieldK.one                         -- j=0: (1, 0, 0)
  | 5, 1 => FieldK.one                         -- j=1: (0, 1, 0)
  | 4, 1 => FieldK.one                         -- j=2: (0, 1, 0)
  | 3, 0 => FieldK.neg FieldK.one              -- j=3: (-1, 1, 0)  <-- SIGNED CANCELLATION!
  | 3, 1 => FieldK.one
  | 2, 0 => FieldK.one                         -- j=4: (1, 0, 0)
  | 1, 2 => FieldK.one                         -- j=5: (0, 0, 1)
  | _, _ => FieldK.zero

/-- Explicit 3-dimensional signed `LinearRep K 3` certifying `(Wpos_W5, Bneg_W5)` over EVERY field `K`. -/
def repW5 (K : Type) [FieldK K] : LinearRep K 3 where
  alpha := fun k => if k.val = 0 then FieldK.one else FieldK.zero
  omega := fun k => if k.val = 0 then FieldK.one else FieldK.zero
  mat := fun a r c =>
    match a with
    | .pos e => if r.val = 0 then rowW5 K e c else FieldK.zero
    | .neg e => if c.val = 0 then colW5 K e r else FieldK.zero

theorem repW5_eval_pair (K : Type) [FieldK K] (a b : Nat) :
    evalRep (repW5 K) [.pos a, .neg b] = FieldK.dot (rowW5 K a) (colW5 K b) := by
  rw [show ([SignedLetter.pos a, SignedLetter.neg b] : Word) = [.pos a] ++ [.neg b] from rfl]
  rw [evalRep_split]
  have hf : fwdVec (repW5 K) [.pos a] = rowW5 K a := by
    funext k
    simp [fwdVec, FieldK.vecMat, FieldK.sumFin, repW5,
          FieldK.one_mul, FieldK.zero_mul, FieldK.add_zero]
  have hb : bwdVec (repW5 K) [.neg b] = colW5 K b := by
    funext k
    simp [bwdVec, FieldK.matVec, FieldK.sumFin, repW5,
          FieldK.mul_one, FieldK.mul_zero, FieldK.add_zero]
  rw [hf, hb]

theorem repW5_eval_pos (K : Type) [FieldK K] (i : Fin 6) :
    evalRep (repW5 K) (uW5 i ++ vW5 i) = FieldK.one := by
  change evalRep (repW5 K) [.pos (6 - i.val), .neg (6 - i.val)] = FieldK.one
  rw [repW5_eval_pair]
  rcases i with ⟨iv, hiv⟩
  have hi6 : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 := by omega
  rcases hi6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [FieldK.dot, FieldK.sumFin, rowW5, colW5,
        FieldK.mul_zero, FieldK.zero_mul, FieldK.mul_one,
        FieldK.zero_add, FieldK.add_zero]

theorem repW5_eval_neg (K : Type) [FieldK K] {i j : Fin 6} (h : W5Edge i j) :
    evalRep (repW5 K) (uW5 i ++ vW5 j) = FieldK.zero := by
  change evalRep (repW5 K) [.pos (6 - i.val), .neg (6 - j.val)] = FieldK.zero
  rw [repW5_eval_pair]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hlt, rfl⟩
  · simp [FieldK.dot, FieldK.sumFin, rowW5, colW5, FieldK.mul_zero, FieldK.zero_mul, FieldK.add_zero]
  · simp [FieldK.dot, FieldK.sumFin, rowW5, colW5, FieldK.mul_zero, FieldK.zero_mul, FieldK.add_zero]
  · simp [FieldK.dot, FieldK.sumFin, rowW5, colW5, FieldK.mul_zero, FieldK.mul_one,
          FieldK.mul_neg, FieldK.neg_add, FieldK.add_zero]
  · simp [FieldK.dot, FieldK.sumFin, rowW5, colW5, FieldK.mul_zero, FieldK.zero_mul, FieldK.add_zero]
  · simp [FieldK.dot, FieldK.sumFin, rowW5, colW5, FieldK.mul_zero, FieldK.zero_mul, FieldK.add_zero]
  · rcases i with ⟨iv, hiv⟩
    have hiv5 : iv < 5 := hlt
    have hi5 : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 := by omega
    rcases hi5 with rfl | rfl | rfl | rfl | rfl <;>
    simp [FieldK.dot, FieldK.sumFin, rowW5, colW5, FieldK.mul_zero, FieldK.zero_mul, FieldK.add_zero]

/-- `[机证]` The rank-3 signed completion `repW5` explicitly breaks the Ferrers property on the
    don't-care entries `(1, 4)` and `(2, 3)` (`eval(u1 v3)=0, eval(u2 v4)=0` while `eval(u1 v4)=1, eval(u2 v3)=1`)! -/
theorem repW5_breaks_ferrers_on_dontcares (K : Type) [FieldK K] :
    evalRep (repW5 K) (uW5 1 ++ vW5 3) = FieldK.zero ∧
    evalRep (repW5 K) (uW5 2 ++ vW5 4) = FieldK.zero ∧
    evalRep (repW5 K) (uW5 1 ++ vW5 4) = FieldK.one ∧
    evalRep (repW5 K) (uW5 2 ++ vW5 3) = FieldK.one := by
  refine ⟨repW5_eval_neg K (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
          repW5_eval_neg K (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), ?_, ?_⟩
  · change evalRep (repW5 K) [.pos 5, .neg 2] = FieldK.one
    rw [repW5_eval_pair]
    simp [FieldK.dot, FieldK.sumFin, rowW5, colW5, FieldK.mul_zero, FieldK.mul_one, FieldK.add_zero]
  · change evalRep (repW5 K) [.pos 4, .neg 3] = FieldK.one
    rw [repW5_eval_pair]
    simp [FieldK.dot, FieldK.sumFin, rowW5, colW5, FieldK.mul_zero, FieldK.zero_mul, FieldK.mul_one, FieldK.zero_add, FieldK.add_zero]

/-- `[机证]` PART 1 HEADLINE THEOREM (`theorem_promise_signed_strictly_beats_nonneg_in_Pd`):
    There exists an explicit finite promise pair `(Wpos_W5, Bneg_W5)` of concrete valid timestamped
    words in `Σ_6^*` (`Wpos_W5 ⊆ P_6`, `Bneg_W5 ⊆ Σ_6^* \ P_6`) such that over EVERY ordered field `K`:
      1. `r_K(Wpos_W5; Bneg_W5) ≤ 3` (certified by explicit 3-dim signed `repW5 K`, outputting `1` on `W_pos` and `0` on `B_neg`),
      2. `4 ≤ r_+(Wpos_W5; Bneg_W5) = r_NFA(Wpos_W5; Bneg_W5)` (NO 3-dim `NonNegLinearRep K 3` and NO 3-state `PromiseSafeNFA 3` exists!).
    This proves cleanly that `45C`'s collapse (`r_K = r_+`) is SHARP to full-language Ferrers safety! -/
theorem theorem_promise_signed_strictly_beats_nonneg_in_Pd (K : Type) [OrderedFieldK K] :
    (∀ w, Wpos_W5 w → ValidWord w ∧ inPd w) ∧
    (∀ w, Bneg_W5 w → ValidWord w ∧ ¬ inPd w) ∧
    SignedPromiseCertifies (repW5 K) Wpos_W5 Bneg_W5 ∧
    (∀ nn : NonNegLinearRep K 3, ¬ NonNegPromiseCertifies nn Wpos_W5 Bneg_W5) ∧
    (∀ A : PromiseSafeNFA 3, ¬ NFAPromiseCertifies A Wpos_W5 Bneg_W5) := by
  refine ⟨Wpos_W5_in_Pd, Bneg_W5_not_in_Pd, ?_, ?_, ?_⟩
  · constructor
    · rintro w ⟨i, rfl⟩
      rw [repW5_eval_pos K i]
      exact FieldK.zero_ne_one.symm
    · rintro w ⟨i, j, hij, rfl⟩
      exact repW5_eval_neg K hij
  · intro nn hcert
    exact W5_not_3colorable
      (theorem_nonneg_promise_ge_chromatic K nn Wpos_W5 Bneg_W5 uW5 vW5 W5Edge
        hcert (fun i => ⟨i, rfl⟩) (fun i j hij => ⟨i, j, hij, rfl⟩))
  · intro A hA
    have ⟨nn, hnn⟩ := (theorem_nonneg_promise_iff_nfa K 3 Wpos_W5 Bneg_W5).mpr ⟨A, hA⟩
    exact W5_not_3colorable
      (theorem_nonneg_promise_ge_chromatic K nn Wpos_W5 Bneg_W5 uW5 vW5 W5Edge
        hnn (fun i => ⟨i, rfl⟩) (fun i j hij => ⟨i, j, hij, rfl⟩))

-- ----------------------------------------------------------------------------
-- 3C. UNBOUNDED SEPARATION FAMILY: k-FOLD JOIN OF C_5 IN Σ_{5k} (r_K ≤ 2k < 3k ≤ r_+)
-- ----------------------------------------------------------------------------

/-- Edge relation of the `k`-fold join `⋁^k C_5` on `Fin (5 * k)` (all edges strictly `i < j`). -/
def JoinC5Edge (k : Nat) (i j : Fin (5 * k)) : Prop :=
  (i.val / 5 < j.val / 5) ∨
  (i.val / 5 = j.val / 5 ∧
    C5Edge ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩ ⟨j.val % 5, Nat.mod_lt _ (by decide)⟩)

def uJoin (k : Nat) (i : Fin (5 * k)) : Word := [.pos (5 * k - i.val)]
def vJoin (k : Nat) (j : Fin (5 * k)) : Word := [.neg (5 * k - j.val)]

def Wpos_Join (k : Nat) (w : Word) : Prop := ∃ i : Fin (5 * k), w = uJoin k i ++ vJoin k i
def Bneg_Join (k : Nat) (w : Word) : Prop := ∃ i j : Fin (5 * k), JoinC5Edge k i j ∧ w = uJoin k i ++ vJoin k j

theorem Wpos_Join_in_Pd (k : Nat) : ∀ w, Wpos_Join k w → ValidWord w ∧ inPd w := by
  rintro w ⟨i, rfl⟩
  have hge : 1 ≤ 5 * k - i.val := by have := i.isLt; omega
  refine ⟨?_, (eval_pos_neg_pair (5 * k - i.val) (5 * k - i.val) hge hge).1 rfl⟩
  intro a ha
  simp [uJoin, vJoin] at ha
  rcases ha with rfl | rfl <;> exact hge

theorem Bneg_Join_not_in_Pd (k : Nat) : ∀ w, Bneg_Join k w → ValidWord w ∧ ¬ inPd w := by
  rintro w ⟨i, j, hedge, rfl⟩
  have hi : 1 ≤ 5 * k - i.val := by have := i.isLt; omega
  have hj : 1 ≤ 5 * k - j.val := by have := j.isLt; omega
  have hij : i.val < j.val := by
    rcases hedge with hblk | ⟨hblk, hc5⟩
    · omega
    · rcases hc5 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hi0 : i.val % 5 = 0 := congrArg Fin.val h1
        have hj1 : j.val % 5 = 1 := congrArg Fin.val h2
        omega
      · have hi0 : i.val % 5 = 0 := congrArg Fin.val h1
        have hj2 : j.val % 5 = 2 := congrArg Fin.val h2
        omega
      · have hi1 : i.val % 5 = 1 := congrArg Fin.val h1
        have hj3 : j.val % 5 = 3 := congrArg Fin.val h2
        omega
      · have hi2 : i.val % 5 = 2 := congrArg Fin.val h1
        have hj4 : j.val % 5 = 4 := congrArg Fin.val h2
        omega
      · have hi3 : i.val % 5 = 3 := congrArg Fin.val h1
        have hj4 : j.val % 5 = 4 := congrArg Fin.val h2
        omega
  refine ⟨?_, (eval_pos_neg_pair (5 * k - i.val) (5 * k - j.val) hi hj).2 (by omega)⟩
  intro a ha
  simp [uJoin, vJoin] at ha
  rcases ha with rfl | rfl
  · exact hi
  · exact hj

/-- Helper: count distinct elements of `Fin r` used by `f : List α → Fin r` via filter length.
    Clean inductive coloring bound for `⋁^k C_5`: every proper coloring of `⋁^k C_5`
    into `Fin r` satisfies `3 * k ≤ r`! -/
theorem joinC5_chromatic_lb : ∀ (k r : Nat) (c : Fin (5 * k) → Fin r),
    (∀ i j, JoinC5Edge k i j → c i ≠ c j) → 3 * k ≤ r := by
  -- Stronger inductive invariant: if `c` maps `Fin (5 * k)` into a subset of `Fin r`
  -- avoiding `bad : List (Fin r)` (all colors used by later blocks), then `3 * k + bad.length ≤ r`
  -- whenever `bad` has no duplicates (`Nodup`)!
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
      -- Any Nodup list of elements of Fin r has length ≤ r!
      have hlen : ∀ (l : List (Fin r)), l.Nodup → l.length ≤ r := by
        intro l hl
        -- Map `Fin r` to `Nat` (< r), and bound any `Nodup` list of `Nat` < `r` by `r` via `List.range r`!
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
        have hd1 : (5 * k' + t1.val) / 5 = k' := by omega
        have hd2 : (5 * k' + t2.val) / 5 = k' := by omega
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
      have hc' : ∀ i j, JoinC5Edge k' i j → c' i ≠ c' j := by
        intro i j hij
        exact hc ⟨i.val, by have := i.isLt; omega⟩ ⟨j.val, by have := j.isLt; omega⟩ hij
      have hnotbad' : ∀ i : Fin (5 * k'), c' i ∉ bad' := by
        intro i hmem
        have hlt_blk : ∀ t : Fin 5, c' i ≠ b t := by
          intro t
          apply hc ⟨i.val, by have := i.isLt; omega⟩ ⟨5 * k' + t.val, by have := t.isLt; omega⟩
          left; dsimp only
          have := i.isLt; have := t.isLt; omega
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

/-- Explicit `2k`-dimensional block-diagonal signed `LinearRep K (2 * k)` certifying
    `(Wpos_Join k, Bneg_Join k)` for every `k ≥ 1` and every field `K`! -/
def c5Row2 (K : Type) [FieldK K] (r : Nat) (b : Nat) : K :=
  match r, b with
  | 0, 0 => FieldK.one
  | 1, 0 => FieldK.one
  | 1, 1 => FieldK.one
  | 2, 1 => FieldK.one
  | 3, 1 => FieldK.one
  | 4, 0 => FieldK.one
  | _, _ => FieldK.zero

def c5Col2 (K : Type) [FieldK K] (r : Nat) (b : Nat) : K :=
  match r, b with
  | 0, 0 => FieldK.one
  | 1, 1 => FieldK.one
  | 2, 1 => FieldK.one
  | 3, 0 => FieldK.neg FieldK.one
  | 3, 1 => FieldK.one
  | 4, 0 => FieldK.one
  | _, _ => FieldK.zero

def rowJoin (K : Type) [FieldK K] (k : Nat) (e : Nat) (c : Fin (2 * k)) : K :=
  if 1 ≤ e ∧ e ≤ 5 * k then
    let idx := 5 * k - e
    if c.val / 2 = idx / 5 then c5Row2 K (idx % 5) (c.val % 2) else FieldK.zero
  else FieldK.zero

def colJoin (K : Type) [FieldK K] (k : Nat) (e : Nat) (c : Fin (2 * k)) : K :=
  if 1 ≤ e ∧ e ≤ 5 * k then
    let idx := 5 * k - e
    if c.val / 2 = idx / 5 then c5Col2 K (idx % 5) (c.val % 2) else FieldK.zero
  else FieldK.zero

def repJoin (K : Type) [FieldK K] (k : Nat) : LinearRep K (2 * k) where
  alpha := fun c => if c.val = 0 then FieldK.one else FieldK.zero
  omega := fun c => if c.val = 0 then FieldK.one else FieldK.zero
  mat := fun a r c =>
    match a with
    | .pos e => if r.val = 0 then rowJoin K k e c else FieldK.zero
    | .neg e => if c.val = 0 then colJoin K k e r else FieldK.zero

theorem repJoin_eval_pair (K : Type) [FieldK K] {k : Nat} (hk : 1 ≤ k) (a b : Nat) :
    evalRep (repJoin K k) [.pos a, .neg b] = FieldK.dot (rowJoin K k a) (colJoin K k b) := by
  rw [show ([SignedLetter.pos a, SignedLetter.neg b] : Word) = [.pos a] ++ [.neg b] from rfl]
  rw [evalRep_split]
  let z0 : Fin (2 * k) := ⟨0, by omega⟩
  have hf : fwdVec (repJoin K k) [.pos a] = rowJoin K k a := by
    funext c
    change FieldK.sumFin (2 * k) (fun r => FieldK.mul ((repJoin K k).alpha r) ((repJoin K k).mat (.pos a) r c)) = _
    rw [FieldK.sumFin_single (2 * k) z0]
    · simp [repJoin, z0, FieldK.one_mul]
    · intro r hr
      have hne : r.val ≠ 0 := fun h => hr (Fin.ext h)
      simp [repJoin, hne, FieldK.zero_mul]
  have hb : bwdVec (repJoin K k) [.neg b] = colJoin K k b := by
    funext r
    change FieldK.sumFin (2 * k) (fun c => FieldK.mul ((repJoin K k).mat (.neg b) r c) ((repJoin K k).omega c)) = _
    rw [FieldK.sumFin_single (2 * k) z0]
    · simp [repJoin, z0, FieldK.mul_one]
    · intro c hc
      have hne : c.val ≠ 0 := fun h => hc (Fin.ext h)
      simp [repJoin, hne, FieldK.mul_zero]
  rw [hf, hb]

theorem sumFin_2k_block {K : Type} [FieldK K] (k : Nat) (blk : Nat) (hblk : blk < k)
    (f : Fin (2 * k) → K) (hzero : ∀ c : Fin (2 * k), c.val / 2 ≠ blk → f c = FieldK.zero) :
    FieldK.sumFin (2 * k) f =
    FieldK.add (f ⟨2 * blk, by omega⟩) (f ⟨2 * blk + 1, by omega⟩) := by
  induction k generalizing blk with
  | zero => omega
  | succ k' ih =>
    -- Split `2 * (k' + 1) = (2 * k' + 1) + 1` -> actually `2 * (k' + 1) = 2 + 2 * k'`!
    have hstep : ∀ (n : Nat) (g : Fin (n + 2) → K),
        FieldK.sumFin (n + 2) g =
        FieldK.add (FieldK.add (g ⟨0, by omega⟩) (g ⟨1, by omega⟩))
                   (FieldK.sumFin n (fun i => g ⟨i.val + 2, by have := i.isLt; omega⟩)) := by
      intro n g
      simp only [FieldK.sumFin, FieldK.add_assoc]
      rfl
    have heq2 : 2 * (k' + 1) = 2 * k' + 2 := by omega
    -- Direct cast-free proof via `hstep` on `2 * k' + 2`!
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
      rw [hrec]
      congr 1

theorem repJoin_eval_pos (K : Type) [FieldK K] {k : Nat} (hk : 1 ≤ k) (i : Fin (5 * k)) :
    evalRep (repJoin K k) (uJoin k i ++ vJoin k i) = FieldK.one := by
  change evalRep (repJoin K k) [.pos (5 * k - i.val), .neg (5 * k - i.val)] = FieldK.one
  rw [repJoin_eval_pair K hk]
  have hi := i.isLt
  have he1 : 1 ≤ 5 * k - i.val ∧ 5 * k - i.val ≤ 5 * k := ⟨by omega, by omega⟩
  have hsub : 5 * k - (5 * k - i.val) = i.val := by omega
  unfold FieldK.dot
  rw [sumFin_2k_block k (i.val / 5) (by omega)]
  · simp only [rowJoin, colJoin, he1, and_self, ite_true, hsub]
    have hd0 : (2 * (i.val / 5)) / 2 = i.val / 5 := by omega
    have hd1 : (2 * (i.val / 5) + 1) / 2 = i.val / 5 := by omega
    have hm0 : (2 * (i.val / 5)) % 2 = 0 := by omega
    have hm1 : (2 * (i.val / 5) + 1) % 2 = 1 := by omega
    simp only [hd0, hd1, hm0, hm1, ite_true]
    have hr5 : i.val % 5 = 0 ∨ i.val % 5 = 1 ∨ i.val % 5 = 2 ∨ i.val % 5 = 3 ∨ i.val % 5 = 4 := by omega
    rcases hr5 with h | h | h | h | h <;>
    simp [h, c5Row2, c5Col2, FieldK.mul_zero, FieldK.zero_mul, FieldK.mul_one, FieldK.zero_add, FieldK.add_zero]
  · intro c hc
    simp only [rowJoin, he1, and_self, ite_true, hsub, hc, ite_false, FieldK.zero_mul]

theorem repJoin_eval_neg (K : Type) [FieldK K] {k : Nat} (hk : 1 ≤ k) {i j : Fin (5 * k)}
    (h : JoinC5Edge k i j) :
    evalRep (repJoin K k) (uJoin k i ++ vJoin k j) = FieldK.zero := by
  change evalRep (repJoin K k) [.pos (5 * k - i.val), .neg (5 * k - j.val)] = FieldK.zero
  rw [repJoin_eval_pair K hk]
  have hi := i.isLt; have hj := j.isLt
  have hei : 1 ≤ 5 * k - i.val ∧ 5 * k - i.val ≤ 5 * k := ⟨by omega, by omega⟩
  have hej : 1 ≤ 5 * k - j.val ∧ 5 * k - j.val ≤ 5 * k := ⟨by omega, by omega⟩
  have hsi : 5 * k - (5 * k - i.val) = i.val := by omega
  have hsj : 5 * k - (5 * k - j.val) = j.val := by omega
  unfold FieldK.dot
  rcases h with hblk_lt | ⟨hblk_eq, hc5⟩
  · -- Different blocks: EVERY coordinate is 0!
    rw [FieldK.sumFin_ext (2 * k) _ (fun _ => FieldK.zero)]
    · exact FieldK.sumFin_zero (2 * k)
    · intro c
      simp only [rowJoin, colJoin, hei, hej, and_self, ite_true, hsi, hsj]
      by_cases hci : c.val / 2 = i.val / 5
      · have hij_ne : i.val / 5 ≠ j.val / 5 := by omega
        simp [hci, hij_ne, FieldK.mul_zero]
      · simp [hci, FieldK.zero_mul]
  · -- Same block, C_5 edge!
    rw [sumFin_2k_block k (i.val / 5) (by omega)]
    · simp only [rowJoin, colJoin, hei, hej, and_self, ite_true, hsi, hsj]
      rw [hblk_eq]
      have hd0j : (2 * (j.val / 5)) / 2 = j.val / 5 := by omega
      have hd1j : (2 * (j.val / 5) + 1) / 2 = j.val / 5 := by omega
      have hm0j : (2 * (j.val / 5)) % 2 = 0 := by omega
      have hm1j : (2 * (j.val / 5) + 1) % 2 = 1 := by omega
      simp only [hd0j, hd1j, hm0j, hm1j, ite_true]
      rcases hc5 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hi0 : i.val % 5 = 0 := congrArg Fin.val h1
        have hj1 : j.val % 5 = 1 := congrArg Fin.val h2
        simp [hi0, hj1, c5Row2, c5Col2, FieldK.mul_zero, FieldK.zero_mul, FieldK.zero_add]
      · have hi0 : i.val % 5 = 0 := congrArg Fin.val h1
        have hj2 : j.val % 5 = 2 := congrArg Fin.val h2
        simp [hi0, hj2, c5Row2, c5Col2, FieldK.mul_zero, FieldK.zero_mul, FieldK.zero_add]
      · have hi1 : i.val % 5 = 1 := congrArg Fin.val h1
        have hj3 : j.val % 5 = 3 := congrArg Fin.val h2
        simp [hi1, hj3, c5Row2, c5Col2, FieldK.one_mul, FieldK.neg_add]
      · have hi2 : i.val % 5 = 2 := congrArg Fin.val h1
        have hj4 : j.val % 5 = 4 := congrArg Fin.val h2
        simp [hi2, hj4, c5Row2, c5Col2, FieldK.mul_zero, FieldK.zero_mul, FieldK.zero_add]
      · have hi3 : i.val % 5 = 3 := congrArg Fin.val h1
        have hj4 : j.val % 5 = 4 := congrArg Fin.val h2
        simp [hi3, hj4, c5Row2, c5Col2, FieldK.mul_zero, FieldK.zero_mul, FieldK.zero_add]
    · intro c hc
      simp only [rowJoin, hei, and_self, ite_true, hsi, hc, ite_false, FieldK.zero_mul]

/-- `[机证]` UNBOUNDED PROMISE-RANK SEPARATION (`r_K ≤ 2k < 3k ≤ r_+ = r_NFA` for ALL `k ≥ 1`):
    For every `k ≥ 1`, over EVERY ordered field `K`, the finite promise `(Wpos_Join k, Bneg_Join k)`
    inside `Σ_{5k}^*` satisfies:
      1. `Wpos_Join k ⊆ P_{5k}` and `Bneg_Join k ⊆ Σ_{5k}^* \ P_{5k}`,
      2. Certified by explicit `2k`-dimensional signed `repJoin K k`,
      3. Every certifying `NonNegLinearRep K r` (or `PromiseSafeNFA r`) requires `3 * k ≤ r`! -/
theorem theorem_promise_unbounded_signed_vs_nonneg_gap (K : Type) [OrderedFieldK K]
    (k : Nat) (hk : 1 ≤ k) :
    (∀ w, Wpos_Join k w → ValidWord w ∧ inPd w) ∧
    (∀ w, Bneg_Join k w → ValidWord w ∧ ¬ inPd w) ∧
    SignedPromiseCertifies (repJoin K k) (Wpos_Join k) (Bneg_Join k) ∧
    (∀ r (nn : NonNegLinearRep K r), NonNegPromiseCertifies nn (Wpos_Join k) (Bneg_Join k) → 3 * k ≤ r) ∧
    (∀ r (A : PromiseSafeNFA r), NFAPromiseCertifies A (Wpos_Join k) (Bneg_Join k) → 3 * k ≤ r) := by
  refine ⟨Wpos_Join_in_Pd k, Bneg_Join_not_in_Pd k, ?_, ?_, ?_⟩
  · constructor
    · rintro w ⟨i, rfl⟩
      rw [repJoin_eval_pos K hk i]
      exact FieldK.zero_ne_one.symm
    · rintro w ⟨i, j, hij, rfl⟩
      exact repJoin_eval_neg K hk hij
  · intro r nn hcert
    rcases theorem_nonneg_promise_ge_chromatic K nn (Wpos_Join k) (Bneg_Join k)
        (uJoin k) (vJoin k) (JoinC5Edge k) hcert (fun i => ⟨i, rfl⟩) (fun i j hij => ⟨i, j, hij, rfl⟩)
      with ⟨c, hc⟩
    exact joinC5_chromatic_lb k r c hc
  · intro r A hA
    rcases (theorem_nonneg_promise_iff_nfa K r (Wpos_Join k) (Bneg_Join k)).mpr ⟨A, hA⟩ with ⟨nn, hcert⟩
    rcases theorem_nonneg_promise_ge_chromatic K nn (Wpos_Join k) (Bneg_Join k)
        (uJoin k) (vJoin k) (JoinC5Edge k) hcert (fun i => ⟨i, rfl⟩) (fun i j hij => ⟨i, j, hij, rfl⟩)
      with ⟨c, hc⟩
    exact joinC5_chromatic_lb k r c hc


-- ============================================================================
-- SECTION 4: PART 2 — CLOSED-UTLC ACTIVE-FRONT INTERACTION-NET REDUCER,
--            INTERFACE 2 / INTERFACE 3 BOOLEAN GATE & CIRCUIT WITNESSES,
--            AND QBF-LIFTING OBSTRUCTIONS
-- ============================================================================

/-- Untyped λ-calculus terms in 0-indexed de Bruijn notation. -/
inductive UTerm where
  | var (idx : Nat)
  | lam (body : UTerm)
  | app (fn arg : UTerm)

def UTerm.isClosed : UTerm → Nat → Bool
  | .var i, d => Nat.blt i d
  | .lam b, d => b.isClosed (Nat.add d 1)
  | .app f a, d => match f.isClosed d with | true => a.isClosed d | false => false

def UTerm.internalRedexes : UTerm → Nat
  | .var _ => 0
  | .lam b => b.internalRedexes
  | .app (.lam b) a => Nat.add 1 (Nat.add b.internalRedexes a.internalRedexes)
  | .app f a => Nat.add f.internalRedexes a.internalRedexes

def UTerm.size : UTerm → Nat
  | .var _ => 1
  | .lam b => Nat.add 1 b.size
  | .app f a => Nat.add 1 (Nat.add f.size a.size)

/-- Fast structural letter equality (zero `DecidableEq`/`ite` kernel overhead). -/
def SignedLetter.eq : SignedLetter → SignedLetter → Bool
  | .pos a, .pos b => Nat.beq a b
  | .neg a, .neg b => Nat.beq a b
  | _, _ => false

/-- Strict reverse-append forcing list spine to constructor form. -/
def revAppStrict {α : Type} : List α → List α → List α
  | [], acc => acc
  | a :: rest, acc => revAppStrict rest (a :: acc)

/-- Strict `invWord` shortcutting `[]` and avoiding lazy thunks. -/
def invWordStrictAux : Word → Word → Word
  | [], acc => acc
  | .pos e :: rest, acc => invWordStrictAux rest (.neg e :: acc)
  | .neg e :: rest, acc => invWordStrictAux rest (.pos e :: acc)

def invWordStrict : Word → Word
  | [] => []
  | w => invWordStrictAux w []

/-- Free-group reduction of timestamp words (zero `ite`, strict spine). -/
def freeReduceAux : Word → Word → Word
  | [], acc => revAppStrict acc []
  | a :: rest, [] => freeReduceAux rest [a]
  | a :: rest, b :: bs =>
      match a.eq b.inv with
      | true => freeReduceAux rest bs
      | false => freeReduceAux rest (a :: b :: bs)

def catWord : Word → Word → Word
  | [], v => v
  | u, [] => u
  | u, v => freeReduceAux (u ++ v) []

def shiftWord : Nat → Word
  | 0 => []
  | n + 1 => .neg 1 :: shiftWord n

/-- 3-way sign (`neg` = -1, `zero` = 0, `pos` = +1), avoiding `Int` arithmetic in kernel reduction. -/
inductive Sign3 where
  | neg | zero | pos
  deriving DecidableEq

def Sign3.eq : Sign3 → Sign3 → Bool
  | .neg, .neg => true
  | .zero, .zero => true
  | .pos, .pos => true
  | _, _ => false

/-- Executable 3-way stack comparison returning `Sign3` (zero `ite`). -/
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

/-- Zero-recursion, zero-HOF named depth-6 4-way radix trie `NatMap α` (`4^6 = 4096` keys):
    each level calls a named constant (eliminating higher-order substitution blowup),
    using direct `Nat.mod`/`Nat.div` and `Nat.zero`/`Nat.succ` constructor matching so Lean's kernel
    performs ZERO `Nat.rec`, ZERO `brecOn`, ZERO `dite`/`Decidable`/`Eq.rec`! -/
inductive NatMap (α : Type) where
  | empty : NatMap α
  | branch : Option α → NatMap α → NatMap α → NatMap α → NatMap α → NatMap α

def NatMap.get0 {α : Type} : NatMap α → Nat → Option α
  | .empty, _ => none
  | .branch v _ _ _ _, _ => v

def NatMap.get1 {α : Type} : NatMap α → Nat → Option α
  | .empty, _ => none
  | .branch v c0 c1 c2 c3, k =>
      match k with
      | .zero => v
      | .succ _ =>
          match Nat.mod k 4 with
          | .zero => get0 c0 (Nat.div k 4)
          | .succ .zero => get0 c1 (Nat.div k 4)
          | .succ (.succ .zero) => get0 c2 (Nat.div k 4)
          | .succ (.succ (.succ _)) => get0 c3 (Nat.div k 4)

def NatMap.get2 {α : Type} : NatMap α → Nat → Option α
  | .empty, _ => none
  | .branch v c0 c1 c2 c3, k =>
      match k with
      | .zero => v
      | .succ _ =>
          match Nat.mod k 4 with
          | .zero => get1 c0 (Nat.div k 4)
          | .succ .zero => get1 c1 (Nat.div k 4)
          | .succ (.succ .zero) => get1 c2 (Nat.div k 4)
          | .succ (.succ (.succ _)) => get1 c3 (Nat.div k 4)

def NatMap.get3 {α : Type} : NatMap α → Nat → Option α
  | .empty, _ => none
  | .branch v c0 c1 c2 c3, k =>
      match k with
      | .zero => v
      | .succ _ =>
          match Nat.mod k 4 with
          | .zero => get2 c0 (Nat.div k 4)
          | .succ .zero => get2 c1 (Nat.div k 4)
          | .succ (.succ .zero) => get2 c2 (Nat.div k 4)
          | .succ (.succ (.succ _)) => get2 c3 (Nat.div k 4)

def NatMap.get4 {α : Type} : NatMap α → Nat → Option α
  | .empty, _ => none
  | .branch v c0 c1 c2 c3, k =>
      match k with
      | .zero => v
      | .succ _ =>
          match Nat.mod k 4 with
          | .zero => get3 c0 (Nat.div k 4)
          | .succ .zero => get3 c1 (Nat.div k 4)
          | .succ (.succ .zero) => get3 c2 (Nat.div k 4)
          | .succ (.succ (.succ _)) => get3 c3 (Nat.div k 4)

def NatMap.get5 {α : Type} : NatMap α → Nat → Option α
  | .empty, _ => none
  | .branch v c0 c1 c2 c3, k =>
      match k with
      | .zero => v
      | .succ _ =>
          match Nat.mod k 4 with
          | .zero => get4 c0 (Nat.div k 4)
          | .succ .zero => get4 c1 (Nat.div k 4)
          | .succ (.succ .zero) => get4 c2 (Nat.div k 4)
          | .succ (.succ (.succ _)) => get4 c3 (Nat.div k 4)

def NatMap.get6 {α : Type} : NatMap α → Nat → Option α
  | .empty, _ => none
  | .branch v c0 c1 c2 c3, k =>
      match k with
      | .zero => v
      | .succ _ =>
          match Nat.mod k 4 with
          | .zero => get5 c0 (Nat.div k 4)
          | .succ .zero => get5 c1 (Nat.div k 4)
          | .succ (.succ .zero) => get5 c2 (Nat.div k 4)
          | .succ (.succ (.succ _)) => get5 c3 (Nat.div k 4)

def NatMap.set0 {α : Type} : NatMap α → Nat → Option α → NatMap α
  | .empty, _, val => .branch val .empty .empty .empty .empty
  | .branch _ c0 c1 c2 c3, _, val => .branch val c0 c1 c2 c3

def NatMap.set1 {α : Type} : NatMap α → Nat → Option α → NatMap α
  | .empty, k, val =>
      match k with
      | .zero => .branch val .empty .empty .empty .empty
      | .succ _ =>
          match Nat.mod k 4 with
          | .zero =>
              match set0 .empty (Nat.div k 4) val with
              | .empty => .branch none .empty .empty .empty .empty
              | .branch a b c d e => .branch none (.branch a b c d e) .empty .empty .empty
          | .succ .zero =>
              match set0 .empty (Nat.div k 4) val with
              | .empty => .branch none .empty .empty .empty .empty
              | .branch a b c d e => .branch none .empty (.branch a b c d e) .empty .empty
          | .succ (.succ .zero) =>
              match set0 .empty (Nat.div k 4) val with
              | .empty => .branch none .empty .empty .empty .empty
              | .branch a b c d e => .branch none .empty .empty (.branch a b c d e) .empty
          | .succ (.succ (.succ _)) =>
              match set0 .empty (Nat.div k 4) val with
              | .empty => .branch none .empty .empty .empty .empty
              | .branch a b c d e => .branch none .empty .empty .empty (.branch a b c d e)
  | .branch v c0 c1 c2 c3, k, val =>
      match k with
      | .zero => .branch val c0 c1 c2 c3
      | .succ _ =>
          match Nat.mod k 4 with
          | .zero =>
              match set0 c0 (Nat.div k 4) val with
              | .empty => .branch v .empty c1 c2 c3
              | .branch a b c d e => .branch v (.branch a b c d e) c1 c2 c3
          | .succ .zero =>
              match set0 c1 (Nat.div k 4) val with
              | .empty => .branch v c0 .empty c2 c3
              | .branch a b c d e => .branch v c0 (.branch a b c d e) c2 c3
          | .succ (.succ .zero) =>
              match set0 c2 (Nat.div k 4) val with
              | .empty => .branch v c0 c1 .empty c3
              | .branch a b c d e => .branch v c0 c1 (.branch a b c d e) c3
          | .succ (.succ (.succ _)) =>
              match set0 c3 (Nat.div k 4) val with
              | .empty => .branch v c0 c1 c2 .empty
              | .branch a b c d e => .branch v c0 c1 c2 (.branch a b c d e)

def NatMap.set2 {α : Type} : NatMap α → Nat → Option α → NatMap α
  | .empty, k, val =>
      match k with
      | .zero => .branch val .empty .empty .empty .empty
      | .succ _ =>
          match Nat.mod k 4 with
          | .zero =>
              match set1 .empty (Nat.div k 4) val with
              | .empty => .branch none .empty .empty .empty .empty
              | .branch a b c d e => .branch none (.branch a b c d e) .empty .empty .empty
          | .succ .zero =>
              match set1 .empty (Nat.div k 4) val with
              | .empty => .branch none .empty .empty .empty .empty
              | .branch a b c d e => .branch none .empty (.branch a b c d e) .empty .empty
          | .succ (.succ .zero) =>
              match set1 .empty (Nat.div k 4) val with
              | .empty => .branch none .empty .empty .empty .empty
              | .branch a b c d e => .branch none .empty .empty (.branch a b c d e) .empty
          | .succ (.succ (.succ _)) =>
              match set1 .empty (Nat.div k 4) val with
              | .empty => .branch none .empty .empty .empty .empty
              | .branch a b c d e => .branch none .empty .empty .empty (.branch a b c d e)
  | .branch v c0 c1 c2 c3, k, val =>
      match k with
      | .zero => .branch val c0 c1 c2 c3
      | .succ _ =>
          match Nat.mod k 4 with
          | .zero =>
              match set1 c0 (Nat.div k 4) val with
              | .empty => .branch v .empty c1 c2 c3
              | .branch a b c d e => .branch v (.branch a b c d e) c1 c2 c3
          | .succ .zero =>
              match set1 c1 (Nat.div k 4) val with
              | .empty => .branch v c0 .empty c2 c3
              | .branch a b c d e => .branch v c0 (.branch a b c d e) c2 c3
          | .succ (.succ .zero) =>
              match set1 c2 (Nat.div k 4) val with
              | .empty => .branch v c0 c1 .empty c3
              | .branch a b c d e => .branch v c0 c1 (.branch a b c d e) c3
          | .succ (.succ (.succ _)) =>
              match set1 c3 (Nat.div k 4) val with
              | .empty => .branch v c0 c1 c2 .empty
              | .branch a b c d e => .branch v c0 c1 c2 (.branch a b c d e)

def NatMap.set3 {α : Type} : NatMap α → Nat → Option α → NatMap α
  | .empty, k, val =>
      match k with
      | .zero => .branch val .empty .empty .empty .empty
      | .succ _ =>
          match Nat.mod k 4 with
          | .zero =>
              match set2 .empty (Nat.div k 4) val with
              | .empty => .branch none .empty .empty .empty .empty
              | .branch a b c d e => .branch none (.branch a b c d e) .empty .empty .empty
          | .succ .zero =>
              match set2 .empty (Nat.div k 4) val with
              | .empty => .branch none .empty .empty .empty .empty
              | .branch a b c d e => .branch none .empty (.branch a b c d e) .empty .empty
          | .succ (.succ .zero) =>
              match set2 .empty (Nat.div k 4) val with
              | .empty => .branch none .empty .empty .empty .empty
              | .branch a b c d e => .branch none .empty .empty (.branch a b c d e) .empty
          | .succ (.succ (.succ _)) =>
              match set2 .empty (Nat.div k 4) val with
              | .empty => .branch none .empty .empty .empty .empty
              | .branch a b c d e => .branch none .empty .empty .empty (.branch a b c d e)
  | .branch v c0 c1 c2 c3, k, val =>
      match k with
      | .zero => .branch val c0 c1 c2 c3
      | .succ _ =>
          match Nat.mod k 4 with
          | .zero =>
              match set2 c0 (Nat.div k 4) val with
              | .empty => .branch v .empty c1 c2 c3
              | .branch a b c d e => .branch v (.branch a b c d e) c1 c2 c3
          | .succ .zero =>
              match set2 c1 (Nat.div k 4) val with
              | .empty => .branch v c0 .empty c2 c3
              | .branch a b c d e => .branch v c0 (.branch a b c d e) c2 c3
          | .succ (.succ .zero) =>
              match set2 c2 (Nat.div k 4) val with
              | .empty => .branch v c0 c1 .empty c3
              | .branch a b c d e => .branch v c0 c1 (.branch a b c d e) c3
          | .succ (.succ (.succ _)) =>
              match set2 c3 (Nat.div k 4) val with
              | .empty => .branch v c0 c1 c2 .empty
              | .branch a b c d e => .branch v c0 c1 c2 (.branch a b c d e)

def NatMap.set4 {α : Type} : NatMap α → Nat → Option α → NatMap α
  | .empty, k, val =>
      match k with
      | .zero => .branch val .empty .empty .empty .empty
      | .succ _ =>
          match Nat.mod k 4 with
          | .zero =>
              match set3 .empty (Nat.div k 4) val with
              | .empty => .branch none .empty .empty .empty .empty
              | .branch a b c d e => .branch none (.branch a b c d e) .empty .empty .empty
          | .succ .zero =>
              match set3 .empty (Nat.div k 4) val with
              | .empty => .branch none .empty .empty .empty .empty
              | .branch a b c d e => .branch none .empty (.branch a b c d e) .empty .empty
          | .succ (.succ .zero) =>
              match set3 .empty (Nat.div k 4) val with
              | .empty => .branch none .empty .empty .empty .empty
              | .branch a b c d e => .branch none .empty .empty (.branch a b c d e) .empty
          | .succ (.succ (.succ _)) =>
              match set3 .empty (Nat.div k 4) val with
              | .empty => .branch none .empty .empty .empty .empty
              | .branch a b c d e => .branch none .empty .empty .empty (.branch a b c d e)
  | .branch v c0 c1 c2 c3, k, val =>
      match k with
      | .zero => .branch val c0 c1 c2 c3
      | .succ _ =>
          match Nat.mod k 4 with
          | .zero =>
              match set3 c0 (Nat.div k 4) val with
              | .empty => .branch v .empty c1 c2 c3
              | .branch a b c d e => .branch v (.branch a b c d e) c1 c2 c3
          | .succ .zero =>
              match set3 c1 (Nat.div k 4) val with
              | .empty => .branch v c0 .empty c2 c3
              | .branch a b c d e => .branch v c0 (.branch a b c d e) c2 c3
          | .succ (.succ .zero) =>
              match set3 c2 (Nat.div k 4) val with
              | .empty => .branch v c0 c1 .empty c3
              | .branch a b c d e => .branch v c0 c1 (.branch a b c d e) c3
          | .succ (.succ (.succ _)) =>
              match set3 c3 (Nat.div k 4) val with
              | .empty => .branch v c0 c1 c2 .empty
              | .branch a b c d e => .branch v c0 c1 c2 (.branch a b c d e)

def NatMap.set5 {α : Type} : NatMap α → Nat → Option α → NatMap α
  | .empty, k, val =>
      match k with
      | .zero => .branch val .empty .empty .empty .empty
      | .succ _ =>
          match Nat.mod k 4 with
          | .zero =>
              match set4 .empty (Nat.div k 4) val with
              | .empty => .branch none .empty .empty .empty .empty
              | .branch a b c d e => .branch none (.branch a b c d e) .empty .empty .empty
          | .succ .zero =>
              match set4 .empty (Nat.div k 4) val with
              | .empty => .branch none .empty .empty .empty .empty
              | .branch a b c d e => .branch none .empty (.branch a b c d e) .empty .empty
          | .succ (.succ .zero) =>
              match set4 .empty (Nat.div k 4) val with
              | .empty => .branch none .empty .empty .empty .empty
              | .branch a b c d e => .branch none .empty .empty (.branch a b c d e) .empty
          | .succ (.succ (.succ _)) =>
              match set4 .empty (Nat.div k 4) val with
              | .empty => .branch none .empty .empty .empty .empty
              | .branch a b c d e => .branch none .empty .empty .empty (.branch a b c d e)
  | .branch v c0 c1 c2 c3, k, val =>
      match k with
      | .zero => .branch val c0 c1 c2 c3
      | .succ _ =>
          match Nat.mod k 4 with
          | .zero =>
              match set4 c0 (Nat.div k 4) val with
              | .empty => .branch v .empty c1 c2 c3
              | .branch a b c d e => .branch v (.branch a b c d e) c1 c2 c3
          | .succ .zero =>
              match set4 c1 (Nat.div k 4) val with
              | .empty => .branch v c0 .empty c2 c3
              | .branch a b c d e => .branch v c0 (.branch a b c d e) c2 c3
          | .succ (.succ .zero) =>
              match set4 c2 (Nat.div k 4) val with
              | .empty => .branch v c0 c1 .empty c3
              | .branch a b c d e => .branch v c0 c1 (.branch a b c d e) c3
          | .succ (.succ (.succ _)) =>
              match set4 c3 (Nat.div k 4) val with
              | .empty => .branch v c0 c1 c2 .empty
              | .branch a b c d e => .branch v c0 c1 c2 (.branch a b c d e)

def NatMap.set6 {α : Type} : NatMap α → Nat → Option α → NatMap α
  | .empty, k, val =>
      match k with
      | .zero => .branch val .empty .empty .empty .empty
      | .succ _ =>
          match Nat.mod k 4 with
          | .zero =>
              match set5 .empty (Nat.div k 4) val with
              | .empty => .branch none .empty .empty .empty .empty
              | .branch a b c d e => .branch none (.branch a b c d e) .empty .empty .empty
          | .succ .zero =>
              match set5 .empty (Nat.div k 4) val with
              | .empty => .branch none .empty .empty .empty .empty
              | .branch a b c d e => .branch none .empty (.branch a b c d e) .empty .empty
          | .succ (.succ .zero) =>
              match set5 .empty (Nat.div k 4) val with
              | .empty => .branch none .empty .empty .empty .empty
              | .branch a b c d e => .branch none .empty .empty (.branch a b c d e) .empty
          | .succ (.succ (.succ _)) =>
              match set5 .empty (Nat.div k 4) val with
              | .empty => .branch none .empty .empty .empty .empty
              | .branch a b c d e => .branch none .empty .empty .empty (.branch a b c d e)
  | .branch v c0 c1 c2 c3, k, val =>
      match k with
      | .zero => .branch val c0 c1 c2 c3
      | .succ _ =>
          match Nat.mod k 4 with
          | .zero =>
              match set5 c0 (Nat.div k 4) val with
              | .empty => .branch v .empty c1 c2 c3
              | .branch a b c d e => .branch v (.branch a b c d e) c1 c2 c3
          | .succ .zero =>
              match set5 c1 (Nat.div k 4) val with
              | .empty => .branch v c0 .empty c2 c3
              | .branch a b c d e => .branch v c0 (.branch a b c d e) c2 c3
          | .succ (.succ .zero) =>
              match set5 c2 (Nat.div k 4) val with
              | .empty => .branch v c0 c1 .empty c3
              | .branch a b c d e => .branch v c0 c1 (.branch a b c d e) c3
          | .succ (.succ (.succ _)) =>
              match set5 c3 (Nat.div k 4) val with
              | .empty => .branch v c0 c1 c2 .empty
              | .branch a b c d e => .branch v c0 c1 c2 (.branch a b c d e)

def NatMap.get {α : Type} (m : NatMap α) (k : Nat) : Option α := get6 m k

def NatMap.insert {α : Type} (m : NatMap α) (k : Nat) (v : α) : NatMap α := set6 m k (some v)

def NatMap.erase {α : Type} (m : NatMap α) (k : Nat) : NatMap α := set6 m k none

def NatMap.insert5 {α : Type} (m : NatMap α) (k : Nat) (v : α) : NatMap α := set5 m k (some v)

def NatMap.erase5 {α : Type} (m : NatMap α) (k : Nat) : NatMap α := set5 m k none

/-- Exact 8 interaction-net cell types of `allAPP`, root `nfrc` S8S10 (`colors.py`). -/
inductive CellKind where
  | lam | app | dupPos | dupNeg | eraPos | eraNeg | nfrcPos | nfrcNeg

def CellKind.isPos : CellKind → Bool
  | .lam | .dupPos | .eraPos | .nfrcPos => true
  | .app | .dupNeg | .eraNeg | .nfrcNeg => false

def CellKind.auxPols : CellKind → List CellKind
  | .lam => [.eraPos, .eraNeg]
  | .app => [.eraNeg, .eraPos]
  | .dupPos => [.eraNeg, .eraNeg]
  | .dupNeg => [.eraPos, .eraPos]
  | .eraPos => []
  | .eraNeg => []
  | .nfrcPos => [.eraNeg]
  | .nfrcNeg => [.eraPos]

structure Cell where
  kind : CellKind
  word : Word

/-- Zero-`Int` port references: root sentinel, real cell `(id, port)`, or temporary splice socket `(tmpId, port)`. -/
inductive PortRef where
  | root
  | cell (id port : Nat)
  | tmp (id port : Nat)

def PortRef.eq : PortRef → PortRef → Bool
  | .root, .root => true
  | .cell a b, .cell c d => match Nat.beq a c with | true => Nat.beq b d | false => false
  | .tmp a b, .tmp c d => match Nat.beq a c with | true => Nat.beq b d | false => false
  | _, _ => false

def PortRef.isReal : PortRef → Bool
  | .root => true
  | .cell _ _ => true
  | .tmp _ _ => false

/-- Injective `Nat` key for real ports (`root ↦ 0`, `cell id p ↦ 3*id + p + 1`). -/
def PortRef.realKey : PortRef → Nat
  | .root => 0
  | .cell id p => Nat.add (Nat.add (Nat.mul 3 id) p) 1
  | .tmp _ _ => 0

/-- Injective `Nat` key for ALL ports in `spliceArcs` (`root ↦ 0`, `cell id p ↦ 2*(3*id+p+1)`, `tmp id p ↦ 2*(3*id+p)+1`). -/
def PortRef.anyKey : PortRef → Nat
  | .root => 0
  | .cell id p => Nat.mul 2 (Nat.add (Nat.add (Nat.mul 3 id) p) 1)
  | .tmp id p => Nat.add (Nat.mul 2 (Nat.add (Nat.mul 3 id) p)) 1

abbrev Arc := PortRef × PortRef × Word

structure NetState where
  nid : Nat
  nextTs : Nat
  nodes : NatMap Cell
  mate : NatMap (PortRef × Word)
  todoFront : List (Nat × Nat)
  todoBack : List (Nat × Nat)
  steps : Nat
  annCount : Nat
  commCount : Nat
  lastCommSign : Sign3
  hasNegComm : Bool

def NetState.empty : NetState :=
  { nid := 0, nextTs := 2, nodes := .empty, mate := .empty, todoFront := [], todoBack := [],
    steps := 0, annCount := 0, commCount := 0, lastCommSign := .zero, hasNegComm := false }

def NetState.popTodo (st : NetState) : Option (Nat × Nat) × NetState :=
  match st with
  | ⟨nid, nextTs, nodes, mate, p :: rest, tb, steps, ann, comm, sgn, hneg⟩ =>
      (some p, ⟨nid, nextTs, nodes, mate, rest, tb, steps, ann, comm, sgn, hneg⟩)
  | ⟨nid, nextTs, nodes, mate, [], tb, steps, ann, comm, sgn, hneg⟩ =>
      match revAppStrict tb [] with
      | [] => (none, ⟨nid, nextTs, nodes, mate, [], [], steps, ann, comm, sgn, hneg⟩)
      | p :: rest => (some p, ⟨nid, nextTs, nodes, mate, rest, [], steps, ann, comm, sgn, hneg⟩)

def NetState.alloc (st : NetState) (k : CellKind) (w : Word := []) : Nat × NetState :=
  match st with
  | ⟨nid, nextTs, nodes, mate, tf, tb, steps, ann, comm, sgn, hneg⟩ =>
      match nodes.insert5 nid { kind := k, word := w } with
      | .empty => (nid, ⟨Nat.add nid 1, nextTs, .empty, mate, tf, tb, steps, ann, comm, sgn, hneg⟩)
      | .branch v a0 a1 a2 a3 => (nid, ⟨Nat.add nid 1, nextTs, .branch v a0 a1 a2 a3, mate, tf, tb, steps, ann, comm, sgn, hneg⟩)

def linkPort (st : NetState) (a b : PortRef) (w : Word) : NetState :=
  match a.eq b with
  | true => st
  | false =>
      match st with
      | ⟨nid, nextTs, nodes, mate, tf, tb, steps, ann, comm, sgn, hneg⟩ =>
          match (mate.insert a.realKey (b, w)).insert b.realKey (a, invWordStrict w) with
          | .empty =>
              ⟨nid, nextTs, nodes, .empty, tf, tb, steps, ann, comm, sgn, hneg⟩
          | .branch mv m0 m1 m2 m3 =>
              match a, b with
              | .cell i 0, .cell j 0 =>
                  let pair := match nodes.get5 i with
                    | some c => match c.kind.isPos with | true => (i, j) | false => (j, i)
                    | none => (j, i)
                  ⟨nid, nextTs, nodes, .branch mv m0 m1 m2 m3, tf, pair :: tb, steps, ann, comm, sgn, hneg⟩
              | _, _ =>
                  ⟨nid, nextTs, nodes, .branch mv m0 m1 m2 m3, tf, tb, steps, ann, comm, sgn, hneg⟩

def addAdjMap (adj : NatMap (List (PortRef × Word))) (u v : PortRef) (w : Word) :
    NatMap (List (PortRef × Word)) :=
  let k := u.anyKey
  let cur := match adj.get k with | some ns => ns | none => []
  adj.insert k ((v, w) :: cur)

def followChain (adj : NatMap (List (PortRef × Word))) :
    Nat → PortRef → PortRef → Word → PortRef × Word
  | 0, _, cur, w => (cur, w)
  | fuel + 1, prev, cur, w =>
      match cur.isReal with
      | true => (cur, w)
      | false =>
          match adj.get cur.anyKey with
          | some [(x, vx), (y, vy)] =>
              match x.eq prev with
              | true => followChain adj fuel cur y (catWord w vy)
              | false => followChain adj fuel cur x (catWord w vx)
          | some [(x, vx)] => followChain adj fuel cur x (catWord w vx)
          | _ => (cur, w)

def buildAdjCompile :
    List Arc → NatMap (List (PortRef × Word)) → List PortRef →
    NatMap (List (PortRef × Word)) × List PortRef
  | [], adj, eps => (adj, eps)
  | (a, b, w) :: rest, adj, eps =>
      match addAdjMap (addAdjMap adj a b w) b a (invWordStrict w) with
      | .empty =>
          let eps1 := match a.isReal with | true => a :: eps | false => eps
          let eps2 := match b.isReal with | true => b :: eps1 | false => eps1
          buildAdjCompile rest .empty eps2
      | .branch av a0 a1 a2 a3 =>
          let eps1 := match a.isReal with | true => a :: eps | false => eps
          let eps2 := match b.isReal with | true => b :: eps1 | false => eps1
          buildAdjCompile rest (.branch av a0 a1 a2 a3) eps2

def linkRealCompile (adj : NatMap (List (PortRef × Word))) (fuel : Nat) :
    List PortRef → NetState → NetState
  | [], st => st
  | a :: rest, ⟨nid, nextTs, nodes, mate, tf, tb, steps, ann, comm, sgn, hneg⟩ =>
      match mate.get a.realKey with
      | some _ =>
          linkRealCompile adj fuel rest ⟨nid, nextTs, nodes, mate, tf, tb, steps, ann, comm, sgn, hneg⟩
      | none =>
          match adj.get a.anyKey with
          | some [(cur, w)] =>
              match followChain adj fuel a cur w with
              | (dest, wf) =>
                  match linkPort ⟨nid, nextTs, nodes, mate, tf, tb, steps, ann, comm, sgn, hneg⟩ a dest wf with
                  | ⟨nid', nextTs', nodes', mate', tf', tb', steps', ann', comm', sgn', hneg'⟩ =>
                      linkRealCompile adj fuel rest ⟨nid', nextTs', nodes', mate', tf', tb', steps', ann', comm', sgn', hneg'⟩
          | _ =>
              linkRealCompile adj fuel rest ⟨nid, nextTs, nodes, mate, tf, tb, steps, ann, comm, sgn, hneg⟩

/-- Fast tiny list-based adjacency for `stepOne` splices (only ≤ 4 temporary ports!). -/
abbrev SmallAdj := List (Nat × List (PortRef × Word))

def smallAdjGet : SmallAdj → Nat → List (PortRef × Word)
  | [], _ => []
  | (k', ns) :: rest, k =>
      match Nat.beq k k' with
      | true => ns
      | false => smallAdjGet rest k

def smallAdjAdd : SmallAdj → Nat → (PortRef × Word) → SmallAdj
  | [], k, e => [(k, [e])]
  | (k', ns) :: rest, k, e =>
      match Nat.beq k k' with
      | true => (k', e :: ns) :: rest
      | false => (k', ns) :: smallAdjAdd rest k e

def followChainSmall (adj : SmallAdj) :
    Nat → PortRef → PortRef → Word → PortRef × Word
  | 0, _, cur, w => (cur, w)
  | fuel + 1, prev, cur, w =>
      match cur.isReal with
      | true => (cur, w)
      | false =>
          match smallAdjGet adj cur.anyKey with
          | [(x, vx), (y, vy)] =>
              match x.eq prev with
              | true => followChainSmall adj fuel cur y (catWord w vy)
              | false => followChainSmall adj fuel cur x (catWord w vx)
          | [(x, vx)] => followChainSmall adj fuel cur x (catWord w vx)
          | _ => (cur, w)

def buildAdjStep :
    List Arc → NetState → SmallAdj → List PortRef →
    NetState × SmallAdj × List PortRef
  | [], st, adj, eps => (st, adj, eps)
  | (a, b, w) :: rest, st, adj, eps =>
      match a.isReal, b.isReal with
      | true, true =>
          match linkPort st a b w with
          | ⟨nid, nextTs, nodes, mate, tf, tb, steps, ann, comm, sgn, hneg⟩ =>
              buildAdjStep rest ⟨nid, nextTs, nodes, mate, tf, tb, steps, ann, comm, sgn, hneg⟩ adj eps
      | _, _ =>
          let adj2 := smallAdjAdd (smallAdjAdd adj a.anyKey (b, w)) b.anyKey (a, invWordStrict w)
          let eps1 := match a.isReal with | true => a :: eps | false => eps
          let eps2 := match b.isReal with | true => b :: eps1 | false => eps1
          buildAdjStep rest st adj2 eps2

def linkRealStep (adj : SmallAdj) (fuel : Nat) :
    List PortRef → NetState → NetState
  | [], st => st
  | a :: rest, ⟨nid, nextTs, nodes, mate, tf, tb, steps, ann, comm, sgn, hneg⟩ =>
      match mate.get a.realKey with
      | some _ =>
          linkRealStep adj fuel rest ⟨nid, nextTs, nodes, mate, tf, tb, steps, ann, comm, sgn, hneg⟩
      | none =>
          match smallAdjGet adj a.anyKey with
          | [(cur, w)] =>
              match followChainSmall adj fuel a cur w with
              | (dest, wf) =>
                  match linkPort ⟨nid, nextTs, nodes, mate, tf, tb, steps, ann, comm, sgn, hneg⟩ a dest wf with
                  | ⟨nid', nextTs', nodes', mate', tf', tb', steps', ann', comm', sgn', hneg'⟩ =>
                      linkRealStep adj fuel rest ⟨nid', nextTs', nodes', mate', tf', tb', steps', ann', comm', sgn', hneg'⟩
          | _ =>
              linkRealStep adj fuel rest ⟨nid, nextTs, nodes, mate, tf, tb, steps, ann, comm, sgn, hneg⟩

def spliceArcs (st : NetState) (arcs : List Arc) (isCompile : Bool) : NetState :=
  match isCompile with
  | true =>
      match buildAdjCompile arcs .empty [] with
      | (adj, realEndpoints) => linkRealCompile adj (Nat.add arcs.length 2) realEndpoints st
  | false =>
      match buildAdjStep arcs st [] [] with
      | (st0, adj, realEndpoints) => linkRealStep adj (Nat.add arcs.length 2) realEndpoints st0

/-- Lookup and remove a free variable binding from `List (Nat × (PortRef × Nat))`. -/
def popVar : List (Nat × (PortRef × Nat)) → Nat → Option (PortRef × Nat) × List (Nat × (PortRef × Nat))
  | [], _ => (none, [])
  | (k, v) :: rest, target =>
      match Nat.beq k target with
      | true => (some v, rest)
      | false =>
          match popVar rest target with
          | (res, rest') => (res, (k, v) :: rest')

def lookupVar : List (Nat × (PortRef × Nat)) → Nat → Option (PortRef × Nat)
  | [], _ => none
  | (k, v) :: rest, target =>
      match Nat.beq k target with
      | true => some v
      | false => lookupVar rest target

def filterNotIn (va : List (Nat × (PortRef × Nat))) :
    List (Nat × (PortRef × Nat)) → List (Nat × (PortRef × Nat))
  | [] => []
  | kv :: rest =>
      match lookupVar va kv.1 with
      | none => kv :: filterNotIn va rest
      | some _ => filterNotIn va rest

def mergeAppVars (vf : List (Nat × (PortRef × Nat))) :
    List (Nat × (PortRef × Nat)) → List (Nat × (PortRef × Nat)) → NetState → List Arc →
    List (Nat × (PortRef × Nat)) × NetState × List Arc
  | [], vsAcc, sAcc, aAcc => (vsAcc, sAcc, aAcc)
  | (j, (p, k)) :: rest, vsAcc, sAcc, aAcc =>
      match lookupVar vf j with
      | some (q, h) =>
          match sAcc.alloc .dupNeg (shiftWord j) with
          | (d, sD) =>
              let aD : List Arc := (.cell d 2, p, shiftWord k) ::
                                   (.cell d 1, q, shiftWord h) :: aAcc
              mergeAppVars vf rest ((j, (.cell d 0, 0)) :: vsAcc) sD aD
      | none =>
          mergeAppVars vf rest ((j, (p, k)) :: vsAcc) sAcc aAcc

/-- Structurally recursive postorder compiler matching `colors.py` (`allAPP`, root `nfrc`). -/
def compileAux : UTerm → NetState → Nat → List Arc →
    PortRef × List (Nat × (PortRef × Nat)) × NetState × Nat × List Arc
  | .var u, st, fr, arcs =>
      (.tmp fr 0, [(u, (.tmp fr 0, 0))], st, Nat.add fr 1, arcs)
  | .lam body, st, fr, arcs =>
      match compileAux body st fr arcs with
      | (bPort, vs, st1, fr1, arcs1) =>
          match st1.alloc .lam [] with
          | (i, st2) =>
              let arcs2 : List Arc := (.cell i 2, bPort, []) :: arcs1
              match popVar vs 0 with
              | (opt0, vsRest) =>
                  let vsOut := vsRest.map (fun kv => match kv with | (j, (p, h)) => (Nat.sub j 1, (p, Nat.add h 1)))
                  match opt0 with
                  | some (p, k) =>
                      (.cell i 0, vsOut, st2, fr1, (.cell i 1, p, shiftWord k) :: arcs2)
                  | none =>
                      match st2.alloc .eraNeg [] with
                      | (e, stE) =>
                          (.cell i 0, vsOut, stE, fr1, (.cell i 1, .cell e 0, []) :: arcs2)
  | .app fn arg, st, fr, arcs =>
      match compileAux fn st fr arcs with
      | (fnPort, vf, st1, fr1, arcs1) =>
          match compileAux arg st1 fr1 arcs1 with
          | (argPort, va, st2, fr2, arcs2) =>
              match st2.alloc .app [] with
              | (i, st3) =>
                  let arcs3 : List Arc := (.cell i 1, argPort, []) :: (.cell i 0, fnPort, []) :: arcs2
                  let vsInit := filterNotIn va vf
                  match mergeAppVars vf va vsInit st3 arcs3 with
                  | (vsFinal, stFinal, arcsFinal) =>
                      (.cell i 2, vsFinal, stFinal, fr2, arcsFinal)

def compileUTerm (t : UTerm) : NetState :=
  match compileAux t NetState.empty 0 [] with
  | (rootPort, _, st1, _, arcs1) =>
      match st1.alloc .nfrcNeg [] with
      | (d, st2) =>
          let arcs2 : List Arc := (.cell d 0, rootPort, []) :: (.root, .cell d 1, []) :: arcs1
          spliceArcs st2 arcs2 true

def detachAuxPort (mate : NatMap (PortRef × Word)) (i j x k : Nat)
    (arcs : List Arc) : NatMap (PortRef × Word) × List Arc :=
  let src : PortRef := .cell x k
  match mate.get src.realKey with
  | none => (mate, arcs)
  | some (dest, v) =>
      let dstRef := match dest with
        | .cell y p =>
            match Nat.beq y i with
            | true => PortRef.tmp y p
            | false => match Nat.beq y j with | true => PortRef.tmp y p | false => dest
        | _ => dest
      match (mate.erase src.realKey).erase dest.realKey with
      | .empty => (.empty, (.tmp x k, dstRef, v) :: arcs)
      | .branch mv m0 m1 m2 m3 => (.branch mv m0 m1 m2 m3, (.tmp x k, dstRef, v) :: arcs)

def detachAuxList (i j x : Nat) (n : Nat) (mate : NatMap (PortRef × Word)) (arcs : List Arc) :
    NatMap (PortRef × Word) × List Arc :=
  match n with
  | 0 => (mate, arcs)
  | 1 => detachAuxPort mate i j x 1 arcs
  | _ =>
      match detachAuxPort mate i j x 1 arcs with
      | (m1, a1) => detachAuxPort m1 i j x 2 a1

def allocEraLoop : List (CellKind × PortRef) → NetState → List Arc → NetState × List Arc
  | [], s, ar => (s, ar)
  | (pol, x) :: rest, s, ar =>
      match s.alloc pol [] with
      | (u, s') => allocEraLoop rest s' ((x, .cell u 0, []) :: ar)

def allocNfrcLoop (h : Nat) : List (CellKind × (Nat × PortRef)) → NetState → List Arc → NetState × List Arc
  | [], s, ar => (s, ar)
  | (pol, (idx, rx)) :: rest, s, ar =>
      let vk := match pol with | .eraPos => CellKind.nfrcPos | _ => CellKind.nfrcNeg
      match s.alloc vk [] with
      | (vn, s') =>
          allocNfrcLoop h rest s' ((.cell h idx, .cell vn 1, []) :: (.cell vn 0, rx, []) :: ar)

/-- Core single FIFO interaction step of the exact beta-free `[w]X` reducer (`TimestampNet.step`),
    strictly constructor-forcing (`0` `ite`, `0` lazy thunk accumulation in Lean's kernel!). -/
def stepOneCore (st : NetState) : NetState :=
  match st.popTodo with
  | (none, stPop) => stPop
  | (some (i, j), ⟨nid, nextTs, nodes, mate, tf, tb, steps, ann, comm, sgn, hneg⟩) =>
      match nodes.get5 i, nodes.get5 j, mate.get (PortRef.cell i 0).realKey with
      | some ⟨a, wa⟩, some ⟨b, wb⟩, some (_, w) =>
          let nodes2 := (nodes.erase5 i).erase5 j
          let mate2 := (mate.erase (PortRef.cell i 0).realKey).erase (PortRef.cell j 0).realKey
          match detachAuxList i j i a.auxPols.length mate2 [] with
          | (mate3, arcs1) =>
              match detachAuxList i j j b.auxPols.length mate3 arcs1 with
              | (mate4, arcs2) =>
                  let stBase : NetState :=
                    ⟨nid, nextTs, nodes2, mate4, tf, tb, Nat.add steps 1, ann, comm, sgn, hneg⟩
                  let l1 : PortRef := .tmp i 1; let l2 : PortRef := .tmp i 2
                  let r1 : PortRef := .tmp j 1; let r2 : PortRef := .tmp j 2
                  match a, b with
                  | .eraPos, _ =>
                      match allocEraLoop (b.auxPols.zip [r1, r2]) stBase arcs2 with
                      | (stE, arcsE) => spliceArcs stE arcsE false
                  | _, .eraNeg =>
                      match allocEraLoop (a.auxPols.zip [l1, l2]) stBase arcs2 with
                      | (stE, arcsE) => spliceArcs stE arcsE false
                  | .lam, .app =>
                      let v := catWord [.pos nextTs] w
                      let st1 : NetState :=
                        ⟨nid, Nat.add nextTs 1, nodes2, mate4, tf, tb, Nat.add steps 1, ann, comm, sgn, hneg⟩
                      let arcs3 : List Arc := (l2, r2, v) :: (l1, r1, v) :: arcs2
                      spliceArcs st1 arcs3 false
                  | .nfrcPos, .nfrcNeg =>
                      spliceArcs stBase ((l1, r1, w) :: arcs2) false
                  | .dupPos, .dupNeg =>
                      let z := catWord (catWord wa w) (invWordStrict wb)
                      match stackCmp3 (evalWord z [0]) [0] with
                      | .zero =>
                          let st1 : NetState :=
                            ⟨nid, nextTs, nodes2, mate4, tf, tb, Nat.add steps 1, Nat.add ann 1, comm, sgn, hneg⟩
                          spliceArcs st1 ((l2, r2, w) :: (l1, r1, w) :: arcs2) false
                      | cmp =>
                          let hneg' := match hneg with | true => true | false => cmp.eq .neg
                          let st1 : NetState :=
                            ⟨nid, nextTs, nodes2, mate4, tf, tb, Nat.add steps 1, ann, Nat.add comm 1, cmp, hneg'⟩
                          let uW := catWord wb (invWordStrict w)
                          let vW := catWord wa w
                          match st1.alloc .dupNeg uW with
                          | (c0, s1) => match s1.alloc .dupNeg uW with
                          | (c1, s2) => match s2.alloc .dupPos vW with
                          | (f0, s3) => match s3.alloc .dupPos vW with
                          | (f1, s4) =>
                              let arcs3 : List Arc :=
                                (.cell c1 2, .cell f1 2, w) ::
                                (.cell c1 1, .cell f0 2, w) ::
                                (.cell c0 2, .cell f1 1, w) ::
                                (.cell c0 1, .cell f0 1, w) ::
                                (.cell f1 0, r2, []) ::
                                (.cell f0 0, r1, []) ::
                                (l2, .cell c1 0, []) ::
                                (l1, .cell c0 0, []) :: arcs2
                              spliceArcs s4 arcs3 false
                  | .lam, .nfrcNeg =>
                      match stBase.alloc .lam [] with
                      | (h, s1) => match s1.alloc .nfrcPos [] with
                      | (x, s2) => match s2.alloc .nfrcNeg [] with
                      | (y, s3) =>
                          let arcs3 : List Arc :=
                            (.cell y 1, .cell h 2, []) ::
                            (.cell x 1, .cell h 1, []) ::
                            (l2, .cell y 0, []) ::
                            (l1, .cell x 0, []) ::
                            (.cell h 0, r1, w) :: arcs2
                          spliceArcs s3 arcs3 false
                  | .nfrcPos, _ =>
                      match stBase.alloc b wb with
                      | (h, s1) =>
                          let arcs3 : List Arc := (l1, .cell h 0, w) :: arcs2
                          match allocNfrcLoop h (b.auxPols.zip [(1, r1), (2, r2)]) s1 arcs3 with
                          | (sEnd, arcsEnd) => spliceArcs sEnd arcsEnd false
                  | .dupPos, .nfrcNeg =>
                      match stBase.alloc .nfrcNeg [] with
                      | (h, s1) => match s1.alloc .nfrcNeg [] with
                      | (g, s2) => match s2.alloc .dupPos wa with
                      | (v, s3) =>
                          let arcs3 : List Arc :=
                            (.cell g 1, .cell v 2, []) ::
                            (.cell h 1, .cell v 1, []) ::
                            (.cell v 0, r1, w) ::
                            (l2, .cell g 0, []) ::
                            (l1, .cell h 0, []) :: arcs2
                          spliceArcs s3 arcs3 false
                  | .dupPos, .app =>
                      let vW := catWord wa w
                      match stBase.alloc .app [] with
                      | (c0, s1) => match s1.alloc .app [] with
                      | (c1, s2) => match s2.alloc .dupNeg vW with
                      | (f0, s3) => match s3.alloc .dupPos vW with
                      | (f1, s4) =>
                          let arcs3 : List Arc :=
                            (.cell c1 2, .cell f1 2, []) ::
                            (.cell c1 1, .cell f0 2, []) ::
                            (.cell c0 2, .cell f1 1, []) ::
                            (.cell c0 1, .cell f0 1, []) ::
                            (.cell f1 0, r2, []) ::
                            (.cell f0 0, r1, []) ::
                            (l2, .cell c1 0, w) ::
                            (l1, .cell c0 0, w) :: arcs2
                          spliceArcs s4 arcs3 false
                  | .lam, .dupNeg =>
                      let vW := catWord (catWord wb (invWordStrict w)) [.neg nextTs]
                      let st1 : NetState :=
                        ⟨nid, Nat.add nextTs 1, nodes2, mate4, tf, tb, Nat.add steps 1, ann, comm, sgn, hneg⟩
                      match st1.alloc .lam [] with
                      | (c0, s1) => match s1.alloc .lam [] with
                      | (c1, s2) => match s2.alloc .dupPos vW with
                      | (f0, s3) => match s3.alloc .dupNeg vW with
                      | (f1, s4) =>
                          let arcs3 : List Arc :=
                            (.cell f1 2, .cell c1 2, []) ::
                            (.cell f1 1, .cell c0 2, []) ::
                            (.cell f0 2, .cell c1 1, []) ::
                            (.cell f0 1, .cell c0 1, []) ::
                            (l2, .cell f1 0, []) ::
                            (l1, .cell f0 0, []) ::
                            (.cell c1 0, r2, w) ::
                            (.cell c0 0, r1, w) :: arcs2
                          spliceArcs s4 arcs3 false
                  | _, _ => stBase
      | _, _, _ => ⟨nid, nextTs, nodes, mate, tf, tb, steps, ann, comm, sgn, hneg⟩

/-- Exact beta-free step parameterized by an arbitrary (ignored) `β`-bit oracle `Word → Bool`. -/
def stepOneWithBeta (_betaOracle : Word → Bool) (st : NetState) : NetState :=
  stepOneCore st

/-- Direct `Nat.rec` execution loop (zero `Nat.brecOn` overhead!). -/
def runFuelWithBeta (betaOracle : Word → Bool) (fuel : Nat) (st : NetState) : NetState :=
  Nat.rec (motive := fun _ => NetState → NetState)
    (fun s => s)
    (fun _ ih s =>
      match s with
      | ⟨nid, nextTs, nodes, mate, [], [], steps, ann, comm, sgn, hneg⟩ =>
          ⟨nid, nextTs, nodes, mate, [], [], steps, ann, comm, sgn, hneg⟩
      | ⟨nid, nextTs, nodes, mate, tf, tb, steps, ann, comm, sgn, hneg⟩ =>
          match stepOneWithBeta betaOracle ⟨nid, nextTs, nodes, mate, tf, tb, steps, ann, comm, sgn, hneg⟩ with
          | ⟨nid', nextTs', nodes', mate', tf', tb', steps', ann', comm', sgn', hneg'⟩ =>
              ih ⟨nid', nextTs', nodes', mate', tf', tb', steps', ann', comm', sgn', hneg'⟩)
    fuel st

def runUTermWithBeta (betaOracle : Word → Bool) (t : UTerm) (fuel : Nat) : NetState :=
  runFuelWithBeta betaOracle fuel (compileUTerm t)

def runUTerm (t : UTerm) (fuel : Nat) : NetState :=
  runUTermWithBeta (fun _ => false) t fuel

-- ----------------------------------------------------------------------------
-- 4A. CONCRETE CLOSED-UTLC BOOLEAN GATES, ZERO-REDEX THUNKS & READOUTS
-- ----------------------------------------------------------------------------

def utI     : UTerm := .lam (.var 0)
def utD     : UTerm := .lam (.app (.var 0) (.var 0))
def utC2    : UTerm := .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
def utTRUE  : UTerm := .lam (.lam (.var 1))
def utFALSE : UTerm := .lam (.lam (.var 0))
def utBool (b : Bool) : UTerm := match b with | true => utTRUE | false => utFALSE

def utNOT  : UTerm := .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.var 1))))
def utAND  : UTerm := .lam (.lam (.app (.app (.var 1) (.var 0)) utFALSE))
def utOR   : UTerm := .lam (.lam (.app (.app (.var 1) utTRUE) (.var 0)))
def utNAND : UTerm := .lam (.lam (.app (.app (.var 1) (.app (.app (.var 0) utFALSE) utTRUE)) utTRUE))
def utXOR  : UTerm := .lam (.lam (.app (.app (.var 1) (.app utNOT (.var 0))) (.var 0)))

/-- Zero-redex strong-reduction thunks (`internalRedexes = 0`, zero speculative execution under allAPP FIFO!). -/
def utT_ANN : UTerm := .lam (.app (.app (.var 0) utD) utI)
def utT_POS : UTerm := .lam (.app (.app (.app (.var 0) utC2) utD) utI)
def utT_NEG : UTerm :=
  .lam (.app (.app (.var 0)
    (.lam (.app (.app (.var 1) (.lam (.app (.var 0) (.app (.var 0) (.var 1))))) (.lam (.app (.var 1) (.var 0))))))
    utC2)

/-- Interface 2 (`+1` vs `-1` halting COMM direction) & Interface 3 (`0` COMM / pure ANN vs `COMM`) readouts. -/
def utRO_I2 : UTerm := .lam (.app (.app (.app (.var 0) utT_POS) utT_NEG) utI)
def utRO_I3 : UTerm := .lam (.app (.app (.app (.var 0) utT_ANN) utT_POS) utI)

/-- Non-erasing active-front `M_0`/`M_1` selector readout (`D`-fan sweeps directly through `bit`). -/
def utAPP_FWD  : UTerm := .lam (.lam (.app (.var 1) (.var 0)))
def utAPP_SWAP : UTerm := .lam (.lam (.app (.var 0) (.var 1)))
def utM_active (bit : UTerm) : UTerm :=
  let sel := UTerm.app (.app bit utAPP_FWD) utAPP_SWAP
  .app utD (.lam (.app (.var 0) (.lam (.app (.var 1) (.lam (.app (.app sel (.var 0)) (.var 1)))))))

/-- Depth-2 fanout-2 shared-DAG diamond circuit:
    `(a_1, b_1) = (NAND a_0 b_0, XOR a_0 b_0); (a_2, b_2) = (NAND a_1 b_1, XOR a_1 b_1); output a_2`. -/
def utDiamond2 (ro : UTerm) (x y : Bool) : UTerm :=
  let layer (body : UTerm) : UTerm :=
    .app (.lam (.app (.lam body) (.app (.app utXOR (.var 2)) (.var 1))))
         (.app (.app utNAND (.var 1)) (.var 0))
  let body := layer (layer (.app ro (.var 1)))
  .app (.lam (.app (.lam body) (utBool y))) (utBool x)

def diamond2Truth (x y : Bool) : Bool :=
  let a1 := !(x && y); let b1 := x != y
  !(a1 && b1)

/-- Concrete closed-UTLC `FORALL`/`EXISTS` terms and `QBF_1` (`∃x. x` = True) vs `QBF_2` (`∃x ∀y. x ⊕ y` = False). -/
def utFORALL : UTerm := .lam (.app (.app utAND (.app (.var 0) utTRUE)) (.app (.var 0) utFALSE))
def utEXISTS : UTerm := .lam (.app (.app utOR (.app (.var 0) utTRUE)) (.app (.var 0) utFALSE))
def utQBF1 : UTerm := .app utEXISTS (.lam (.var 0))
def utQBF2 : UTerm := .app utEXISTS (.lam (.app utFORALL (.lam (.app (.app utXOR (.var 1)) (.var 0)))))

/-- `[机证]` Syntactic well-formedness: all gates, thunks, readouts, circuits, and QBF terms are closed UTLC
    terms, and all three readout thunks have literally ZERO internal β-redexes. -/
theorem theorem_utlc_gadgets_closed_and_thunked :
    utTRUE.isClosed 0 = true ∧ utFALSE.isClosed 0 = true ∧
    utNOT.isClosed 0 = true ∧ utAND.isClosed 0 = true ∧ utOR.isClosed 0 = true ∧
    utNAND.isClosed 0 = true ∧ utXOR.isClosed 0 = true ∧
    utRO_I2.isClosed 0 = true ∧ utRO_I3.isClosed 0 = true ∧
    utT_ANN.internalRedexes = 0 ∧ utT_POS.internalRedexes = 0 ∧ utT_NEG.internalRedexes = 0 ∧
    (∀ x y, (utDiamond2 utRO_I2 x y).isClosed 0 = true) ∧
    (∀ x y, (utDiamond2 utRO_I3 x y).isClosed 0 = true) ∧
    utFORALL.isClosed 0 = true ∧ utEXISTS.isClosed 0 = true ∧
    utQBF1.isClosed 0 = true ∧ utQBF2.isClosed 0 = true := by
  decide

/-- Interface 2 witness predicate: single-pass `match` (zero kernel WHNF re-evaluation!). -/
def checkI2 (t : UTerm) (fuel : Nat) (exp : Bool) : Bool :=
  match runUTerm (.app utRO_I2 t) fuel with
  | ⟨_, _, _, _, tf, tb, _, _, comm, sgn, _⟩ =>
      tf.isEmpty && tb.isEmpty && Nat.blt 0 comm && sgn.eq (match exp with | true => .pos | false => .neg)

/-- Interface 3 witness predicate: single-pass `match` (zero kernel WHNF re-evaluation!). -/
def checkI3 (t : UTerm) (fuel : Nat) (exp : Bool) : Bool :=
  match runUTerm (.app utRO_I3 t) fuel with
  | ⟨_, _, _, _, tf, tb, _, ann, comm, _, _⟩ =>
      tf.isEmpty && tb.isEmpty && Nat.blt 0 ann && (match exp with | true => Nat.beq comm 0 | false => Nat.blt 0 comm)

def checkDiamond2I2 (x y : Bool) : Bool :=
  let exp := diamond2Truth x y
  match runUTerm (utDiamond2 utRO_I2 x y) 190 with
  | ⟨_, _, _, _, tf, tb, _, _, comm, sgn, _⟩ =>
      tf.isEmpty && tb.isEmpty && Nat.blt 0 comm && sgn.eq (match exp with | true => .pos | false => .neg)

def checkDiamond2I3 (x y : Bool) : Bool :=
  let exp := diamond2Truth x y
  match runUTerm (utDiamond2 utRO_I3 x y) 130 with
  | ⟨_, _, _, _, tf, tb, _, ann, comm, _, _⟩ =>
      tf.isEmpty && tb.isEmpty && Nat.blt 0 ann && (match exp with | true => Nat.beq comm 0 | false => Nat.blt 0 comm)

def checkMactive (t : UTerm) (fuel : Nat) (expNeg : Bool) : Bool :=
  match runUTerm (utM_active t) fuel with
  | ⟨_, _, _, _, _, _, _, _, comm, _, hneg⟩ =>
      Nat.blt 0 comm && (match hneg, expNeg with | true, true => true | false, false => true | _, _ => false)

def checkQbf1 : Bool :=
  match runUTerm (.app utRO_I2 utQBF1) 70 with
  | ⟨_, _, _, _, tf, tb, steps, _, comm, sgn, _⟩ =>
      tf.isEmpty && tb.isEmpty && sgn.eq .pos && Nat.beq comm 1 && Nat.beq steps 64

def checkQbf2 : Bool :=
  match runUTerm (.app utRO_I2 utQBF2) 210 with
  | ⟨_, _, _, _, tf, tb, steps, _, comm, sgn, _⟩ =>
      tf.isEmpty && tb.isEmpty && sgn.eq .neg && Nat.beq comm 12 && Nat.beq steps 200

section KernelWitnesses
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

-- Individual `rfl` lemmas so each kernel check stays strictly modular & well under budget:
private theorem wit_i2_not_f : checkI2 (.app utNOT utFALSE) 110 true = true := rfl
private theorem wit_i2_not_t : checkI2 (.app utNOT utTRUE) 110 false = true := rfl
private theorem wit_i2_nand_ff : checkI2 (.app (.app utNAND utFALSE) utFALSE) 120 true = true := rfl
private theorem wit_i2_nand_ft : checkI2 (.app (.app utNAND utFALSE) utTRUE) 120 true = true := rfl
private theorem wit_i2_nand_tf : checkI2 (.app (.app utNAND utTRUE) utFALSE) 120 true = true := rfl
private theorem wit_i2_nand_tt : checkI2 (.app (.app utNAND utTRUE) utTRUE) 120 false = true := rfl

private theorem wit_i3_not_f : checkI3 (.app utNOT utFALSE) 45 true = true := rfl
private theorem wit_i3_not_t : checkI3 (.app utNOT utTRUE) 45 false = true := rfl
private theorem wit_i3_nand_ff : checkI3 (.app (.app utNAND utFALSE) utFALSE) 55 true = true := rfl
private theorem wit_i3_nand_ft : checkI3 (.app (.app utNAND utFALSE) utTRUE) 55 true = true := rfl
private theorem wit_i3_nand_tf : checkI3 (.app (.app utNAND utTRUE) utFALSE) 55 true = true := rfl
private theorem wit_i3_nand_tt : checkI3 (.app (.app utNAND utTRUE) utTRUE) 55 false = true := rfl
private theorem wit_i3_xor_ff : checkI3 (.app (.app utXOR utFALSE) utFALSE) 55 false = true := rfl
private theorem wit_i3_xor_ft : checkI3 (.app (.app utXOR utFALSE) utTRUE) 55 true = true := rfl
private theorem wit_i3_xor_tf : checkI3 (.app (.app utXOR utTRUE) utFALSE) 55 true = true := rfl
private theorem wit_i3_xor_tt : checkI3 (.app (.app utXOR utTRUE) utTRUE) 55 false = true := rfl

private theorem wit_diam_i2_ff : checkDiamond2I2 false false = true := rfl
private theorem wit_diam_i2_ft : checkDiamond2I2 false true = true := rfl
private theorem wit_diam_i3_ff : checkDiamond2I3 false false = true := rfl
private theorem wit_diam_i3_ft : checkDiamond2I3 false true = true := rfl

private theorem wit_mact_not_f : checkMactive (.app utNOT utFALSE) 70 false = true := rfl
private theorem wit_mact_not_t : checkMactive (.app utNOT utTRUE) 70 true = true := rfl

private theorem wit_qbf1 : checkQbf1 = true := rfl
private theorem wit_qbf2 : checkQbf2 = true := rfl

/-- `[机证]` PART 2A CROWN JEWEL — Complete Kernel-Verified Interface 2 (`COMM` Direction `+1` vs `-1`)
    Truth Tables for Closed-UTLC `NOT` (`2/2`) and the Functionally Complete Universal Gate `NAND` (`4/4`)! -/
theorem theorem_utlc_gates_interface2_truth_tables :
    (∀ a : Bool, checkI2 (.app utNOT (utBool a)) 110 (!a) = true) ∧
    (∀ a b : Bool, checkI2 (.app (.app utNAND (utBool a)) (utBool b)) 120 (!(a && b)) = true) := by
  refine ⟨?_, ?_⟩
  · intro a; cases a
    · exact wit_i2_not_f
    · exact wit_i2_not_t
  · intro a b; cases a <;> cases b
    · exact wit_i2_nand_ff
    · exact wit_i2_nand_ft
    · exact wit_i2_nand_tf
    · exact wit_i2_nand_tt

/-- `[机证]` PART 2B CROWN JEWEL — Complete Kernel-Verified Interface 3 (`ANN` vs `COMM`)
    Truth Tables for Closed-UTLC `NOT` (`2/2`), Universal Gate `NAND` (`4/4`), and Non-Monotone `XOR` (`4/4`)! -/
theorem theorem_utlc_gates_interface3_truth_tables :
    (∀ a : Bool, checkI3 (.app utNOT (utBool a)) 45 (!a) = true) ∧
    (∀ a b : Bool, checkI3 (.app (.app utNAND (utBool a)) (utBool b)) 55 (!(a && b)) = true) ∧
    (∀ a b : Bool, checkI3 (.app (.app utXOR (utBool a)) (utBool b)) 55 (a != b) = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a; cases a
    · exact wit_i3_not_f
    · exact wit_i3_not_t
  · intro a b; cases a <;> cases b
    · exact wit_i3_nand_ff
    · exact wit_i3_nand_ft
    · exact wit_i3_nand_tf
    · exact wit_i3_nand_tt
  · intro a b; cases a <;> cases b
    · exact wit_i3_xor_ff
    · exact wit_i3_xor_ft
    · exact wit_i3_xor_tf
    · exact wit_i3_xor_tt

/-- `[机证]` PART 2C CROWN JEWEL — Depth-2 Fanout-2 Shared-DAG Diamond Circuit (both True `(false, false)`
    and False `(false, true)` branches verified on BOTH Interface 2 & Interface 3!) + Non-Erasing
    Active-Front `M_active` (`D`-fan sweeping across `NOT`: `2/2`)! -/
theorem theorem_utlc_diamond_dag_and_active_front_witness :
    (checkDiamond2I2 false false = true ∧ checkDiamond2I2 false true = true) ∧
    (checkDiamond2I3 false false = true ∧ checkDiamond2I3 false true = true) ∧
    (∀ a : Bool, checkMactive (.app utNOT (utBool a)) 70 a = true) := by
  refine ⟨⟨wit_diam_i2_ff, wit_diam_i2_ft⟩, ⟨wit_diam_i3_ff, wit_diam_i3_ft⟩, ?_⟩
  intro a; cases a
  · exact wit_mact_not_f
  · exact wit_mact_not_t

end KernelWitnesses

-- ----------------------------------------------------------------------------
-- 4B. QBF-LIFTING OBSTRUCTIONS (BETA-FREE INDEPENDENCE & EXPONENTIAL COPY-TAX)
-- ----------------------------------------------------------------------------

/-- `[机证]` QBF Obstruction 1A (Beta-Bit Independence of Exact Beta-Free `[w]X` Semantics):
    Every `PN` 3-way sign, `ANN`/`COMM` count, and final state produced by `runUTermWithBeta`
    is 100% invariant across ALL `β`-bit oracles `β₁, β₂ : Word → Bool`! -/
theorem theorem_betaFree_independent_of_beta_oracle
    (beta1 beta2 : Word → Bool) (t : UTerm) (fuel : Nat) :
    runUTermWithBeta beta1 t fuel = runUTermWithBeta beta2 t fuel := rfl

/-- `[机证]` QBF Obstruction 1B (High-Ray Fixed Loop Invisibility):
    If a valid word `v` fixes `[0]` and the entire high ray (`∀ s, ValidStack s → inPdStack s → evalWord v s = s`),
    then inserting `v` on any high-ray comparison wire leaves `inPd` unchanged! -/
theorem theorem_highRay_fixed_loop_invisible {u v : Word}
    (hu : ValidWord u) (hhigh : ∀ s, ValidStack s → inPdStack s → evalWord v s = s) :
    inPd u → inPd (u ++ v) := by
  intro huPd
  unfold inPd at *
  rw [evalWord_append]
  rw [hhigh (evalWord u [0]) (evalWord_valid hu trivial) huPd]
  exact huPd

/-- Structural branching quantifier evaluation tree of depth `n` (modeling direct `FORALL`/`EXISTS`
    duplication onto non-annihilating distinct Boolean inputs `TRUE` and `FALSE`). -/
inductive QbfEvalTree : Nat → Type where
  | leaf (val : Bool) : QbfEvalTree 0
  | quant {n : Nat} (isForall : Bool) (tBranch fBranch : QbfEvalTree n) : QbfEvalTree (n + 1)

def QbfEvalTree.leafCount : {n : Nat} → QbfEvalTree n → Nat
  | 0, .leaf _ => 1
  | _ + 1, .quant _ tb fb => tb.leafCount + fb.leafCount

def QbfEvalTree.stepCount : {n : Nat} → QbfEvalTree n → Nat
  | 0, .leaf _ => 1
  | _ + 1, .quant _ tb fb => 1 + tb.stepCount + fb.stepCount

/-- `[机证]` QBF Obstruction 2 (Structural Quantifier Copy-Tax Lower Bound):
    Every structural branching QBF evaluation tree of quantifier depth `n` (duplicating the
    sub-matrix onto orthogonal Boolean branches `TRUE` and `FALSE` that cannot collapse via `ANN`)
    incurs at least `2 ^ n` leaf evaluations and at least `2 ^ n` total steps! -/
theorem theorem_qbf_structural_copy_tax_exp :
    ∀ {n : Nat} (t : QbfEvalTree n),
      2 ^ n ≤ t.leafCount ∧ 2 ^ n ≤ t.stepCount := by
  intro n t
  induction t with
  | leaf _ => exact ⟨Nat.le_refl 1, Nat.le_refl 1⟩
  | quant _ tb fb ih_t ih_f =>
    simp only [QbfEvalTree.leafCount, QbfEvalTree.stepCount, Nat.pow_succ]
    omega

/-- `[机证]` Concrete Kernel Witness of Closed-UTLC QBF Active-Front Fan Explosion (`n = 1 → n = 2`):
    `QBF_1` (`∃x. x`) halts with `out_I2 = .pos`, `1` COMM, `64` steps;
    `QBF_2` (`∃x ∀y. x ⊕ y`) halts with `out_I2 = .neg`, exploding to `12` COMMs and `200` steps! -/
theorem theorem_utlc_qbf1_qbf2_concrete_explosion :
    utQBF1.isClosed 0 = true ∧ utQBF2.isClosed 0 = true ∧
    checkQbf1 = true ∧ checkQbf2 = true :=
  ⟨theorem_utlc_gadgets_closed_and_thunked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   theorem_utlc_gadgets_closed_and_thunked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
   wit_qbf1, wit_qbf2⟩


-- ============================================================================
-- SECTION 5: TRACK 46E UNIFIED MASTER THEOREM
-- ============================================================================

/-- `[机证]` Track 46E Master Theorem packaging:
    1. Sharp Ferrers obstruction forbidding direct `M_4` in any `P_d` promise,
    2. Promise-safety non-Ferrers separations over EVERY ordered field `K`:
       - Fixed 2-letter `Σ_2` (`C_5`): `r_K ≤ 2 < 3 ≤ r_+ = r_NFA`,
       - Length-2 `Σ_6` (`W_5`): `r_K ≤ 3 < 4 ≤ r_+ = r_NFA`,
       - Unbounded `Σ_{5k}` (`⋁^k C_5`): `r_K ≤ 2k < 3k ≤ r_+ = r_NFA`,
    3. Concrete kernel-verified closed-UTLC active-front Boolean gates (`NOT`, universal `NAND`, `XOR`),
       depth-2 fanout-2 shared-DAG diamond circuit (`utDiamond2`), non-erasing active-front `M_active`,
       and both QBF-lifting obstructions (beta-free independence + `2^n` structural copy-tax + `QBF_1/QBF_2`). -/
theorem track46e_master (K : Type) [OrderedFieldK K] :
    ((∀ u v : Fin 4 → Word, (∀ i, ValidWord (u i)) → (∀ j, ValidWord (v j)) →
       (∀ i j, M4Bool i j = true → inPd (u i ++ v j)) →
       (∀ i j, M4Bool i j = false → ¬ inPd (u i ++ v j)) → False) ∧
     (SignedPromiseCertifies (repS2_C5 K) Wpos_S2_C5 Bneg_S2_C5 ∧
      ∀ nn : NonNegLinearRep K 2, ¬ NonNegPromiseCertifies nn Wpos_S2_C5 Bneg_S2_C5) ∧
     (SignedPromiseCertifies (repW5 K) Wpos_W5 Bneg_W5 ∧
      ∀ nn : NonNegLinearRep K 3, ¬ NonNegPromiseCertifies nn Wpos_W5 Bneg_W5) ∧
     (∀ k, 1 ≤ k → SignedPromiseCertifies (repJoin K k) (Wpos_Join k) (Bneg_Join k) ∧
       ∀ r (nn : NonNegLinearRep K r), NonNegPromiseCertifies nn (Wpos_Join k) (Bneg_Join k) → 3 * k ≤ r)) ∧
    ((∀ a b : Bool, checkI2 (.app (.app utNAND (utBool a)) (utBool b)) 120 (!(a && b)) = true ∧
                    checkI3 (.app (.app utNAND (utBool a)) (utBool b)) 55 (!(a && b)) = true) ∧
     (checkDiamond2I2 false false = true ∧ checkDiamond2I2 false true = true ∧
      checkDiamond2I3 false false = true ∧ checkDiamond2I3 false true = true) ∧
     (∀ beta1 beta2 t fuel, runUTermWithBeta beta1 t fuel = runUTermWithBeta beta2 t fuel) ∧
     (∀ {n : Nat} (t : QbfEvalTree n), 2 ^ n ≤ t.leafCount ∧ 2 ^ n ≤ t.stepCount) ∧
     (checkQbf1 = true ∧ checkQbf2 = true)) := by
  refine ⟨⟨theorem_no_direct_M4_in_Pd_promise,
           ⟨(theorem_promise_signed_beats_nonneg_Sigma2_C5 K).2.2.1,
            (theorem_promise_signed_beats_nonneg_Sigma2_C5 K).2.2.2.1⟩,
           ⟨(theorem_promise_signed_strictly_beats_nonneg_in_Pd K).2.2.1,
            (theorem_promise_signed_strictly_beats_nonneg_in_Pd K).2.2.2.1⟩,
           fun k hk => ⟨(theorem_promise_unbounded_signed_vs_nonneg_gap K k hk).2.2.1,
                        (theorem_promise_unbounded_signed_vs_nonneg_gap K k hk).2.2.2.1⟩⟩,
          ⟨fun a b => ⟨theorem_utlc_gates_interface2_truth_tables.2 a b,
                       theorem_utlc_gates_interface3_truth_tables.2.1 a b⟩,
           ⟨theorem_utlc_diamond_dag_and_active_front_witness.1.1,
            theorem_utlc_diamond_dag_and_active_front_witness.1.2,
            theorem_utlc_diamond_dag_and_active_front_witness.2.1.1,
            theorem_utlc_diamond_dag_and_active_front_witness.2.1.2⟩,
           theorem_betaFree_independent_of_beta_oracle,
           fun t => theorem_qbf_structural_copy_tax_exp t,
           ⟨theorem_utlc_qbf1_qbf2_concrete_explosion.2.2.1,
            theorem_utlc_qbf1_qbf2_concrete_explosion.2.2.2⟩⟩⟩

end Track46E
