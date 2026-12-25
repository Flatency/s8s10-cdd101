/-!
# Sprint 59E: Machine-Certified Closure of the 12th Global Unfiltered Atlas Family
# `Cpl_3way_L5R3_B3_N5(2772)` (`1,816` Words) as Side A: Exact `r_K = 3 < 4 = r_+ = r_NFA`

* Standalone pure Lean 4.24.0 core `Init` with zero extra module dependencies.
* Proves over EVERY `[OrderedFieldK K]` that the entire unfiltered 1,816-word trace
  `(W_Cpl3Way, B_Cpl3Way)` of closed UTLC term `utCpl3Way` (`astSize = 79`) is `P_d`-sound
  and satisfies EXACT `r_K = 3 < 4 = r_+ = r_NFA`:
  - `3 <= r_K` and `4 <= r_+ = r_NFA` via the embedded 7-vertex, 12-edge `H_7` core;
  - `r_K <= 3` via our compact `max_digits = 5` (`max_abs_entry = 17,311`) `M_3(Z)` WFA3
    (`256` active + `277` zero matrices, including order-4 `SL_3(Z)` generator `M[-1]^4 = I_3`);
  - `r_+ <= r_NFA <= 4` via the 4-state NFA (`init = m4_1`, `acc = m4_15`, `148` custom,
    `289` full, `277` zero) certified jointly across all 1,816 unfiltered words.
-/

namespace Track59ECpl3Way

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


-- Congruence lemmas transferring rank certificates across set-equivalent promises
theorem SignedPromiseCertifies_iff {K : Type} [FieldK K] {r : Nat} {rep : LinearRep K r}
    {W1 B1 W2 B2 : Word → Prop} (hW : ∀ w, W1 w ↔ W2 w) (hB : ∀ w, B1 w ↔ B2 w) :
    SignedPromiseCertifies rep W1 B1 ↔ SignedPromiseCertifies rep W2 B2 :=
  ⟨fun h => ⟨fun w hw => h.1 w ((hW w).mpr hw), fun b hb => h.2 b ((hB b).mpr hb)⟩,
   fun h => ⟨fun w hw => h.1 w ((hW w).mp hw), fun b hb => h.2 b ((hB b).mp hb)⟩⟩

theorem NonNegPromiseCertifies_iff {K : Type} [OrderedFieldK K] {r : Nat} {nn : NonNegLinearRep K r}
    {W1 B1 W2 B2 : Word → Prop} (hW : ∀ w, W1 w ↔ W2 w) (hB : ∀ w, B1 w ↔ B2 w) :
    NonNegPromiseCertifies nn W1 B1 ↔ NonNegPromiseCertifies nn W2 B2 :=
  SignedPromiseCertifies_iff hW hB

theorem NFAPromiseCertifies_iff {r : Nat} {A : PromiseSafeNFA r}
    {W1 B1 W2 B2 : Word → Prop} (hW : ∀ w, W1 w ↔ W2 w) (hB : ∀ w, B1 w ↔ B2 w) :
    NFAPromiseCertifies A W1 B1 ↔ NFAPromiseCertifies A W2 B2 :=
  ⟨fun h => ⟨fun w hw => h.1 w ((hW w).mpr hw), fun b hb => h.2 b ((hB b).mpr hb)⟩,
   fun h => ⟨fun w hw => h.1 w ((hW w).mp hw), fun b hb => h.2 b ((hB b).mp hb)⟩⟩


-- ============================================================================
-- SECTION 6: CLOSED UTLC TERM `utCpl3Way` & 7-VERTEX 12-EDGE `H_7` LOWER BOUNDS
-- ============================================================================

def utCpl3Way : UTerm := (.app (.lam (.app (.lam (.app (.app (.app (.app (.app (.app (.var 1) (.var 1)) (.var 1)) (.var 1)) (.var 1)) (.app (.var 1) (.app (.var 1) (.var 1)))) (.app (.var 0) (.var 1)))) (.lam (.lam (.lam (.app (.app (.lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.var 0)))) (.app (.var 1) (.var 0))))) (.var 0))))))) (.lam (.lam (.lam (.lam (.lam (.app (.app (.lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.app (.var 5) (.var 0)))))) (.app (.var 1) (.var 0))))) (.var 1))))))))
theorem utCpl3Way_isClosed : utCpl3Way.isClosed 0 = true := rfl
theorem utCpl3Way_astSize : utCpl3Way.astSize = 79 := rfl

def Cpl3WayH7Edge (i j : Fin 7) : Prop :=
  (i = 0 ∧ j = 6) ∨
  (i = 1 ∧ j = 0) ∨
  (i = 1 ∧ j = 2) ∨
  (i = 1 ∧ j = 5) ∨
  (i = 2 ∧ j = 0) ∨
  (i = 2 ∧ j = 5) ∨
  (i = 3 ∧ j = 0) ∨
  (i = 3 ∧ j = 4) ∨
  (i = 3 ∧ j = 5) ∨
  (i = 3 ∧ j = 6) ∨
  (i = 4 ∧ j = 6) ∨
  (i = 5 ∧ j = 4)

theorem cpl3WayH7_not_3_colorable (c : Fin 7 → Fin 3)
    (hc : ∀ i j, Cpl3WayH7Edge i j → c i ≠ c j) : False := by
  have n06 : (c 0).val ≠ (c 6).val := fun h => hc 0 6 (Or.inl ⟨rfl, rfl⟩) (Fin.ext h)
  have n10 : (c 1).val ≠ (c 0).val := fun h => hc 1 0 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Fin.ext h)
  have n12 : (c 1).val ≠ (c 2).val := fun h => hc 1 2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Fin.ext h)
  have n15 : (c 1).val ≠ (c 5).val := fun h => hc 1 5 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (Fin.ext h)
  have n20 : (c 2).val ≠ (c 0).val := fun h => hc 2 0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) (Fin.ext h)
  have n25 : (c 2).val ≠ (c 5).val := fun h => hc 2 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))) (Fin.ext h)
  have n30 : (c 3).val ≠ (c 0).val := fun h => hc 3 0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))) (Fin.ext h)
  have n34 : (c 3).val ≠ (c 4).val := fun h => hc 3 4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))) (Fin.ext h)
  have n35 : (c 3).val ≠ (c 5).val := fun h => hc 3 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))) (Fin.ext h)
  have n36 : (c 3).val ≠ (c 6).val := fun h => hc 3 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))) (Fin.ext h)
  have n46 : (c 4).val ≠ (c 6).val := fun h => hc 4 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))) (Fin.ext h)
  have n54 : (c 5).val ≠ (c 4).val := fun h => hc 5 4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl⟩)))))))))))) (Fin.ext h)
  have b0 := (c 0).isLt; have b1 := (c 1).isLt; have b2 := (c 2).isLt; have b3 := (c 3).isLt
  have b4 := (c 4).isLt; have b5 := (c 5).isLt; have b6 := (c 6).isLt
  omega

theorem theorem_Cpl3WayH7_universal_lower_bounds (K : Type) [OrderedFieldK K]
    (W B : Word → Prop) (u v : Fin 7 → Word)
    (hdiag : ∀ i : Fin 7, W (u i ++ v i))
    (hedge : ∀ i j : Fin 7, Cpl3WayH7Edge i j → B (u i ++ v j)) :
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B) := by
  let idx3 : Fin 3 → Fin 7 := fun i =>
    match i.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨0, by decide⟩
  have hrk : ∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B := by
    exact (theorem_triangular_Km_rank_ge_m K 3 W B (fun i => u (idx3 i)) (fun i => v (idx3 i))
      (fun i => hdiag (idx3 i))
      (fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
        dsimp only at hij
        have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hedge 1 2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        · exact hedge 1 0 (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact hedge 2 0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))).1
  have hnn : ∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B := by
    intro r hr nn hcert
    rcases theorem_nonneg_promise_ge_chromatic K nn W B u v Cpl3WayH7Edge hcert hdiag hedge with ⟨c, hc⟩
    exact cpl3WayH7_not_3_colorable (fun i => ⟨(c i).val, by have := (c i).isLt; omega⟩)
      (fun i j hij heq => hc i j hij (Fin.ext (by simpa using congrArg Fin.val heq)))
  exact ⟨hrk, hnn, fun r hr A hA => hnn r hr (nfaToNonNeg K A) (theorem_nfa_compiles_to_nonneg K A W B hA)⟩

def cpl3WayH7U : Fin 7 → Word
  | ⟨0, _⟩ => [.pos 4, .neg 9, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 28, .neg 37, .neg 46, .pos 1, .pos 37, .neg 45, .neg 60, .pos 1, .pos 45, .neg 37, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨1, _⟩ => [.pos 4, .neg 9, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 57, .neg 51, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨2, _⟩ => [.pos 4, .neg 9, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 68, .neg 51, .neg 58, .neg 64, .pos 1, .pos 58, .pos 51, .neg 63, .neg 71, .pos 1, .pos 63, .neg 51, .neg 58, .pos 1, .pos 51, .neg 57, .neg 67, .neg 79, .neg 87, .neg 1, .neg 4, .neg 10, .pos 1, .pos 4, .neg 15, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 57, .neg 51, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨3, _⟩ => [.pos 4, .neg 9, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 45, .neg 37, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨4, _⟩ => [.pos 4, .neg 9, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 28, .neg 37, .neg 46, .pos 1, .pos 37, .neg 45, .neg 60, .pos 1, .pos 45, .neg 37, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨5, _⟩ => [.pos 190, .pos 165, .neg 166, .neg 215]
  | ⟨_, _⟩ => [.pos 14, .neg 15, .pos 1, .pos 73, .pos 69, .pos 64, .pos 58, .pos 51, .neg 28, .neg 85, .neg 94, .neg 115, .pos 1, .pos 94, .pos 85, .neg 86, .neg 103, .neg 144, .neg 1, .neg 4, .neg 10, .pos 1, .pos 4, .neg 15, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 28, .neg 37, .neg 46, .pos 1, .pos 37, .neg 45, .neg 231, .pos 1, .pos 45, .neg 37, .neg 1, .neg 1, .neg 1, .neg 1]
def cpl3WayH7V : Fin 7 → Word
  | ⟨0, _⟩ => [.neg 1, .pos 9, .neg 4]
  | ⟨1, _⟩ => [.neg 1, .pos 15, .neg 4, .neg 1, .pos 10, .pos 4, .pos 1, .pos 69, .pos 64, .pos 58, .pos 51, .neg 83, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 9, .neg 4]
  | ⟨2, _⟩ => [.neg 1, .pos 15, .neg 4, .neg 1, .pos 10, .pos 4, .pos 1, .pos 69, .pos 64, .pos 58, .pos 51, .neg 83, .neg 1, .pos 90, .pos 83, .neg 51, .neg 58, .neg 64, .neg 69, .neg 1, .neg 4, .neg 10, .pos 1, .pos 4, .neg 15, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 51, .neg 57, .neg 1, .pos 67, .pos 57, .neg 51, .neg 1, .pos 58, .pos 51, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 9, .neg 4]
  | ⟨3, _⟩ => [.neg 1, .pos 15, .neg 4, .neg 1, .pos 10, .pos 4, .pos 1, .pos 137, .pos 102, .pos 46, .pos 37, .neg 28, .neg 1, .pos 85, .pos 28, .neg 51, .neg 58, .neg 64, .neg 69, .neg 73, .pos 1, .pos 69, .pos 64, .pos 58, .pos 51, .neg 76, .neg 93, .neg 1, .pos 112, .pos 93, .pos 76, .neg 51, .neg 58, .neg 64, .neg 69, .neg 1, .pos 73, .pos 69, .pos 64, .pos 58, .pos 51, .neg 28, .neg 85, .neg 1, .pos 94, .pos 85, .neg 86, .neg 103, .pos 1, .pos 86, .pos 28, .neg 51, .neg 58, .neg 64, .neg 69, .neg 73, .neg 1, .pos 15, .neg 4, .neg 1, .pos 10, .pos 4, .pos 1, .pos 69, .pos 64, .pos 58, .pos 51, .neg 105, .neg 126, .pos 1, .pos 105, .neg 51, .neg 58, .neg 64, .neg 69, .neg 1, .neg 4, .neg 10, .pos 1, .pos 4, .neg 15, .pos 1, .pos 73, .pos 69, .pos 64, .pos 58, .pos 51, .neg 28, .neg 86, .pos 1, .pos 28, .neg 37, .neg 46, .neg 117, .neg 196]
  | ⟨4, _⟩ => [.neg 1, .pos 15, .neg 4, .neg 1, .pos 10, .pos 4, .pos 1, .pos 166, .pos 102, .pos 46, .pos 37, .neg 28, .neg 1, .pos 85, .pos 28, .neg 51, .neg 58, .neg 64, .neg 69, .neg 73, .pos 1, .pos 69, .pos 64, .pos 58, .pos 51, .neg 76, .neg 93, .neg 1, .pos 112, .pos 93, .pos 76, .neg 51, .neg 58, .neg 64, .neg 69, .neg 1, .pos 73, .pos 69, .pos 64, .pos 58, .pos 51, .neg 28, .neg 85, .neg 1, .pos 94, .pos 85, .neg 86, .neg 103, .pos 1, .pos 86, .pos 28, .neg 51, .neg 58, .neg 64, .neg 69, .neg 73, .neg 1, .pos 14, .neg 15, .pos 1, .pos 73, .pos 69, .pos 64, .pos 58, .pos 51, .neg 28, .neg 85, .neg 94, .neg 123, .neg 134, .neg 1, .pos 9, .neg 4]
  | ⟨5, _⟩ => [.neg 1, .pos 9, .neg 4]
  | ⟨_, _⟩ => [.neg 1, .pos 15, .neg 4, .neg 1, .pos 10, .pos 4, .pos 1, .pos 196, .pos 117, .pos 46, .pos 37, .neg 28, .neg 1, .pos 86, .pos 28, .neg 51, .neg 58, .neg 64, .neg 69, .neg 73, .neg 1, .pos 15, .neg 4, .neg 1, .pos 10, .pos 4, .pos 1, .pos 69, .pos 64, .pos 58, .pos 51, .neg 105, .neg 1, .pos 126, .pos 105, .neg 51, .neg 58, .neg 64, .neg 69, .neg 1, .neg 4, .neg 10, .pos 1, .pos 4, .neg 15, .pos 1, .pos 73, .pos 69, .pos 64, .pos 58, .pos 51, .neg 28, .neg 86, .neg 1, .pos 103, .pos 86, .neg 85, .neg 94, .pos 1, .pos 85, .pos 28, .neg 51, .neg 58, .neg 64, .neg 69, .neg 73, .pos 1, .pos 69, .pos 64, .pos 58, .pos 51, .neg 76, .neg 93, .neg 112, .pos 1, .pos 93, .pos 76, .neg 51, .neg 58, .neg 64, .neg 69, .neg 1, .pos 73, .pos 69, .pos 64, .pos 58, .pos 51, .neg 28, .neg 85, .pos 1, .pos 28, .neg 37, .neg 46, .neg 102, .neg 137, .neg 1, .neg 4, .neg 10, .pos 1, .pos 4, .neg 15, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 37, .neg 45, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 14, .neg 15, .pos 1, .pos 74, .pos 70, .pos 65, .pos 60, .pos 45, .neg 37, .neg 1, .pos 46, .pos 37, .neg 28, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 9, .neg 4]

-- ============================================================================
-- SECTION 7: COMPACT M_3(Z) WFA3 (max_digits = 5) & 4-STATE NFA4 TABLES
-- ============================================================================

private def cpl3WayT64_0 : T64 (Mat3Op × Nfa4Op) := ⟨
  ⟨(.id, .id), ((.mat 1 1 1 0 0 (-1) 0 1 0), .id), ((.mat 1 0 (-1) 0 1 (-1) 0 0 1), .id), ((.mat 1 0 0 0 1 0 (-1) 1 1), (.mat m4_5 m4_3 m4_4 m4_0)), ((.mat 1 0 0 0 1 0 1 0 1), (.mat m4_4 m4_3 m4_1 m4_11)), (.id, .id), (.id, .id), ((.mat 1 0 0 (-1) 1 0 0 0 1), (.mat m4_8 m4_4 m4_2 m4_9))⟩,
  ⟨((.mat 1 0 0 0 1 0 (-1) 0 1), (.mat m4_9 m4_4 m4_2 m4_1)), ((.mat 1 0 0 0 1 0 1 0 1), .id), ((.mat 1 0 0 1 1 0 0 0 1), .id), ((.mat 1 0 1 0 1 1 (-1) 0 0), .id), (.id, (.mat m4_0 m4_0 m4_4 m4_0)), (.id, .id), ((.mat 1 0 0 0 1 0 (-1) 0 1), .id), (.id, .id)⟩,
  ⟨(.id, .id), ((.mat 1 0 1 0 1 1 1 0 2), .id), ((.mat 0 (-1) 0 0 (-1) 1 1 0 0), (.mat m4_0 m4_0 m4_2 m4_8)), ((.mat 1 0 1 1 1 2 2 0 3), .id), ((.mat 1 (-1) 0 0 1 0 0 0 1), .id), (.id, .full), (.zero, .zero), (.id, .id)⟩,
  ⟨(.id, .id), ((.mat 1 0 1 0 1 1 0 0 1), .id), ((.mat 1 1 (-1) 0 0 1 0 (-1) 0), .id), ((.mat 0 (-1) 0 1 4 (-1) 0 1 1), .id), ((.mat 1 0 0 0 1 0 1 0 1), .id), ((.mat 1 0 1 0 1 1 (-1) 0 0), .id), ((.mat 3 1 0 1 0 1 1 0 0), .id), ((.mat 1 0 1 1 1 1 0 0 1), .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), ((.mat 1 0 0 1 1 0 0 1 1), .id), ((.mat 1 0 (-4) (-1) 1 1 0 0 (-1)), (.mat m4_0 m4_4 m4_7 m4_1)), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), ((.mat 1 0 (-1) 0 1 0 0 0 1), .full)⟩,
  ⟨(.zero, .zero), ((.mat 1 1 1 0 1 0 0 1 1), .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), ((.mat 1 0 1 0 1 0 0 0 1), .id)⟩,
  ⟨((.mat 1 0 0 (-1) 1 0 0 0 1), (.mat m4_2 m4_1 m4_0 m4_8)), ((.mat 1 0 1 0 1 0 0 0 1), .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩
⟩
private def cpl3WayT64_1 : T64 (Mat3Op × Nfa4Op) := ⟨
  ⟨(.zero, .zero), ((.mat 0 0 1 0 1 0 (-1) 0 1), .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), ((.mat 1 1 0 0 1 0 0 0 1), .id), ((.mat 1 0 0 (-1) 1 (-1) 0 0 1), .id), ((.mat 2 0 (-1) 0 1 0 (-1) 0 1), .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), ((.mat 1 0 (-2) 0 1 0 0 0 1), .full), (.zero, .zero), (.id, .full), (.zero, .zero), ((.mat 0 0 (-1) 0 1 0 1 0 1), .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), ((.mat 1 1 0 0 1 0 (-1) (-1) 1), .id), ((.mat 1 0 3 (-1) 1 1 0 0 1), (.mat m4_1 m4_10 m4_6 m4_0)), ((.mat 1 1 0 0 1 0 0 (-1) 1), .id), ((.mat 1 0 0 0 1 0 1 0 1), .id), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), ((.mat 1 0 1 0 1 0 0 1 1), .full), (.zero, .zero), ((.mat 1 (-1) 0 0 1 0 0 0 1), .id), ((.mat 1 0 (-1) 0 1 0 0 0 1), (.mat m4_6 m4_8 m4_12 m4_1)), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .id), ((.mat 1 (-1) (-1) (-1) 1 0 0 (-1) 0), (.mat m4_2 m4_1 m4_2 m4_0)), (.id, .id), (.id, .id), (.id, .full), (.zero, .zero), ((.mat 2 3 0 2 1 1 6 0 0), .id)⟩,
  ⟨((.mat 0 (-3) 5 1 (-2) 0 0 (-1) 1), (.mat m4_0 m4_4 m4_0 m4_0)), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .id), ((.mat 1 0 0 0 1 1 0 0 1), .id), (.id, .id)⟩
⟩
private def cpl3WayT64_2 : T64 (Mat3Op × Nfa4Op) := ⟨
  ⟨(.id, .id), ((.mat 1 0 0 (-1) 1 0 0 0 1), .id), ((.mat 1 0 1 0 1 0 0 (-1) 1), .id), (.id, .full), (.zero, .zero), ((.mat (-1) (-1) 0 0 (-1) 0 (-1) 0 (-1)), (.mat m4_4 m4_5 m4_0 m4_8)), ((.mat 1 0 0 0 1 0 (-1) 1 1), .id), (.id, .id)⟩,
  ⟨(.id, .id), (.id, .id), (.id, .id), ((.mat 0 (-1) (-2) (-1) 0 0 0 (-8) (-8)), .id), ((.mat 1 0 (-1) (-1) (-1) 1 0 (-1) (-1)), (.mat m4_0 m4_2 m4_5 m4_8)), ((.mat 1 1 0 0 1 0 0 (-1) 1), .id), ((.mat 1 1 0 0 1 0 0 0 1), .id), ((.mat 1 0 0 0 1 0 (-1) 0 1), .full)⟩,
  ⟨(.zero, .zero), (.id, .id), (.id, .id), ((.mat (-1) (-3) 1 3 3 0 3 0 3), .id), (.id, (.mat m4_0 m4_10 m4_4 m4_0)), (.id, .full), (.zero, .zero), (.id, .id)⟩,
  ⟨(.id, .id), ((.mat 1 1 0 0 1 0 (-1) (-1) 1), .full), (.zero, .zero), (.id, .full), (.zero, .zero), ((.mat 1 0 0 1 1 0 0 0 1), .id), ((.mat 0 1 1 2 0 0 (-1) 1 0), (.mat m4_0 m4_0 m4_0 m4_2)), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .id), (.id, .id), (.id, .full), (.zero, .zero), ((.mat 1 0 0 1 1 1 1 0 1), .id), ((.mat 3 (-6) 4 0 (-1) 0 1 (-3) 1), (.mat m4_0 m4_8 m4_2 m4_0)), ((.mat 1 0 1 0 1 0 0 0 1), .full)⟩,
  ⟨(.zero, .zero), (.id, .id), (.id, .id), (.id, .id), (.id, .id), ((.mat (-1) 1 (-1) 0 1 0 1 1 0), (.mat m4_0 m4_8 m4_10 m4_0)), ((.mat 4 5 0 1 1 0 1 1 1), (.mat m4_0 m4_14 m4_0 m4_0)), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), ((.mat (-1) 0 0 (-1) 0 1 0 (-4) 0), (.mat m4_0 m4_4 m4_0 m4_4)), ((.mat 4 113 (-113) 6 (-113) 0 1 0 0), (.mat m4_0 m4_2 m4_4 m4_4)), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), ((.mat 1 0 0 0 1 0 (-1) 0 1), .id), ((.mat 1 0 0 0 1 0 (-1) 0 1), .id), (.id, .id), (.id, .id), ((.mat 1 1 1 1 0 0 0 1 0), (.mat m4_11 m4_11 m4_4 m4_0)), (.id, (.mat m4_0 m4_2 m4_0 m4_0)), (.id, .full)⟩
⟩
private def cpl3WayT64_3 : T64 (Mat3Op × Nfa4Op) := ⟨
  ⟨(.zero, .zero), ((.mat 1 (-1) 0 0 1 0 0 0 1), .id), ((.mat 0 0 (-1) 2 (-1) (-1) (-1) 0 1), (.mat m4_0 m4_0 m4_0 m4_8)), (.id, .full), (.zero, .zero), ((.mat 1 0 0 0 1 (-1) 0 0 1), .id), ((.mat 1 0 0 (-1) 1 (-1) 0 0 1), .id), ((.mat 1 1 0 0 1 1 0 0 1), .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), ((.mat 1 0 (-1) 0 1 1 0 0 1), .id), ((.mat 1 0 0 0 1 0 0 1 1), .id), (.id, .id), (.id, .id), ((.mat 2 0 1 0 1 0 1 0 1), .full)⟩,
  ⟨(.zero, .zero), ((.mat 1 0 0 0 1 0 0 (-1) 1), .id), ((.mat 1 0 0 0 1 0 0 (-1) 1), .id), ((.mat 1 0 0 (-1) 1 0 0 0 1), .full), (.zero, .zero), ((.mat 2 1 1 0 0 (-1) (-1) (-1) 1), (.mat m4_2 m4_10 m4_6 m4_0)), ((.mat 0 (-1) (-1) 0 (-4) 1 (-1) 22 0), (.mat m4_0 m4_8 m4_0 m4_0)), (.id, .full)⟩,
  ⟨(.zero, .zero), ((.mat 33 0 111 123 (-481) 0 (-124) 481 0), (.mat m4_12 m4_5 m4_12 m4_11)), ((.mat 1 0 28 (-1) 0 28 (-3) (-7) 0), (.mat m4_0 m4_2 m4_0 m4_0)), (.id, .full), (.zero, .zero), (.id, .id), ((.mat (-2) (-2) 3 0 1 3 1 2 3), (.mat m4_8 m4_0 m4_10 m4_1)), ((.mat 1 0 0 0 1 1 0 0 1), .id)⟩,
  ⟨(.id, .id), (.id, .full), (.zero, .zero), ((.mat 1 0 0 0 1 (-1) 0 1 0), .id), ((.mat 1 0 0 0 1 0 1 (-1) 1), .id), ((.mat 1 1 1 0 1 0 0 1 1), .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), ((.mat 2 (-1) (-3) (-4) 0 0 0 0 (-1)), (.mat m4_0 m4_2 m4_0 m4_5)), ((.mat (-5) (-1) 3 1 0 0 1 (-1) (-1)), .id), ((.mat (-1) 1 1 (-1) 0 1 0 1 (-1)), (.mat m4_12 m4_2 m4_10 m4_10)), (.id, (.mat m4_0 m4_6 m4_8 m4_0)), ((.mat (-56) 36 53 239 0 239 (-239) 0 239), (.mat m4_8 m4_6 m4_0 m4_12)), (.id, (.mat m4_0 m4_7 m4_4 m4_0)), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), ((.mat 1 0 0 (-1) 0 1 0 (-1) 1), .id), ((.mat 3 2 10 (-1) (-1) 0 1 1 (-1)), (.mat m4_0 m4_0 m4_9 m4_3)), ((.mat 1 0 0 (-1) 1 0 0 0 1), .id), ((.mat 1 1 0 0 1 0 0 0 1), .id), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .id), ((.mat 1 0 0 (-1) 1 0 0 0 1), .id), (.id, .full), (.zero, .zero), (.id, .full)⟩
⟩
private def cpl3WayT64_4 : T64 (Mat3Op × Nfa4Op) := ⟨
  ⟨(.zero, .zero), ((.mat 1 0 0 0 1 0 (-1) 0 1), .full), (.zero, .zero), ((.mat 1 0 0 0 1 1 0 0 1), .id), ((.mat 1 0 (-1) 0 1 0 0 0 1), .id), ((.mat 1 0 0 1 1 1 0 0 1), .full), (.zero, .zero), ((.mat (-16) (-9) (-71) 24 (-9) 1 (-22) 9 1), (.mat m4_15 m4_6 m4_0 m4_7))⟩,
  ⟨((.mat 1 (-1) (-1) 0 0 1 1 0 (-1)), (.mat m4_0 m4_2 m4_8 m4_0)), ((.mat (-1) 0 0 0 1 1 (-1) 0 (-1)), (.mat m4_0 m4_1 m4_1 m4_3)), (.id, .id), ((.mat 1 0 0 0 1 1 0 0 1), .id), (.id, .id), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), ((.mat 1 (-1) 0 0 1 0 0 0 1), .id), ((.mat 1 1 1 0 1 0 0 1 1), .id), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .id), ((.mat 1 0 0 0 1 0 (-1) 0 1), .id), ((.mat 1 0 1 0 1 0 0 0 1), .full), (.zero, .zero), ((.mat 1 0 0 0 1 (-1) 0 0 1), .id), ((.mat 1 0 0 0 1 0 0 1 1), .id), ((.mat 1 (-1) (-1) 0 1 0 0 1 1), .full)⟩,
  ⟨(.zero, .zero), ((.mat (-2) 0 3 0 (-3) (-3) 1 0 (-1)), (.mat m4_8 m4_8 m4_0 m4_0)), ((.mat 0 (-1) (-1) 0 0 1 1 (-1) 0), (.mat m4_0 m4_0 m4_0 m4_8)), ((.mat 1 0 0 0 1 1 0 0 1), .id), (.id, .id), ((.mat 1 0 (-1) 0 1 0 1 0 0), (.mat m4_0 m4_1 m4_1 m4_1)), (.id, .id), ((.mat 1 (-1) 1 (-1) 0 0 0 0 (-1)), (.mat m4_5 m4_4 m4_8 m4_4))⟩,
  ⟨((.mat 1 0 (-40) 0 0 1 0 1 0), (.mat m4_0 m4_0 m4_1 m4_2)), (.id, .full), (.zero, .zero), ((.mat (-2) 1 (-3) 0 (-1) 6 (-1) 0 1), (.mat m4_0 m4_4 m4_0 m4_0)), ((.mat (-4) 43 (-43) 0 (-1) 0 0 0 (-1)), (.mat m4_0 m4_8 m4_0 m4_0)), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), ((.mat (-2) 0 (-1) 1 (-3) 3 (-2) 0 0), (.mat m4_0 m4_0 m4_8 m4_8)), (.id, .id), (.id, .full), (.zero, .zero), ((.mat 0 0 0 20 (-2) 5 19 (-2) 8), .id), ((.mat 0 0 0 1 1 1 0 1 0), .id), ((.mat (-4294) (-4339) 17311 (-4293) (-4340) 0 8587 8678 (-17311)), .id)⟩,
  ⟨((.mat (-23) (-153) 202 (-7) (-275) 275 (-5) 0 0), (.mat m4_0 m4_8 m4_0 m4_4)), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .id), ((.mat 1 1 (-1) (-1) 0 1 0 (-1) 1), (.mat m4_0 m4_0 m4_0 m4_10)), ((.mat 1 (-1) 0 1 1 1 1 0 0), (.mat m4_1 m4_0 m4_0 m4_8))⟩
⟩
private def cpl3WayT64_5 : T64 (Mat3Op × Nfa4Op) := ⟨
  ⟨(.id, (.mat m4_0 m4_10 m4_14 m4_0)), (.id, .id), ((.mat 0 (-1) (-2) 0 (-1) (-1) (-1) 0 (-1)), (.mat m4_6 m4_2 m4_5 m4_4)), ((.mat (-1) 0 1 0 3 (-3) 0 0 3), (.mat m4_8 m4_4 m4_9 m4_4)), ((.mat (-13) (-7) 0 1 0 (-1) (-1) (-1) (-1)), (.mat m4_0 m4_0 m4_1 m4_1)), ((.mat 1 0 0 0 1 1 0 0 1), .id), ((.mat 1 0 (-1) 0 1 0 0 0 1), .id), ((.mat 1 1 0 0 0 (-1) 0 1 0), (.mat m4_1 m4_1 m4_5 m4_4))⟩,
  ⟨(.id, (.mat m4_0 m4_11 m4_4 m4_0)), ((.mat 1 (-1) 0 0 1 0 0 0 1), (.mat m4_5 m4_11 m4_8 m4_5)), (.id, .id), ((.mat (-1) 0 1 1 (-1) 0 1 (-1) (-1)), (.mat m4_5 m4_4 m4_4 m4_2)), ((.mat 0 0 1 (-1) (-1) (-1) 0 1 0), (.mat m4_2 m4_8 m4_0 m4_8)), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), ((.mat 1 (-1) 0 1 0 1 0 (-1) 0), (.mat m4_7 m4_8 m4_5 m4_8)), (.id, (.mat m4_0 m4_6 m4_14 m4_8)), ((.mat 1 0 0 0 1 (-1) 0 0 1), .id)⟩,
  ⟨((.mat 1 (-1) 0 0 1 0 0 0 1), .id), ((.mat (-1) 0 (-1) 0 (-1) (-3) 0 1 2), (.mat m4_0 m4_4 m4_0 m4_0)), ((.mat (-49) 101 0 0 (-1) (-1) (-1) 1 (-1)), (.mat m4_0 m4_8 m4_1 m4_0)), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .id), ((.mat 1 0 (-1) 0 1 0 0 0 1), .id), (.id, .id), (.id, .id), ((.mat 0 2 (-1) 1 (-3) (-3) 0 (-3) 0), (.mat m4_1 m4_9 m4_0 m4_1)), ((.mat 1 1 0 0 1 0 1 1 1), .id), (.id, .full)⟩,
  ⟨(.zero, .zero), ((.mat 2 0 0 137 (-1) 0 (-137) (-1) 137), (.mat m4_2 m4_2 m4_0 m4_2)), ((.mat 0 (-17) (-17) 4 0 (-17) (-5) 0 17), (.mat m4_5 m4_12 m4_8 m4_4)), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), ((.mat 1 (-1) 0 (-1) 0 0 1 (-1) 1), (.mat m4_1 m4_5 m4_4 m4_9)), (.id, (.mat m4_0 m4_11 m4_4 m4_0)), ((.mat 1 0 (-1) 0 1 0 0 0 1), .id), ((.mat (-14) 0 48 5 0 0 1 (-1) 1), (.mat m4_0 m4_0 m4_7 m4_4)), ((.mat (-2) (-1) 1 (-1) 0 1 0 0 1), (.mat m4_1 m4_4 m4_8 m4_8))⟩,
  ⟨((.mat (-3) 7 7 0 (-1) (-1) 1 0 1), (.mat m4_0 m4_1 m4_2 m4_0)), ((.mat 6 (-25) (-18) (-13) 13 0 13 0 13), (.mat m4_0 m4_5 m4_5 m4_1)), ((.mat 0 (-2) (-1) (-1) 0 (-1) 1 (-1) 0), (.mat m4_0 m4_0 m4_0 m4_6)), ((.mat 1 0 (-1) 0 1 0 0 0 1), (.mat m4_0 m4_1 m4_8 m4_0)), (.id, .id), (.id, .full), (.zero, .zero), (.id, .full)⟩
⟩
private def cpl3WayT64_6 : T64 (Mat3Op × Nfa4Op) := ⟨
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), ((.mat (-2) (-4) 3 (-10) 5 (-5) (-15) 0 (-15)), (.mat m4_2 m4_0 m4_1 m4_0)), ((.mat (-39) 351 (-351) 0 (-1) (-1) 0 (-1) 0), (.mat m4_0 m4_4 m4_0 m4_6)), ((.mat 0 (-1) (-1) 0 0 1 (-1) (-1) 0), (.mat m4_9 m4_8 m4_8 m4_8)), (.id, (.mat m4_0 m4_4 m4_4 m4_0)), ((.mat (-2) (-1) (-3) 0 1 6 1 0 (-1)), (.mat m4_6 m4_4 m4_4 m4_4))⟩,
  ⟨((.mat (-1) (-2) 5 10 0 (-19) 0 0 (-19)), (.mat m4_0 m4_8 m4_1 m4_0)), ((.mat 1 0 0 0 1 0 (-1) 0 1), .full), (.zero, .zero), ((.mat 1 0 0 0 1 0 0 1 1), .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), ((.mat (-1) (-4) (-2) 0 5 3 0 0 2), (.mat m4_0 m4_10 m4_6 m4_8)), ((.mat (-1) 23 0 1 0 (-1) (-1) (-1) 1), (.mat m4_0 m4_1 m4_3 m4_2)), ((.mat 7 0 0 0 (-117) 0 9 0 (-6)), (.mat m4_0 m4_1 m4_0 m4_2)), ((.mat 5 (-6) 15 0 (-1) 1 4 (-7) 15), (.mat m4_0 m4_1 m4_13 m4_8)), (.id, .id), ((.mat 1 0 0 0 1 1 0 0 1), .id), ((.mat 1 0 0 0 1 (-2) 0 0 1), .id)⟩,
  ⟨(.id, .id), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), ((.mat (-1) 5 (-3) 0 5 0 5 (-5) 0), (.mat m4_1 m4_1 m4_0 m4_0)), ((.mat 12 (-132) (-66) 0 0 1 0 1 (-1)), (.mat m4_0 m4_8 m4_1 m4_9)), ((.mat 1 0 2 0 1 0 0 0 1), .full)⟩,
  ⟨(.zero, .zero), ((.mat (-2) 1 1 (-2) 1 1 (-2) 0 1), .id), ((.mat 1 0 0 1 1 0 0 0 1), .id), ((.mat 18 (-25) (-6) 0 13 13 (-13) 0 (-13)), (.mat m4_8 m4_8 m4_8 m4_8)), ((.mat (-2) 0 (-3) 0 1 0 (-1) 1 (-1)), (.mat m4_0 m4_0 m4_8 m4_8)), ((.mat (-4457) (-479) (-5134) 1 0 1 4461 475 5134), (.mat m4_5 m4_9 m4_1 m4_1)), ((.mat 0 (-1) (-1) (-1) 1 1 (-1) 0 1), (.mat m4_0 m4_0 m4_2 m4_0)), ((.mat (-2) (-1) (-1) (-1) 1 0 1 1 1), (.mat m4_0 m4_1 m4_0 m4_2))⟩,
  ⟨((.mat 1 0 0 0 1 0 0 1 1), .id), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), ((.mat 1 0 0 0 1 (-1) 0 (-1) 2), .full), (.zero, .zero), ((.mat 104 46 (-93) 0 (-157) (-157) (-157) 0 (-157)), (.mat m4_1 m4_0 m4_0 m4_0))⟩,
  ⟨((.mat (-55) 443 (-443) 0 (-1) 0 0 (-1) 1), (.mat m4_0 m4_0 m4_0 m4_1)), ((.mat (-7) (-2) (-7) 5 0 (-10) 15 0 (-15)), (.mat m4_0 m4_0 m4_1 m4_0)), ((.mat (-65) 433 (-433) (-1) 0 (-1) 1 1 0), (.mat m4_0 m4_4 m4_10 m4_0)), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩
⟩
private def cpl3WayT64_7 : T64 (Mat3Op × Nfa4Op) := ⟨
  ⟨(.zero, .zero), ((.mat 0 1 (-2) (-2) 2 1 5 (-5) 0), (.mat m4_12 m4_0 m4_13 m4_8)), (.id, (.mat m4_0 m4_0 m4_12 m4_0)), ((.mat 0 1 1 (-1) 0 0 0 2 0), (.mat m4_8 m4_8 m4_2 m4_0)), ((.mat (-4) 3 0 1 0 (-1) 0 (-1) 1), (.mat m4_0 m4_4 m4_4 m4_0)), ((.mat 1 (-2) 0 0 1 0 0 0 1), .id), ((.mat 49 25 (-200) 68 (-25) (-200) 0 (-1) 1), (.mat m4_0 m4_0 m4_1 m4_0)), ((.mat 1 1 0 0 1 0 0 0 1), .id)⟩,
  ⟨((.mat 1 0 0 (-1) 1 0 0 0 1), .id), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), ((.mat (-105) (-497) 497 (-2) 0 0 108 71 284), (.mat m4_2 m4_0 m4_0 m4_0)), ((.mat (-1) (-8) 0 (-2) 8 (-4) 0 0 (-9)), (.mat m4_0 m4_3 m4_0 m4_0)), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), ((.mat 1 0 0 0 1 1 0 (-1) 0), .full), (.zero, .zero), ((.mat 1 1 (-6) 3 0 0 3 0 2), (.mat m4_0 m4_1 m4_0 m4_0)), ((.mat 109 140 (-154) (-2) 0 (-1) 1 (-1) 2), (.mat m4_0 m4_0 m4_0 m4_1)), ((.mat 1 0 0 0 1 (-1) 0 0 1), .full), (.zero, .zero), ((.mat (-36) (-1) (-38) 18 0 21 0 (-1) 0), (.mat m4_6 m4_8 m4_8 m4_0))⟩,
  ⟨((.mat 9 4 (-1) 7 4 0 3 3 0), (.mat m4_0 m4_8 m4_8 m4_0)), ((.mat 1 2 0 0 1 0 0 0 1), .id), (.id, .full), ((.mat 4457 479 5134 0 (-1) (-1) (-4461) (-475) (-5134)), (.mat m4_4 m4_4 m4_1 m4_1)), ((.mat 0 0 1 0 1 1 (-1) 0 1), (.mat m4_5 m4_6 m4_15 m4_5)), ((.mat 1 0 (-1) 0 1 (-1) 0 (-1) 0), (.mat m4_4 m4_8 m4_0 m4_4)), ((.mat 0 1 (-2) (-1) 1 1 0 0 1), (.mat m4_0 m4_0 m4_1 m4_1)), (.id, .id)⟩,
  ⟨((.mat 1 0 0 0 1 0 0 (-1) 1), .id), ((.mat 2 2 (-2) 1 1 0 1 (-1) 1), (.mat m4_1 m4_4 m4_0 m4_2)), ((.mat (-32) 31 (-31) 1 1 1 (-1) 0 (-1)), (.mat m4_0 m4_9 m4_0 m4_9)), ((.mat (-1) 0 (-2) 1 (-1) 0 0 0 (-1)), (.mat m4_1 m4_0 m4_2 m4_1)), (.id, .id), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), ((.mat 1 1 (-1) 0 1 (-1) 0 0 1), .full), (.zero, .zero), ((.mat (-18) (-2) (-22) (-2) 0 0 9 0 15), (.mat m4_2 m4_0 m4_1 m4_0)), ((.mat 1123 (-3035) 2021 (-208) (-443) (-443) 506 (-1772) 886), (.mat m4_0 m4_9 m4_0 m4_8)), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), ((.mat 2 (-5) (-4) 2 4 3 6 0 0), (.mat m4_0 m4_0 m4_8 m4_8))⟩
⟩
private def cpl3WayT64_8 : T64 (Mat3Op × Nfa4Op) := ⟨
  ⟨((.mat 40 41 0 (-1) 0 (-1) 0 (-1) 1), (.mat m4_0 m4_8 m4_14 m4_0)), ((.mat 1 1 0 0 1 0 0 0 1), .id), ((.mat 1 0 (-1) 0 1 0 0 0 1), .id), ((.mat 0 (-1) 0 1 1 0 0 0 1), .id), (.id, .id), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), ((.mat (-27) 37 16 34 0 (-238) 51 0 0), (.mat m4_1 m4_2 m4_4 m4_9)), (.id, .full), ((.mat 15 (-2) 23 15 0 (-23) (-4) 0 0), (.mat m4_5 m4_3 m4_0 m4_8)), ((.mat (-67) (-97) 97 (-1) 0 1 (-1) 1 1), (.mat m4_0 m4_0 m4_4 m4_0)), ((.mat 1 0 0 0 1 0 (-1) 0 1), .full), (.zero, .zero), (.id, .id)⟩,
  ⟨((.mat 1 0 (-1) 0 1 0 0 0 1), .id), ((.mat (-1) (-1) 6 (-3) 0 0 (-3) 0 (-2)), (.mat m4_1 m4_1 m4_1 m4_0)), ((.mat 554 1059 (-1059) 1 1 1 (-1) (-1) 0), (.mat m4_0 m4_0 m4_0 m4_10)), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), ((.mat 1 0 0 0 1 (-1) 0 0 1), .full)⟩,
  ⟨(.zero, .zero), ((.mat 1 0 0 (-1) 1 0 (-1) 1 1), .full), (.zero, .zero), ((.mat (-107) (-28) 63 181 77 0 428 0 0), (.mat m4_6 m4_2 m4_0 m4_1)), ((.mat 225 0 121 87 0 0 (-232) 242 (-242)), (.mat m4_8 m4_14 m4_0 m4_0)), ((.mat 1 1 0 (-2) (-1) 0 2 0 (-1)), (.mat m4_5 m4_8 m4_2 m4_7)), ((.mat 33 0 (-17) 1 (-1) 0 (-1) (-1) 1), (.mat m4_0 m4_0 m4_8 m4_8)), ((.mat 1 2 0 (-1) (-1) 2 0 0 (-1)), (.mat m4_5 m4_4 m4_0 m4_2))⟩,
  ⟨((.mat (-2) 0 0 4 0 17 8 17 0), (.mat m4_0 m4_0 m4_8 m4_8)), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩
⟩
private def cpl3WayT64_9 : T64 (Mat3Op × Nfa4Op) := ⟨
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), ((.mat 0 1 0 3 3 3 0 (-1) (-1)), (.mat m4_1 m4_2 m4_0 m4_8)), (.id, .full), (.id, .full), (.zero, .zero), ((.mat 0 1 (-1) 5 0 (-2) 0 0 2), (.mat m4_8 m4_4 m4_0 m4_1)), ((.mat 1 (-28) 0 (-1) (-1) (-1) (-1) 0 (-1)), (.mat m4_0 m4_4 m4_5 m4_0)), ((.mat 1 0 1 0 1 0 0 0 1), .id)⟩,
  ⟨(.id, .full), (.id, .id), (.id, .id), ((.mat 4 (-2) 4 7 0 (-7) 7 0 0), (.mat m4_0 m4_8 m4_0 m4_8)), ((.mat 22 (-651) 0 1 1 (-1) 0 (-1) 0), (.mat m4_0 m4_2 m4_8 m4_0)), ((.mat 1 0 0 0 1 0 0 (-1) 1), .id), (.id, .full), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), ((.mat 31 40 (-37) 59 0 (-59) (-30) 0 29), (.mat m4_0 m4_8 m4_0 m4_0)), ((.mat (-28) 29 29 1 0 (-1) (-1) (-1) 1), (.mat m4_8 m4_2 m4_0 m4_0)), ((.mat 1 0 0 0 1 0 1 0 1), .full)⟩,
  ⟨(.zero, .zero), ((.mat (-7) (-7) 7 (-3) (-7) 0 (-2) 0 0), (.mat m4_2 m4_2 m4_4 m4_0)), ((.mat (-17) 70 (-49) 0 2 (-1) 2 1 1), (.mat m4_0 m4_5 m4_0 m4_2)), ((.mat (-1) 1 (-2) (-3) 4 2 3 (-4) (-3)), (.mat m4_11 m4_0 m4_0 m4_0)), ((.mat 68 0 (-61) (-1) (-1) (-1) 1 0 (-1)), (.mat m4_0 m4_0 m4_6 m4_0)), ((.mat 1 0 0 1 1 0 (-1) (-1) 1), .full), (.zero, .zero), (.id, .full)⟩,
  ⟨((.mat 1629 (-2119) (-2119) 2 (-1) (-2) (-2) (-2) 1), (.mat m4_8 m4_0 m4_4 m4_8)), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), ((.mat 1 0 0 (-1) 1 0 0 0 1), .full)⟩
⟩
private def cpl3WayT64_10 : T64 (Mat3Op × Nfa4Op) := ⟨
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), ((.mat (-2) 1 0 0 0 1 1 (-1) 2), (.mat m4_0 m4_4 m4_4 m4_4)), ((.mat 113 0 2721 233 907 (-2721) 111 0 2721), (.mat m4_0 m4_0 m4_0 m4_2)), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), ((.mat 30 31 (-30) 0 0 285 31 33 (-31)), (.mat m4_9 m4_0 m4_8 m4_8))⟩,
  ⟨(.id, .full), (.id, .full), (.zero, .zero), (.id, .full), (.id, .id), ((.mat (-2) (-1) (-1) 5 0 (-1) 0 0 1), (.mat m4_0 m4_0 m4_0 m4_1)), ((.mat (-21) 611 0 0 0 1 0 (-1) 0), (.mat m4_0 m4_0 m4_5 m4_0)), (.id, .full)⟩,
  ⟨(.zero, .zero), ((.mat 4 4 (-3) (-38) 38 (-38) (-2) 1 (-1)), (.mat m4_3 m4_2 m4_1 m4_8)), (.id, .full), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩
⟩
private def cpl3WayT64_11 : T64 (Mat3Op × Nfa4Op) := ⟨
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), ((.mat 997 1011 (-997) (-8591) 8591 (-8591) (-2) 1 (-1)), (.mat m4_0 m4_8 m4_8 m4_1)), (.id, .full), ((.mat (-67) (-65) 64 (-565) 0 0 2 (-1) 1), (.mat m4_3 m4_2 m4_8 m4_8))⟩,
  ⟨(.id, .full), (.id, .full), (.zero, .zero), (.id, .id), (.id, .id), (.id, .full), (.zero, .zero), (.id, .full)⟩
⟩
private def cpl3WayT64_12 : T64 (Mat3Op × Nfa4Op) := ⟨
  ⟨(.zero, .zero), (.id, .id), (.id, .id), ((.mat 1037 1045 (-1032) (-9017) 9017 (-9017) (-4) 2 (-2)), (.mat m4_1 m4_1 m4_1 m4_1)), (.id, .full), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .id)⟩,
  ⟨(.id, .id), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .id)⟩,
  ⟨(.id, .id), (.id, .full), (.zero, .zero), (.id, .id), (.id, .id), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .id), (.id, .id), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .id), (.id, .id), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .id), (.id, .id), (.id, .id)⟩
⟩
private def cpl3WayT64_13 : T64 (Mat3Op × Nfa4Op) := ⟨
  ⟨(.id, .id), (.id, .full), (.zero, .zero), (.id, .id), (.id, .id), (.id, .full), (.zero, .zero), (.id, .id)⟩,
  ⟨(.id, .id), (.id, .id), (.id, .id), (.id, .full), (.zero, .zero), (.id, .id), (.id, .id), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .id), (.id, .id), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .id)⟩,
  ⟨(.id, .id), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .id), (.id, .id), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full)⟩,
  ⟨(.zero, .zero), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .full), (.zero, .zero), (.id, .id)⟩,
  ⟨(.id, .id), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .id)⟩
⟩
private def cpl3WayT64_14 : T64 (Mat3Op × Nfa4Op) := ⟨
  ⟨(.id, .id), (.id, .full), (.zero, .zero), (.id, .full), (.zero, .zero), (.id, .id), (.id, .id), (.id, .id)⟩,
  ⟨(.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id)⟩,
  ⟨(.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id)⟩,
  ⟨(.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id)⟩,
  ⟨(.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id)⟩,
  ⟨(.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id)⟩,
  ⟨(.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id)⟩,
  ⟨(.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id)⟩
⟩
private def cpl3WayT64_15 : T64 (Mat3Op × Nfa4Op) := ⟨
  ⟨(.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id)⟩,
  ⟨(.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id)⟩,
  ⟨(.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id)⟩,
  ⟨(.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id)⟩,
  ⟨(.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id)⟩,
  ⟨(.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id)⟩,
  ⟨(.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id)⟩,
  ⟨(.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id), (.id, .id)⟩
⟩
private def cpl3WayT512_lo : T512 (Mat3Op × Nfa4Op) := ⟨cpl3WayT64_0, cpl3WayT64_1, cpl3WayT64_2, cpl3WayT64_3, cpl3WayT64_4, cpl3WayT64_5, cpl3WayT64_6, cpl3WayT64_7⟩
private def cpl3WayT512_hi : T512 (Mat3Op × Nfa4Op) := ⟨cpl3WayT64_8, cpl3WayT64_9, cpl3WayT64_10, cpl3WayT64_11, cpl3WayT64_12, cpl3WayT64_13, cpl3WayT64_14, cpl3WayT64_15⟩
private def cpl3WayPairTable : T1024 (Mat3Op × Nfa4Op) := ⟨cpl3WayT512_lo, cpl3WayT512_hi⟩
def cpl3WayPairOpNat (k : Nat) : Mat3Op × Nfa4Op := getT1024 cpl3WayPairTable (.id, .id) k

def cpl3WayMatOp (a : SignedLetter) : Mat3Op := (cpl3WayPairOpNat (encLetter a)).1
def cpl3WayRep3 (K : Type) [OrderedFieldK K] : LinearRep K 3 := intMat3Rep K cpl3WayMatOp
def cpl3WayNFA4Op (a : SignedLetter) : Nfa4Op := (cpl3WayPairOpNat (encLetter a)).2
def cpl3WayNFA4 : PromiseSafeNFA 4 := nfa4OfOp m4_15 cpl3WayNFA4Op

private def mulMat3Int (a b : Mat3Op) : Mat3Op :=
  match a, b with
  | .mat a0 a1 a2 a3 a4 a5 a6 a7 a8, .mat b0 b1 b2 b3 b4 b5 b6 b7 b8 =>
    .mat (a0*b0 + a1*b3 + a2*b6) (a0*b1 + a1*b4 + a2*b7) (a0*b2 + a1*b5 + a2*b8)
         (a3*b0 + a4*b3 + a5*b6) (a3*b1 + a4*b4 + a5*b7) (a3*b2 + a4*b5 + a5*b8)
         (a6*b0 + a7*b3 + a8*b6) (a6*b1 + a7*b4 + a8*b7) (a6*b2 + a7*b5 + a8*b8)
  | _, _ => .zero

/-- Exact order-4 `SL_3(Z)` relation `M[-1]^4 = I_3` (the algebraic mechanism resolving
    the `a = -166` / `W215` suffix bottleneck of `Cpl_3way_L5R3_B3_N5(2772)`). -/
theorem theorem_Cpl3Way_Mneg1_order4 :
    let m := cpl3WayMatOp (.neg 1)
    let m2 := mulMat3Int m m
    mulMat3Int m2 m2 = .mat 1 0 0 0 1 0 0 0 1 := rfl

-- ============================================================================
-- SECTION 8: FULL UNFILTERED 1,816-WORD TRACE & PURE-KERNEL CERTIFICATION
-- ============================================================================

def cpl3WayChunk_0 : List Nat := [
  2102786,
  5796734749804915206,
  83491506344082184982846984,
  8361016156102411664668244008925452665092199537763277608346211948094793722370960722587571312159,
  244918563441527200090890183706430435696453459438629446029181906983583007156285512672644184513993070748936270375530312349971048198765011827837996919986064947,
  89117650031502737271466839522515425103278385184856141369216637039919870984088364958260079284866594103497454400516110887289577372160719409058887665934233788474938891120733978645458881124263296183919583125953587037057838550764620648287822,
  339666514048764830114669126970221836361739756832695308088680048986469302124318497539013128124852481497214743701696623081134702711772353138222,
  3107503806346342241942721642865698802047958610706309352726685692256402003367061412646579568234805901610332670049239891714388389234833373318086368561733363543140182978972444299852006635416703981326333559331232952852225678882396690954701518108841497154780826242218937819432406173374165227941129203277565161701662819714802587217228853303961996290602548525795973227541628538,
  1338412576391268923521422728313701920812841764858884633251360982772484726780595010540550774344470859668070707088267858296397519143916274085892697077983784602692957974011250391577607813962063595454958798312936549376421096855583535633448111070654131863642102041251304965451239440035102245614471777,
  312309123933635150500896941374303387375757834082481236299735100717657788554546267516437622866038924418775384943210248222538700820272698645865316028775591163192383931668522293968111320251679704596965441717570894565469978241316692840937401259445687509970371393189634974278137525912537322138320584053685702019246824067050731975221613194126075062937757310295426164669979206825716852420473472,
  18287638647357472281605442085005974714352982536837997577286449599362055441180028596593142235583299622974026831535551069223418959909131668153623498363402936786952609249539427734753039369054694976,
  205472265307483105529118746186133417622455851058958336820901023450736325472893367179976117587527936122487547307350014675184704429107563399726184321314940539549565390830420267278647077172683151605524158175411085579285985961386574889396669418320651249132973396354977752611647499068071793555827974576502134778007948677978773305568670296443943284219654238666883695888215816281618885257814296132313002550224487126004406868454180797671207880948652794764039843201885093433510627343244252436187016465872498342,
  51922515409470090317089245512115412853115998109936604279012744081902997026465882500949566429035235723520084744956658631625098940420515643483242483509450544909526730487825591901174423798275107231372281951465568341809575058876696463901949957938513771514965005567350892739391863334000894028044871551294556368792584561130973695596,
  43980082616446062466379289961568017834303808672522458444878234332929591681656847013016939474654647547615148177297100680306042738480516313878767694625661145929721823556706364068969273392217072855255276693204548735953597516283689007001006694155490308596301494310690725261325306454322472835909849599129178725,
  91739143947132659219067055780242664179963325008750708273251581278266297639304709027633448199829174589707244620908442557362382429406902402870750894068501874577753909028336300491298851989048562943184304625875520426281743647132267948589321122841022780885049168107657132417585055098834294852225897589449302835846486410757334881279320499934655105501484585049198884515735328600094141382322016616074721924,
  16632510457709461008305485250092672713094235783494707199311174047685016581857925253264030119020001012461521516923664236122591392593391544753816329256574298705355303882672951119580732,
  24891844627176311550960050026359295087921329029761812937269746030518829524164005428098174314338027734971425385206934925245789660730998901812727628027760177754285927034155963874281128908619989167719994737374738973843472124618709071437,
  273119487404052269342960793616237563561989275453008825537418397322685798299786904851323433019129320945831427115294468008164434821840438336652463699611117096929227151319252860528871814167667655933367226735652240320538502156887541046211584258377037905957115676530323875011751769399554640627741959052081358562410425939460826686378706141753398089518410480605424616111397250575378734518567911864678805618829026268887617480483065261646802571317277293434031213398875041829504232690165397801448515611869798830387691088689229695508336102124567218,
  1268216995652796667909957161252247721378411193235393698245814923166745115985901740692315402907725821130052806819378971084781766879022708925313461235292482675038098371104936968063550898360913888345936049740974949410416936076152890542651520712556176113305093380321879,
  915779046840872587056834754424244291211257294880261216579296377055292716423583023125996655486690484221850072033445780173893542339845866206929045427010560428554889057724027171824991692712171491673139703793211596771764669668819926980905599207738961,
  5825889215403722654862259140185664068476641215571519445935468493705143751762700544172480993972693443527386249785870172530690345818108278516534209282316473066353638947394119205349739746420213524405107199576528408736535300804543817611494427000115224283143170659790587578706979329909364996199776642356358414584037066137584952066132772141164179924205011990586469646970698561065641046914035679673176158204548175354447249110447714286028453124836271319696646806,
  18403838658317622792120840921225837484027323162285696218608488727733306692555846017909834521166952192883510084415086941714168448285124132474751634284904984024367319257287219816848138641310707157053525944686368486079231186606951028355956584814628781355969530609675159974709004408579725587759032879557371827166675819725037527529796703451954153620137909887914154827952720324488313245419734513887865284201389850456477805518561753546369628672824557951243038565683997862467341720014426077304275905126781890137351940501928455486406526686973086605780037045573945530038414318224198180230701976063628396229,
  400614959179043878150251708468272891315197193724444112213460329440867888512414576697267737799628001560733267764307382035216011701007916,
  55458049767312399059245095942354105354961926043497783190374790857159162536279469083570249208612864986392194028156469390095277409797517173263762019151146379803273327046078500410,
  3800039412521196910516784395064031250910348852860975005650251246078943534216199071996142933122811112077618908311767945317553952278872577401379156263525420971591244808026452116978566117189955889553244428939872098933112504633172734681212910666338555905809256596444078137505724458521848555430370762147461292495640798149555029991369134246346444117860458606735899346852312459406680877719104895943602739039797469344195172479425056397,
  30751385441081356509390592455805987507701982822506011407185577740816025992214398574348044677630773896346029872601726424863337956352153211721732456604314007494009597113857420950416772275358300124808218595137353010193736013232239427148189008972376753100463182653871587678850436098708689061457477583272742317829038788496615925689808432780839375258340108267980806747595713408288241819641546964243346851970053300191215773554525605438954134032067093936133795870025376213027149377668034791497001638551477271385732516920858786410196758357320999766240743600880655537502628049419962091829097153,
  75884841285279574170561515645033761372613921772924381167686572384992333319807474017066608746422388666832648979432437420644453677125405010419293509518978148476551363538308171907140962506728302157551129489572375548051501793395845438591403306008576741278659205620761988545397339718479908998407362730681762529898623065601715835101386874634325522228723052388692681626141735259772,
  213690574102945267727692708837652570356273477994006032003308818967238031260976704791435028489283145247807126404040264862238387807599022829894573247658486615449027584515072578736564862299450501870951374447909347302707004580121293734190662445938738750759458299909530893804888568602928060682697535675395616779289654448502340714099338304818800,
  205472265307483105529509866508909892710219710545375558182772982829682719552491080706140557962099540432273260909020578565221978599749238334742421523384393360277265964574044997096661493055336295374092889363610008989186223996903983154117786972628780233340296406130967526383089259927953873087394756002215836364782274047381201823205620217110669071431658440690453795289382807980634531983958605715012243155235480095668959459324636676417802696889318148319421581500440352087299453941115183110997355810437135014,
]
def cpl3WayChunk_1 : List Nat := [
  4203010,
  6202412238057389119981499913,
  8561680543848869544585905990191183156557518252675026306579225945344881163595766136981440309497376,
  10853219480372373013858407496602905171842556598696341186493007199159441228727324898860097004135575744498470215150696756223687210,
  256815727579262825362505265270154000540844382684320309999495447297217535311909237736230548420946465048849161136645068897832053701898649234998937584376732401536565,
  8561680543848869544585905990191183156557516736642660641691477871648961205529453407641841477253664,
  6410513699636520205359791045799457375335197823650662333678088717482207880742728622450110287181343476220133985498780796615613723256536977081033699889,
  160762920116469484946342150480402267374719299553129294736754013256556733646035476565042892010232418784033095640038193448348406824818653064664273446509499797904933346915006444410672903795011766682588945063389524587028042801147754484806567167435721187539855805816824538944140347489655030310284500744026724,
  960263929820214813845707559455156381901135329236364785435852277867130615416574992057365069023611961183410661132542442391620595052546219003796830737673025411932371348592029515723562489177357672126452302702503793061171569231974928417516055839965172469331,
  79571023335553314765958344547986595934750365840455256321909218969009985345545233867498465839587499187066719506739500872405999814127128321122990370075773474371847477457362973823527316279501191432321730245462405922356581422331558272611179940608159990299572147725569756069807496966335940018651210255425985840923005671795077844996589575934324555192974334786077495836100516884479228542,
  32311460665811292607400904156861616476662441272629384597007940370266084028571870000656949688316609012178141321420087853202359786205158358297711294133247606098571445926613370305092268469141051361704570219733909520646898998830860235816827809854066633419743815961415256,
  178218781145512901395152037552555641040670969166124003532599223722933796790108891143436960607427897695151119855613912951765034352589310239547946710386156250736240088942191034276873399303781852909984246170827045319636694157427688116835885713748194614037047253377447206536895979803299373925770265432350247108538107312882995123707726878039302751204441311532996497425050696575801698077614001899790777922196369449482384051028791664951696205747439640959394406809738679245801317918715165344,
  19175978982291508855318853940258244258168499389343955620693026334611345156049379826241621691604765555213950232929020407397693603297134303496053422696820396070412274177887889063683077418804957393456706,
  110905819787031797080535768545291067934010103199342930309810744538646715805348539915547337322557917531017183508250098546438731045451612128007446503446963344251320904088952088512366324108871441726214859329621379408681991256561956853362122298275915355844264195606976570359025133542942787884639303663903436667521558382735373894372111314404570277360177899216220930057402357779070514856313624142867366015696629113495789559895692,
  96195464603508575273292457081823731835169223483177110721253116304910067050136125758341263617291779793090706284746339810681350992831256220781103884285633451876728507827737728845838236434476165873194622293217254190721855947007497712481893196646775605676627069827827458172585851014906076770561782936835412060218548005086628149729292619112077691637478339286943865280167442210973900945976370979013397003123334,
  9413667311265379497105121303142816881909909075674335307389765524643833336351164608147831200261494059752764964,
  191360965057042450624203222141081776767363000650690776289536268961688120685386277991819170566217958898186758890747915701666787560927858911428828221417208630494183983252159397337898956636895159147087777602552108184360440335623877178612581802594807801226236308963058065253243022912872062264938526225871670237251337231557858465615779484575045338979729796036345236565746052758770342856189770108654600673023340461214274553630063103278391350342586350242583376691881997292937169287838105468320673443,
  343387513225567704524131937758479959951590185113613075568898639627675220879733588762103483554206456177063958195430101342168537630054301308327684598859714296058339313354803703101423663966296785999592302852905231544360367978569418683060087908492400369550955280057200471219814881685683290870656946399794994799479365611481242881648207621410199474216655188813767545763909459537017306342910086378555444868,
  132979970737754683939301756204127143730308096595366522650083535287833272791547080158610035424946767164003291019067570633533335417082174083284116404966486718209718212952733129256289563027344497428496242710083109047335522146736596611827044232698043946453860963934485501367500487260,
  33086935721790763629978525856628857985908270081301882599535970283376994987451959321045060473161680351739073078384125696719875525088915991950691045340656735495857902480604607889327274462982339668969428822452238341161385071649759752442759359987815232262070410854441555545,
  2601139811021031540483522664482260144559324543108634883407248697013538532072410300623941722440220463225142784769463658988028139680494900242982450146764134421144837685745225362968305659507409909867916904524040948423970530262994520860771103811753604246556774080707598900508298060244432796200822532200679392192946334714353686820910576303590662856961429108,
  8822867587298898573301474206768143261944255556012467723543456630743491184220935374546323419667528619703589169306122257381964518692504113956280694448494879411161671964698867051173719272379710068760323507188541052345245785681833773410473579334615711784681079681316048673565900766171637223077815075633120113570586396136038762219812900317396505682537194741424719622172917882793062099551604137317639513250494432203619863607361986760384710596889499699724363849881603569593297894136577437602823839988717719206,
  35358164395046465923827390645885740208756860291314909361319424765611736022314494471975604103958449793639787622089702673821619471958873215966690055676668753506937390258516424242791615255421787351160607149142488636819143522483671709742906301656067798505244726334033780766965005720465130990538884957072417638341594158304221659171994673807941886518257959151404506418809,
  910666742906272030363309441670640415671811522513559010666891304659912729318289289520412484385359430442148099262624700598408521216105702383907817311188319936449403514957367941223102433500452152160894035732291193967338349920998151194800284503686702357071904014932051080524290642524906436713700815157887240862295223033622876549462174418322169037587952524765302767145318119075118737014716350265558169942981776792034769826758044199963471271610337182408073517483433838495796858015772052744719741339733072871888787246558901445443762261680,
  2726394569287543433993513336526322274600096714254054217862505652757738981064042708166693355727737576030869736435459462492703482650051811599909750505256947480687751545009789446542222317994387658397450445776180896068763519809394584068320244388466347396430352064577442163862626659076312377543185107448244653119533623978624168043763760209712120964692024838725026196794097188029715655316095,
  205472271662749024978661906288442332319349171988785900993102625549077588823858792275506973281937983968896080783999883729705936315891190359972244460647189459895367131568759083236336370026996713879364314611070647696920507479415954059715447374067356861418088411041021515602928185337741041214996664397639283190472763585452045310404128346949389047158793370223213304603815662610002299935510573446607469112643709181397216414051529777749240308302671692586974317361220461766081418468520068382259013945121574566,
  42949298101699487874631897271393315150520379785622208050573858106848179440963885614805652198293657046234277870349971950510120226611028498081191996027369175365485780129357518492632557442757350445527229920881064407974450074141971597314460855199727321011738120457522045362383023899240551809423021798592100,
  69016861093841338670055456718986074327279038184710299975223312590515984958314542365973694890920956606744446272554292451060140696508303405241043744293814860823813402839941904024566200179846553996776575205686381997433842891143366116457360491774920182730154982544473306782835349297037176851831045871211145569900360020262667633876457062526202831222838292868759566968,
  60797771938535795942321508681786011119877794987011593328852419367088343707906476357458961720812701602229578323698899742273189925690815570619461783352917532353661619024828813018683,
]
def cpl3WayChunk_2 : List Nat := [
  6202394508405689592094658057,
  6214512136584134518520155657,
  90453114374176793877332717065,
  9639595326735748605047866541009420490697718085734227943189195996573418437882563213445849651726483160006671325733,
  175720451499649203043245086077625464214760132442994700122195843346452593869727278470242051524471982763471300202021,
  17440451285703155786267045763028253671428967682724907579244014485971319724056598259697096299021382526007151624187716501080436623412612577830028659978420453365479555202611841174243594210878,
  47960985406853977703101397870646606435946424147755166635859267600027766042438762644261351072173844990079104781968152396075517838688411038052809442865,
  142786156335423339799410547428595090635212105525945686978376526049811386839070583012516816987720263995272325665587048469572201647553780170220492925734045817436287026427349684008547917630781901972082566011037063257862949329133565687760813716021354113951829672594606303221223295709356952159,
  34694166711412471764068362728640461391431750208771202848691029575867397563220309288406132750150171389184312149338014868987488201323485087374884797777393430947548173179711007960621374123108311411452784083292706374209253234981039177709236352528632722104781920493151924265817691,
  79571023335553314764663365519575345830678822681799034864355888300885882891918314738609198551029847044323323035457894705101056661443464958605951227126340467850663329189761393059766604093575495879237548480706524940227587930491532170437566983864474927414864506840988885064737940471874470835196055732844169160605913128410844835160103269777486984639477504682245067148088176950846885502,
  51497715951592772147377608139011055667153525484674048762250850641590024366113047099972458324010648663423457137057788676837894292652667413170651215776745262644,
  360067905068012881339096170767035882486198629945691944327733459946229172409187527569811422371335588992321017028731313944965716513971819048681010205933923777703669203840326647783278419867123618676308498556287956071859217213496406765008414738735327209902262483741259041309788609378447042407989978228111436466858875275424555735867150954827821323876203431265585118066937125443487459015822999660403753710795398,
  13758090188702750660741721145138087887690099071128616938793149862554843929268777809103200366891898227770784942862230246895056872614588608498359028100181801524,
  57089409436090902169645802669052697818758936758443097825920082029486953484681422996566774793189421780972094325715089275972425358367034894228642485397641254008840610937987669864169818108848253989665693113738808939970261765373321010530847635524779651060446169950980049952999302855611498762037258875490185909828070156311277749418931242678896,
  169962674279702092544795622904244444162935897485680509346007366022858184739245863581014102483946150934135715427528298972916172935376232200660018366430207456888804742906462199175121874904813882163113531819341514715381744937404298766359197524636896232929748555261505114694395959345844817879879340356445934964991628815856026735637606370467440073954421362879353432222132220153797178759285542784061789021214582514706007736440222408222814911866286426145549890209296725290965447741086,
  33881022179113741957384497485604405706275172783752910584410424660928828918897310369167910940376055157783296366049948453412457948441418382036650231240420981223806988849572364674522253718856989653967079841219955831265516779203188220960424443564510121244161052415237581453914,
  41942676267888079974493955540924030130492073873102170506942330913833519740507246293705339725410084660684076398325996216162796894630241716346428567440568329122578644761085428494424504130297512228168686073943419256403387034294012517974337016662664396003835384563499871155705472360830402090870340645475,
  330181200162671278770223850923040198525317691829476112251287136332952582938539018310055478745374154437888783579318965519252930559843243358348253390704010547476861911859976177369369682658143855895579396823595034126983322974622029713098929548477273740491564082212923524607671427823081208052859974994332277821969108301205027448324501238869021929482936439515564885682945203944291238459131770920752149067613908410567466723506444990789031857098027448462062685794243220982517855287178275885154784143310774511036044985164873750681553869591631809263595730586774635810490,
  132979970737754683647101685973835221347520431991115468676980111718616858121569883706738767658552048160117076788638267376521891654972351976534419700098064148781367223969762918223470926996818189908624077950753653326187819104754978707339581609674348744671651303786179884256826767964,
  205472265307483105529118746186135155207043168723702388534752276877014678485407017172562719202117647834878021055607828433681129087056920756336231631750604844470021915050302533133058111557379017073409895032934270577738286211684061669687153674896518221459708605346478415105519161779835107298511922199703268393911055799716197633217727575011868171514007544140425639155509416343656251586597278281604969685803729173152298384022065609263373410936045004514991816312049811576082739246385487852013672869375152806,
  75884841285279574169791570205283494787862699435434482080751036895512220841332627863416430849268235190385078901432972058067617856793531483310642985496328631724236843696684647767883343102554549631752302491559674397942210229841708592016128062770406904876014358774115614920022840106613383065474234041837994314181434823653691190276971686911719717066537613910242765695216606942844,
  6330097050123853049094906093324544997785711896637771511939109467638532371137734054295648482447555258657236886328004040975440651277814457534037383299276056244751076542894849605472501475909786257922510077063288184384839446068604524277723444215414790106256521597011523725718907493840772298923366608992149286244221319756248041413178486100721844354857469867781625977203183471012803680005571704724242876356636143077880274405026923409178466005838217551965300150094488,
  24193037826231951806507012476060904957714942124403360392940501840642113493809509654354888614456112858337582374989586209040071343831721341815093016758636967775667166502097894508345611028710389445008728781780822014841994183682246060218669350860362668303169580650100666092505854501924384672376262484438562761150467792489,
  32912854288327083037253048298736832150730163409663818499931539758433352491510863262757659688078963651961173540,
  1471600190503834041975202758015601402517385501924308878041996689535549775406630640049264859555066414259038490204084694187773342550695504527636845802284829820639899655137469022180612968161565523750712903624069748043473357956910008458677831874927370670493276087262514622447483719069726012654160974254105966181,
  45035605719323659619671013299486674757745517418047469098483263058231190318512257320620411195301483451557341279693905723759739818581811546070704825889342849308709913609215912211424940895161184442536149164719405865167296473980803553328597413462087661265016516816953795478492181899499622095704533312067909717606,
  23182336108079664975770095921110635511006777215087256123444773075988253253097503748126889172258277197344344121921766120474890513772765131358404240701114967778709230675026585736476631910412341722547663667776511300496162568778,
  352664066570099182986729113729611130515350733147918494532695468983809213654613469791839849394305441338795598141768974829077816586031769175347880124592691312677703502333266334848263384079600570006858236730771651244060315485320066014794889034456585283315979411247713875678303876283101540272789483378111395200087901100419217651396713440590705612324947649965972563154966550628584332887266070225766008510949121603208,
  7379835165414838380284619617701936269853475158612052507081398134991187082845625144200532502036248967252688852336913898349492303178398334810750538473205632775685887676627996459424660985293484341278163385472647146827337089511291606858785320733062618294087470659948733702746213218491291578078658114653457948366097476474233960420187567154831175379350932648813432021209700332876742181618941070854541778396788938678313884662208158580488757853316975855612437706480035911971676147783301772885962695302086420340681231135002759244203071017697561692422604902286859890052482911978323662704107413372644938396221247574501369627942056590618348042954084535328067814974611142928133225346542479167837764928855590145855169093475760482152318701550458007306698926698507445272210448903068468542066272870548761333414173283944789738675959926536300512038724137728959782355940149597323947878206498238433779176756016435099774124407630929942186458381966211630107951032289442132531005,
]
def cpl3WayChunk_3 : List Nat := [
  6209648063323377367142895113,
  6532887563545016353564855688509963,
  8561680543848869544605807853984888024643921639574087639439190091633327885036864111807034575305248,
  99454251022959830176070926309884863450637,
  99454251022959830176070926309884869752333,
  9870945614577406571569015337993646582474463319791849413825736700489734679261769518711637720446205717070299534462502,
  39999650886002451064653598956198725058250482925793349787007744992246955884089288046474006301484473225119108588561245701753234662989342794539386616868862464831514543515722553684571900254315170987568955123661308162784090468495394998032331147882605015785909357769640596587012240145638727192949345,
  51922515409470090316836733196656892498537064667257169031015836929283662318252760616574263862983696182113337523071120835311336982511674960617892479721483155668874725890398222168960384495428917591789451095173927014459497522943623018607937569553031319051995053488580009732285251531985567328753107720065153591056276542446031801964,
  657039243263467251850560516798252819766849969441337801191991760356688351719320154744273567394916936572690111530266467152725244591272068303733640307557848309768351222132601128594952417722872108053219511875,
  83436265365101152582671653163054237829749877171350422589956027500613921924398184436171401979775111804995673431226774737582762467256772650589809767221017963469474198357909684398673240444374227625830361364921929408960457899656377612737611850520475942334420864550105902971459978977105210826872635580762046822766830055386501202002272248688450265077414681880374824486380921810463403230826112,
  16632510457709461008203508831691025228946925670314372891856907509151687462568706752645014824256839570159666510853861542561128210055442822366363479226743532003668174059854753588853308,
  319804542908042394112918467967286668672776022100460785970928743134881575479855377936832125814823858604825994181847294179879629639959243413366083613466205351109001146028566829023345991937720017507292612318792596035041257719108293469119898889672384010209660306626186213660812826534438217869640278070974158867708747844659949542626931910785100864448263485742516392622058707789534056878564959873,
  12219638801893806832713914496524843300742179393772894381336468916425669499109554480312312178550991450772387152723146505635171685901408807952943,
  168572139724047106929709773112738261244961753496602564373297155074762451818794583133841927564747825730389124204426986250829221605451895333253721119538034987438725020767813801471856419509593736056175296380960839403652091325185117810695292537205047598159381105295259281832656657099099584236749185436603303877222,
  178218781145512901392251615082441022282594671639724178084471529572012530931713975500485399612401715637965105204333063215752638344888150983911787420744610642202939250174449613188124090326967902980269214996044826297423384059298944925060805171478164317427333010324264015543150614778914999981383073975524628504905961896613973126362045558625978402893269187293947925534807597109454496212017241606688063198556349760158778987255053334950538620195526797141752683187268179750230978695294619296,
  30092392736870136677915341648063579166350199031179455908012010088840097060811471835577811387075590905644958509101936930651939715312276019819970535032301645038727667768771891476229155521033389012656904385440942056875638836291376262153484727303718423425237589,
  2657064476840503081968364115021031603044973143757535342880628692164521512293060457678744993140819155908851864012526163362259814895196876104381467627815669443719113088719430559510564506308869685985567377537494668913076314329030336594255446175796221738689572029853646845627358016733804784884198028854601512549,
  205472265307483105529118746186151069845241886922358487221237017979300310651217195986019738678091601722193020675206633100868056444838405059312340520605032814717381929355014215841634855544271012673689503440133957012645862001472952962944404560301970520514102335457221541312603824222586013781276102106162820689269920919703316002728646864677788452964357244279227350850566736972850403840117627746602490242669183707079287809628801075935628379071197086925924361476031322678930646105141079932938022733538671270,
  118109940261627851440719259889031908048480474341271201301300052682756154817384949235349338588598343022899219069044700504386728261405494301547509383796764969060226512427081251942225505577271418208184241960937346972382594771704392673096945296217751270858943350261335,
  3277484887476455482995262517077733268715593393823847430136643467118378770188983923617508255241883519574674365731250949977719499909939049423416697101247545489356289546611381403170188873747920172596655041445244220056462767413611458132213317028078737786692814786284477432520032910341351483936208100197364203865466320516685080530677141678212670163099584065886421217349349295380470173310,
  1779772081385701359303744674862739927258838561463591543534722201956729672816284992160181315079167430360645055401506098015715187445185862841014838186504665012002082638097344049339016267647559987512120338595044193956086283057904503810092769394437243731058548518251935470965538691056034231757377550528024164,
  3416736568435982637662031094102929427195484174475569697489931129526365965079145126640798733268554699858988173706712075410401153127866317417098229318668122493405637385764481011979772451606973166568856919274219817947601718172490654143759881656070655674229938882096361576017852876091019680078729047395245665284503940990520616753711506608153170251522882061451959649480412534721739765374,
  118518869241029499335488389333179468056471794051614621025463134826053224791991296426498979984493928338171030741342542187474164217244908947753515432298612294240732633827927251013030535476100186966832348340103626157627935048433059209945891563942907543218992635440043313462864120727935481714930662305790741782437079517506395269258703096064218633625574794660805975958425667918908401993189095612303883324117176671433954451540348702364897666130433648533764082447422036702101052390254616709472642311173234937356925985483666092,
  313228613331250456563318630402657956312784624458087928776099406359379310780144918765054483228052036299680878504238030003395983755779888284506951361492205143620755731371136173165526431493826497585508907412636103940722919762587179490956617983505403298066314411990311035254159932354372729057478932529604665093491100340256483104960186958702128166400017186812525545441311814706572660848548058989732483,
  41942673927440906127144651948956818868074398157203885594694834585021032641457016090927667004653410084354359514832165861049759910838828394877678849578028548784762753497221503369563363723619985751943145283734555995179925443327005146212572396663501325366606068214658192298197339396549107516173275764323,
  47223254743150166601651819885437177791546939305343349012901658323463896930529063405828213263547599838856758102964258424333481994137930628161930128320533577172576921182132152948814728110031735061404894096327333999282395471874109812567153532678915221990757491112651043080476038241298434236286354006983633287381939816,
  20590050649431348418057026990899980765987089284052352521076987802207239444649559121926509039697952016951227102767211114975234765876135451064502959806925524136564247856841257210615331905512041397219448118489669,
  2002391746055113048632108889157957995178683342411381839455746670969532268094743103795638042075652430203230880639317596706419652896369517166708412471518686062220150610492667948537570735632774990110840227804479751266275207144322325440317107660638619417771410428372876183957767542847455027198207240967676456051814111446262469198606670977921221270705594069533715961679252804550102230553589990402952920313330683208403601580519401269453257835175079822071470551535305852769601865620178670596641901891590460042029333187864040796884446612600361706645027366613957998939512814385842542094635578140182278874736067000852113100753467005933383518256264566284696490731684766312491662764025948606069901610534347620374545029539410896158975016947810623748486450413900549354288427232390619093770296941712772870,
  418554396570287401838677907053487715316077555480755196704189416485952159168533400704520818067045218570789820543345501577367905874063415844031484160877697858579406019500484601464848702879239746475331862458442114467141164127349357282676807110811913621686222904902307366647152308502679684745583614113929018589173049751419106949683390595138721087044261519943398623035076465428116947936662180371583457849842103623798540297836621026274485917384431826321279131532381298406027741082221242889046203368679364445744686140036802406366763492316114810094953499187639295323320419550760535333063009570405060,
]
def cpl3WayChunk_4 : List Nat := [
  3001195040901870189937421239837160391510378996043281,
  5802369752268075526,
  7604299895412997707038911569186090866029489667331808923690763616705836978081987099,
  17440451285703155786138002476697750152770323862513748852229053403381611502048912572445790251264229869043533818713919162182422989184916883688839780010284980590261158417248201535520399953470,
  15861998306477570059496520470771276119948339987402538096996901076042256980818684921250804582812262855202504370700512648385386219102722326122879745802366993690430691406094809658,
  262922655557066397318758614598172868687047299948417393102447013668810431407697267270424307083262496,
  36188065993312813106196017182562081842695012957501939407791549824357117221549894487621632573240861349299414678928710700584,
  11933241217290928041923253761995534798816431638735427774263863993903342513672918014606840423496496491505051486450884706428368466211426548270,
  1608947964372272223130731094326747469634232869199455496946288529282379533747221676944945403457505082569122449669821950508288242410643706262434401295586182129407596285384461060269673173972930833612323600987397656759277046502459614310981963956757935115493788597460148393399001519587857644141152,
  59862584588858453833653569030755645697489718918213696991262460601121272451233015746249605004424000434438901360977015497555922853967460859508896201576669003756548550213739542191381017167897959189866276471513001900903059434005890704100311616353404119800576718868608496621383978993362978852544104206389749126715396279664840889431339965428560575090,
  35236167128516888290176178560364331945649021721868790280977779415238513224143850583362073508753264399472397860,
  116293180889006653655937648579788129524889617690664429150751984656088385407858486003136596255377257305696601613086826892916692889485025655120460673525240766626036879631869035508748838078410714532333381213982132113414796144290917732714317804034944311668108449632664052642953381579579657889714366589696333022882312443611118213853229753698524824320221087538478100014992644987939686530316519238181813253077655339180296654115637553806,
  24308441266865742781592009288843343977669845403008022453885964940966266433667980654063924436685223295500982925838983165946896928099712119415542601564352442398645823227942611830247151876680479431842974807735293425935047948285781580,
  47223252667636270704542953762212334365461781828094749686717435253304869956408148728291024459940415915081770908364625259593966876869095560125635531850209296765836784813957604061708347359830729448787003412538078108663546430917079406928724247328454712373486935521629403269720314564478155186983093614186106929776954984,
  83436265365101152582971391696750744077557004417676813455612117902375314595182555752482085471545640359584690304789932224906650810042749082488762698029911974967540109234669685160518467335056022464048846951712981863340828250266059067459528013671274854736132618039457430226574735344278812056495347122627102580955148717895823163681282871591904324348675458482127365576309841672611733011697280,
  19175978982291508855274278845466754971991708968936288788514220322970192289667908890995594319434485162625542160631092398281118126600881507889502606928920215314169940845946757089360621615058938361810498,
  23182336825110308407768653730265139684007809525133867689659582479408783394996081877591250757070284089978249171010157955108014550740829577495090317006930874431772089595120366545655884694885452434159810691981895475442956111434,
  215453286067059404863301218400889544214044356818814253883030067073769468065227553176924578833318652760493236498002280392529370183982669029627554914601460988188709835884536445383001522081507628397890741633627710182272254075825531580542822214566858466330123177320837085076754891263806567822611447888666482496661496193990213762383408085235404176541700829382015233897133089255763325087565639593224104922490404085034396016295134219502423836417635427362862261014392556714417450438857125039952139727796722796083880,
  49112049056618473167975831419542124990409138327301290635119890022428432427457292947723623498126488990309309603976547857461341102646592709740729283382834,
  1534412350055954192286234945608851880678398961257415291734970597536448987719747235245652583558564264840242814702817869671142809305804926168856049819551641587646099362740002689618752645466738542187045670497319847831036612036189665137273754078634200206273830983600757974051708967832270430,
  2538333098778816358940610598464190687627256280364652187224154612937136974002029778444655685586154307785349534723342025152906581848452481604023196113727886995334692395473409352683905665670229085931949526504975927087955820998159602783404332054107083681668540608241239687271337514742148981308718567271632219447830618791520546729198432222354477436324523548631034376761246388004674936379946874810616791362440691831643589383694167716353233078718605478218246205870205530913240341288223076324467709916445879921421653344776178893799465121465657090999963647795458104099284431175220978647798503501041533686186662164659243658456566913733458377264997233957810957256921998634977627235599976768663063124324124533981066472184436400959116956668172138333833956778820739146395935217447040798441450406376309488059505488052683061607290375952,
  1030742682949413522834874928504113688750502317629017234902076875465381363651287984209807028497001972115866704514857907444553593891048483556992074090490138634163851826341111211356096361869015696089732053002816536489750791473077821393705062860098160501566419451998535935702748676658306675135634678467573310425808620349997595363209391228008796717335826012110377055874992580986333731099495998370662303681194405762991650779871262660644282498203310403778337511214738968825950729164040651553407199579584345336584119521947096063730191471612557703761487745282425442154350100152037038744670453643438275824164675178703244865173279480956479375651920274384077795077815085984746081186987457691750671226625060084013600490,
  133440383837568248320406680862386067142971295621772645731430882777657638680720809291300345905328642826749117555373495274931607960634910203529024126112562139598267456809486342904736320468990082560280177936047049942303980811756723728433381395076103576875208527570264900778982465549417362736649371301628433138298288326142663543411210387213523512815472023527366387066981048757570785710479536560908074192269323720241148455580068375098858816070989044197281673729546094118794168382422731499363084252271004458435867377909244217760230578076337,
  32912854288327083037253048298736832362746644161355476927283034862121404988655460130439056427402340860193421860,
  43980081256140275583176830562029345301409980121540194768052325829286142973408583712886193837789356003601633358193208963104702289367567984238972515238020377997409863600562670882152211106031686034232051133410764465607305622736743571105744938981512267652641054474694901206043788574173620215842063444003657317,
  248400734427968609570858929289510187384101634088736992438739641411558267621594831772483517669287733090272589558060899125165803386457700814255975140493397307269591631236428120049103615731620738696273591645784845820512020577270443069483066162801792251888325594455718891560221777107484933283495411140628864521074447540011968744794892185291894920827032388310038175085453505202875879003644327252830424562449308108124925232390494201569141459128752854497031702479376788063918158681136189241878231756291227484430107570938491604843182,
  96195466214256378631412697381218589438644081777806899173502140132928406480589243952928737899842370079124543010378967136428052706593554585999564908740065421799217872749472583921038008297694540905625016412174350824069697915965062878288997088063769172564150687570172293683774000451229864147237571055884371469835478459352723304336912031361539048997756938461714286946066120543005364347713053403125188326854278,
  3537919979053940428988192468376759969579891809024818630717307333569716876932255650087006111144252228900371261065840779306826845316787686108908051443769401820998240570469841422333873038486787442654527102243682216891742307259889663176871930571368099272179276465041992264430286911157408951331781103264755432877101913622029939089716280052120137795788991172788599274935239496111286771218561550403457886083908449933202415770244498915854823088072300759979450437180358161188547317681755383008786854384703242967692659218974697019751365941335060267836207520244144063708484160442510617738136669643815522674919793274795385911073752214511737362873036483829882756104405457826188917522239374673474487749668556205004393898815330675365736484546236300963206629906192868358146706952170266831443255633670468766851592012289722058911169139292391015764086293046651761539138811254017822,
  371750982504337381085937425820631321574507626586796501925559802691225427623085942400856412308347759117656945931558622200235136533719973645190290199804737144421734402311305524215655451740083267320475235403202875576714671381627892261680307860071715727988659687588241956965575515161752382149969888048993932185102772926138842768114214894071808259074406706140257681734230446426995928931679973647191646301950121887890201841952216655928330195543580162295142283153009986312678361992408720206034725358427696702663111008068599267032861892371289167598072732790050394523114025303166354111,
]
def cpl3WayChunk_5 : List Nat := [
  5641061068724741,
  5675182475245061,
  96259153116111342356621239804497051672132110,
  21476639514220511315100391791566776855047361733115001362,
  14088284589133310884087287169893510814187766999519036390073357512912949989941577763064732471687057518041634170469678231883202651799822225806906091529639540956725,
  233522228716035582357653956540642131655835900215494221312481760638500133538018000411,
  20481719507427703204250709334913994782824106833424,
  10598847326273855211130173758600689736312389433990180064760856731978704304773335933204628055201098827624629704803002911232553,
  1429032860375898137955213846274513640141486154177612896761829589993179764337602290553648568278704085238504050954075408793187522614193080150388227607637310016570705326963218571263135080660449845890557086558379091165062610093680829868906879870811663760127342290804496010813591131,
  64276960765795166296936065628180349550469814040428306884340301706014288480251542276572432056142615273513118973704187684506625671707369546664945787552940896387621009632598889573473561736910811210935550611106969134154943337831057787250750948174437603085240915138262750482390447834007757492024693797790043249661891210169942238132680417118212689252679644789,
  1543084641357748284398190207188967256246070020065784106101764720726428641296783130020297949372813320398085543904238312292638620438438089355571333223976617714007303420785426717402058423702981730632427533630512560124433119793024869029566566236083842628183157466477378532747492688207257023444849225653369969261427303,
  224070807430569937052833109862150381613899818461042869013901548157390585867509909203383776433178563311364605376242924768186479733740952962879532037736745261281079548460476744321272237050508609449834708413090991757283300034605265698622708064912658924316349746285936266502354835711383582417139043797498242223757225096274516891920606740846834880114,
  250742583806101224249609579656765812575385379742066758253523839634714538009355021077701473822,
  49517169389219370190286832284165560719598453341559256954504490530509963420439691838757131073151831368634489371285462014088415320778271686676720313663546894602840993580294349522696385446876683158189939267513067017111850807805871648213477146217013205953566543066945878537334420363248935709404149965117236616827608633445994,
  100868255492088607825767911477030401432793256766584555962016037434579085838135526273883425840111537599919961779448107753582772780143649610584582707542880420817170381403942013345044625592613421161443901779479414930641815087542454931797986989993409297373320042205896139525165676250024888613816482529450935736071780405183359414289629343588859279844877822199841116989344067498697839648045025431412088733935940406920,
  28025724680042021607901287868678177861822954408060252580802897074110896383236601795608002121630675071519760889096126827087197187647480536084594703309518885834820259147110135177924271724106190322977741868612392699428692310851121253819704753914919506,
  5081126324675489539488094359050,
  153315467945546612688390875320818202376097964814309401261095059639507993360553242268603221903068941864045234336889451454494864296740201058067582556256770894913609835543638653193161872668277517969693131507291340434101145554683451161200110595164986789264541440789055384582653377046256307576832538210,
  121942238443871040864727662058569731422612045820188830035604966372884525293408536476370612814912903438367582300125917078839776831665379797840661190491180069156569788277441893084217509400606794536216184904032087717133916539474686973077175422951386244117397176558413309675755865469913813737678465419259877567066949693210042817345064140841666543297839530093777676317891111853035614256355619189400909032675995688032367379545505260443286160,
  4484846385007172376541431029802659850655893521800029101184395091428551280836126342416937413436835646964553212320061545906399286648510295591053642228471330606254043914615103475546500627288433057669152092981674064807429029501799027681219640519674316585573315793091683837221250964182407210943665108926508445076951988398657943192141626279866683783450723740866284842452352993740658297480870637362946650800857590762903252764222854719292827149280749655780136639222611278814791774680946564544463854446697423976548127967159701242582144349044423014832608834456609861121341124840838059789567096342816238433147133471505569742269812085951353450955647634920415494954518157185025983862810563445387452079528325964568978004002299613745337251816345558630682468885649548930134524198234381733259276160035986491877449697027524368493753867379635409096839044355886086559007424032713216532590249355806402965791265576,
  140589829021834698662141363573702357624426915874473317526286971997698839371278462452692769495545464110718029948799328209892601746455911263542241778223759666563672697932208491023805635555525177583491085676463442567726423644006041702493828039811012269170901186004352707331387764746454034047241648558231892749403312827694478277475244611520338943497413314278372454989186371997610019300842520728830651705311054233720773399808367554982203033334440962728922774,
  894026764901833320380003539421193660632798035993878706659663856572854169747137315110040005700034010138303915872477391785923925635564253204964688811400649176389547214492451721565392440942298007185467869653070813031762613045860893108277409926630951324533495064603578084923113411344620221524453836918722886492312607445052399766325251000523798922443462488771591590548116091236563216138415542238542440433647269730131522909514985062532890848293565863167536845300273172253942918730064601814960158018364091239177514421932280494309793793507839077782229664084853456692234786427824770348374416367158431459387790665934836870522643006594347057254052746446099866328382090724029329066060478576958901988,
  121363322102814207319540110677176987467620434128341590377595714724209427623209930326357012659471950270698578201857794988365283607558840416030783786584435929033377266759531578740949335468931242358194302083617958435119345096388063874140590446655415108123954059898981490974708785290672970513207330121119423746121397229695717684146090659538598451011419246007916719167451148135572555431028505982800991287324141778151805513256482376495187539331080150467961126127334948299181047814833872448370057382286017810968790284309296582317,
  29232486909626838522460666335278063210575755591729564854904164105883350711550381478111277360671,
  236893393273280667334938133408947798156545293542541519079315525330763676281402981837226346257184914844872139076803719598393550124690299939820435565018366286440706222612763705387584594175690760566969225674448469224762323566120078475971238574293236327351140778383606869117963573959644565456514557639506992331784372789987090892343758804227241849703849163045210370893696034549461861564935343735541653906227906883508390130923878835212148981114703069996460286314535221015919580082938081711411193074925047246503789367171650220,
  5081126324675489539488100660746,
  75884841285279574169791570205283494787863562280463251938205612469564326183241190661057661582021558618840991763073824681233889608063026218224767958751475901800213016083721972190775951698364363541558918008514521554729330039735302229724460814427501252313740738426537511137500153006394913598211032698601081457101463995259475855315154054813653580053752643527841921124426315342460,
  286386539624191512378080304284765004124623823973348179548786676649955556651709455432041943689574236216615199020761473787844991536412409828488576204412110946196235442440397870135102028207182942277095084927425058523095400832174396866805267307091407647583292038575742755290325605932479450780800414559036901725316875099264176617853356608354564603262177468896160609194293247861607354807294969837486839893840404271766603756281127879353746827645662036359092418497132254129589372524604220381384445939896772073015110090618443081742392736847529788837556,
  832627308463522531449415844731005742216949933881287927928833852130338393140288052022052764111772228287053480050498989311473758597174346189914945140273937288482568841610075571102930655041887320087031716672338960146281119303050974538850097374247321126577725113086088455160135630815928708896358030561230212089573493952488550271854308907529343156748413090451542180323893265537644613106644855608985113059483926889436598894486922448074347437482588529370195638915070328294471101773173061447738528376201840679575636843361766972223163965988099258810048135049438481518918946976529084124435176729906811761135616411293875192510830304485955295918070166788239884651285305272851626791889671905,
]
def cpl3WayChunk_6 : List Nat := [
  6214483766601835883841719817,
  5858139549870647235052288358152619053893207199248,
  85495302496340157422435401225,
  19075087744209638986970027289273212461581,
  7082056275329945895387260762842263115185640490282709772621372334037547544,
  10853219480372373013778103662368983630175393814658819306618921868297528854823610313436166015797363262202704890899651526635717162,
  9870945614577406571556499675564282354765564818934291819281530774768932184497758780153220248645186566857115780004390,
  9870945779861747483844099341519819325899507883756247244973703054586836074972717789793781383558826770129782684269094,
  146213024087473500191272350515659403176305419701167823186301164739189302036534674648767128940838287375697792119231557809656063444074264542445076462608866037742999377413000452370227552111069515271891012674647716724878230397123164764612889444382957048572048878901257731413521844286686735586912,
  11933241217290928041923253761995534798816431638735427773103622476831263655581972848163569249006275146375245353616735020805924582942542138926,
  1370534478224659377685936873793230766912349967215497864449393646359024360223329290793523992928738160300104404058386286895511059603370264663954121807855395433157588965387520400975470401497153121745877809472447026561455203180117540488650865736349831028369512490241336284622069186595944699509219242594,
  72369424138335775537292070584567541873800944743570787506819760222923489419300678122266117758328460437213662416346436595260031525816838461723308523388300773201582040759128106137808498391925530129809549982079502968717845297212834576438660503182220588861602197086111249780748712700432567589626165466651691814549215966848778697969737571960005177082777672815212945957993082,
  21084211865017700779876470268326067171086821710594570820214397142588306624925936977971621047770692386603452939854050477458082902132350250383626294387737975862802351091384655509643418331547161964704389082365573702,
  13758090419075498910241491376850287052394000019207524894100956327577876416986470813314943242141545058418007178756905500917574327967132423461116965487461273140,
  852610363866647072195551039809189873062299284272134008500880311875269784292114397457788534769349110165157104921470931602691840430199671428078104216344576628574087002523434411994791346920450454609054976963635392125498872980899945082094615135345465418403975244141595461424825556005042176183216614653730143959855125088302919365201505645049737166826920752773107775752957439406286686495548940102716378966596647125379462007583606799180650317420977368587811076417786265182639196657006807858704215235761736774194603902030344358673023483339449083064618455880406543862205477229451319340188424268904607114924281262762769364726945475123526790541994754315660472802126960616979055471688164576994,
  24891843857270520608350217511775584233133921692680214992779228099549456828076012189761458623165668654593006516059118761929622454374105210281515624001896901016213322985413234514173083521720810938207206203120940468157489099044640574029,
  121942238443871040863490407439420833689508541173598197679633656306875180526381017855614778130913296811760629803809597152004545018255581864150350566307348978004359867220356922755978915324082145425429002485942366963674401237603275848617242207065307667484351487970074822745564648981720235411071072777092548048132825106599721198219738459942548237312132991519779029293555629131218098526920778176013135883384187661603918315530179124577439376,
  127865704618520520544475317471209125112018679044194291267652837838560412349569799710993354501103556660789279867116372682714438034730820208913424455930926796123228444559337752379822414390483085927717524073225036914851375445414779978779515187694202039978072049203179393987770007205113712697640565161972508706934891273456234814477991214719609867720719480052222943742414511453995081882246020169321350038327081399383833557811902498873534376316562,
  108306464635773239337559614322410200968438017295082458378279147812936611655317641546121809894487689474800246980491206975152153574684436952182996441332800747009707887504818562515589439066416228151205012245867542934559960822826496039074917574886024457574326952665456244840452506989970705697670952200493024235210048627573480588410838390737526409511061880136553338187869066058719992767894186149214260901519675861976892657291,
  248400726744923549033920420348511073427279621185342717160363824698548158539585442532664667868747820599156900348402330571993329451143325365276235697466719072166457172796106823352604072239028550802481090339854827234787285152302897855719493599641224980807254032118865362747463651966585413022259387082126324001987637910279181408566787596111950174664633288791502169584308472514953732768858567770269566445168350020855848286445985256014012061656200213869694391651005262881427014866077712890649605959234564408375051705854698310029998,
  47223254128253487510268037479158933369469901294181283211567758790539243035837450253845760334413283027853416053921264274383451208238024575325944539299632396036509686638384058787823129412113827211542688782186140564839710176496317935826009697618726303566515646155086682041978311209623184667020294608134633067901881960,
  556354221680087989259950120291534755887219859791201557002615470545995132940317173038991197879254495510922099348700775844712940491814183902867534621290736390288380678878841247893311633619495958321561173297006201502433120271123202527720856032352566137356373321572708691674245364048598972779585879506933276504181694049721277905661881790424064392541623950065266257773129862972310793146700124226415114378632332754494227555255513564549407747033430538400102059318629716326369078112866512847514446510733828130276557978393123298633975731411585670388860336180212070689683563840497327589226011909996077344284516597287511954213388630899408,
  3744752796140008863666973036904429416133242517798357605325553918801967328892948022529686887108629139281335063401953052506893769567699561370252987461089855228241407752946629584164239490258333925788238887446910458795915689902287326009574972235905957132096322479292221492452532932846916578768761095684449307139217366479026786564703892118307633642321115957231543161120745708869860183930803511317141925624811378348604904451439955019963579024,
  40959642507266509890040828885762382811114829006032601276337369376817861062831598094750967503656207972620748723951044754529422417276948896560235327538752031574162606409939757109974103364213118400218845434684255287606337968866115211751209212325508566135170524733900468944603270057167927756607859298,
  460205425885798132787121208497548174772509150806443783183619150424392682150821116613214557305739443404110138010444138286095430117509243477649882123129393579596257142256620031613946450278860813232277594122816005731537868535274661442683132567159974276736553761661445380295031661552679904627960250352491418611807464902101987396715192496848115245468601245081599842784608546964824456393478268058169169520935425705992311172829904249750417561109455728776706137704842610084205915517438494782951037138498624307886332272183774480496587551816187780698316591873050918676577561332577078913546038383233566211610263240,
  248400734427968609570858929289510187384101634088736992438739641411558267621594831772483517669287733090272589558060899125165803386457700814255975140493397307269591631236428120049103615731620738696273588626790936071517046942729091480542234810772320871959765410726674837076044373376915171995150407926668656778718591433088202384366208232398198757423076640125475809711304871149306271311863738384862243334498932138961428490458804129820234540254336622203885994580441540192831511859552654030915432737705629082446519153101983427960494,
  79571023335553314764663365519575345830678822680807516660648372173894807743452248035594369869017707638727645318713682400309416118342533942623740160488203003803826860193962142603045361130575620760388705330903490446623298114710257403077804802427020098677679630106551740958759491686368158136324616949499260851788768206689913830144492675331267040130659485670663911906894739807829369470,
  2538333098778816358914856074096946341781801917420877653482720974634189752109083507341307515789081380348982615657681265883462424086658254379728617896407018883811307335221385555073782825790071530490665518313018391831258845182017674025667137753464801275871765719898798433459652251630985159490681502661036306963218859398573250292172855576376680910444898523269764148054012408872153234816167702069779514024475593019298914181200701347141651529153050187633868770437863018211305671969006389214870053695374376988474196576211157644129734524324193856921786802269237879769478785011032945123575734275350826390941506605485608402265581239599387415830690990470089244646157261199042946743750811986295171950646248920565407209439257439173537678256969547689625043851150935012844208094249324367551766874725122049131562820647589078638496059152,
  116293180889006653656699811991281253264057203121365385089497534153828168195160423733111012282288459242217619228483120993461396056809787557449971380702190465122766292836610692104547032738310617958275017646820152012952724971270262692525077269507776493184468437727368650127178063840783895242384400767574193541590642636499445741028846875039736312196578531354692150419131385663066496139865512074852856667209621131927840967543141437070,
]
def cpl3WayChunk_7 : List Nat := [
  6215692692421450513016425993,
  6215723427050264193523518985,
  20911713254359164296305687195415606408611342,
  7426074116614255573262924964113975524538435680213053909161610252304964665337370,
  6290129550849906343923177554382298306721601912878858380819,
  10853219480372373013778103662368985716100233581172571645507306799500765771527245427354886667205183401089155847878000860599433770,
  8767160876901242413655967733955771552314897138322084497092073340568536274462160289425245672707906081,
  8767161023703227126308323261767280710454304578643778040868375582472214868599207617622132267917449761,
  209084550437380,
  6753975177125879187953243983118308177171364298136434488838431192598,
  43980081256140275583176830562029345301409980122088221541342730869823014323048432104560569357071459214279214766216035137335557237520414484844355279257554611573259238923301732101461542633726793657057744059675707925177597643272781244481355341507215178469705145279785246161144622732196226140239953823558932069,
  153315467945546612688390875320818202376097964814309401261095059639507993360553242268603221903068941864045234336889451454494864296740201058067582556256770894913609835543638653193161872668277517969693131507291340434101145554683451161200110595164986789264541440789055384582653377046256307576826236514,
  18726541974894051616363972695046118107497454117722109519141324389746744771768349282911377649237298813925403475492404294884781014946950828189310462324124607269839471871528374000387112313912007862849,
  14426403419272510345305382061972166596251090964140549623356804382146299341818005619542529925071814418070932857963553938625295230388294276255776065328985616306671158,
  69016861093841338670055456718986074327279038184710299975223312590526093882847478982859995664078642127912235254754142520800480788824296171278072006788211254651439193903628301550996084195167222554949586859614311697219229558179368192332025268462550102110934607699987457894218799337464338759636260171480568207930846451297441128747226625085590516578117438558331473528,
  40959642507266509890092762821867888584806588488349656170566773607238144220976031184185852845434424938338767486915008875498004773729477131335831609588193237289575690788246568762256904026171305009875170126814608309111786390125203405998349881318631234356475406135588395454765730299820350541032066658,
  127865704618520520544475317471201629761790904547346261704523371994343751166549284502444035202884004446014506698730864040326998995381904518056615120159857979185665932570635466323585114913165364727340521029769219808858393336337595704264429169865484288687573513498601274440255293163356084192442321446503058992673223940740050023672243968287793198529592166667431076839455574217034204943694465473802351818035098280972420307980759158317043022838418,
  134076909086069773350443750492690579573460098395774368292053864680072767123976040093316512561238531508103908527825073018573369358846031169680395258353642210102912956876224372570418328256055990685972076850876552651147866191720625815392244163795270658464907913297764375840589345188161800301264984284602151286490138960791702704825053687273388550691914082405659008384677005699583742553352032616441923128246705058209007505556639056787421755140540993172,
  102745655161346559664980145757337268425032531835933189517592286655400877419186397527426809211151340873253826296087010493148734267202401125650875448373853261894340310414265707899151232236804993702284915178945806131110030917904292706063170314807693355602516,
  4436747915731273068216221295189345447624844133324777401003315560558561723867263302054973175725406518067475909888396457075622476292883208437222977702264871206721667838787326085317875452244807254457398418721394415299819434002661328083642524662805323312873263241552775428658503224920355060270646143719479126373314013194279476496464999601850599406295002277360041279720883020055136514935361152,
  314885330355330733080123759196319769406621639089084732295310150464012701929606455144935110803007273137940200404471364516499453124851252280732605525747261239734331716403495689703254198552368248320563594753014349701864730164689250258853049437732697935714273678135213163721401536750421927188000002823622726598207591280826533019968699440488992197455659371885875110035032004628907250303836087356736778766994782633381448762629257616333110556150854900009975020216444558983868928978917249880039306322507968490917893327634667480426353069413058659871711812001992376,
  482560364653626662888347058356690504627358046547435413737422554450344757890410577141433036282476623284593323113970453854056962967482574362693994279752582674461158314770663451601024754614402949744315588117113815140189485304353832351820149726023135577780851089967665670644235710829987644152440518329526235647753378260845963337461978324926908875871151887023400773973226571450157641202610672278045642947228196430625272601436884794820055358002635238054549988151437145728543724347363546374659890822383685668533032317295003090956119771464788327885702884049210500635022589256244594265681042403608442970093266933922506,
  3326008620643258296627007763483545069623341665908318281208936467764984826882955124575935179284006739025634281327684018687035356236680493476012709895685986108519045736772516605274531800392109493625482208264996638643321071795255617695352665418001298586944189920526523611645804241773764234907383304293348398007894465492585910628434835095308515955211273469089000053174439227694367978865489298205508395533779422902225157874315,
  162089037208273022218754949808677292346387560828057171331943029070267384632347326722335612169601938958841946767046754559800758930778981588674108881117431384497608043877461249269459323714772577407797966604762299674714343981426547856973032482493476191737285572359167020430754870760060753855085273632802661758450329633534816058732586293814321150510901055513242978972955134867886180921311684029391202114325474486076627084121009107573525990472771259050598206915409823780572828,
  12098600375676853547850328075755846861640815671670912629434312547923014994667495503321560578932798793401019813877109315819678995593033717445266061196596481759426012156725678826464892315367663088051454001541044357763807689202333321408429144421944141844426773689824088782199549193594270117105720019995631259205026067600368558423404482208482560487717566420438153443656085319720852711521776120604799756000893653499252827296127956804276109868759761019313320188135001849303421278991363870368,
  54444706568724777339148123529217679875101841159557002095739986811260489977055603728626543153695577871898355261725982612836652803347723078147800313711701334905298359986354225107412114366187679879369017754432477564059103786822641420033649997543067120971216478828142889382500942204643640750003738703883239439067981219158915504576412270,
  352664066570099182986729113729611130526491239209911729943956634355139296902446198373771782637716384776812652512823155240962242680952254921853970125422302696900994731668426990155327019956121810869455970377636953086671391981884155041792287387882503999974376072120885482097410404478795284389045812683423045524625598151781046505480280251265561434539909451569133448747017501392988092566402887108546826368371427779208,
  47223253458367422275344505527398595387687909062806845308300858720089137106728094115472026918775952714489104926508017457826383166899739355400037440949038445271107729377227276453530153842193828282410777936557855826885423557522683603013178701839348576316080384267336824433456789831509810249948990834290118579100585576,
  959953929250513690372655670146644518090898580166106638644014251813142110619971195664378262105615066755811344685035355026385889173111349867542662313329124906220139801781912639232547081073884364823138491209134163208344168885432176248948472168017848450092492312042388897035810938989788657683178475724387144444338575821059898257199482400034166216375807593728690672647315890553848827080150891302735238096198427848702815836900581604805945853578921169109835933321200928411278248740684500083206730004255852830334411814812938752399291474410794656660334315681729289302703857934736556242882164561892009023541371355012975489834982094897510975197067618825807937420619192095284940324062979882065329822867527399,
]
def cpl3WayChunk_8 : List Nat := [
  6503700614933231422521726633785867,
  7082056156744247029511828030530575105220225881654511457946737360289926680,
  16632510457709461008326574099567655250004737551426799372905745016073106988467548593618894914755432587897819913541906572438131138350516027307791431558291198458409592680555006183607868,
  6753975177125879187953243984356386095583389623350958037796825086486,
  25489248536650482273321064167368166490913751428578641031939312895424548994640285808349785009862290071650635763572189224477944437928411334761448019890813458909713967385675030646451647437386071585063538222352184403974096315962864610315854,
  32047107314171524458448564983304397124492444820015216720073821684526149714787471187593904240887328,
  17440451285703155786285473314145059937953646466979949419231185251748088518115200555477369281656834168837986210682193275167895629508288314806171386132355470245249556844908410370119852285502,
  294613737961799153105652288526223669570935009859916863743968571699082417452664114018343458761625560401554465912105639885352,
  33881022179113741957384497485604405706275172783752910584410424660928828918897739225243426234486964074247652337643974873946526898872988848267894020721874113920117717573874607049534120675373492249626281824780209150861914500059221538955608130598900881953224398691745450167898,
  13758090419075498910241491374328277789563864312412560399566370348560994905497618498200961174715191208169519179287199939364800986293344397579462816956685487668,
  46116457683238545609905228283410482778771271315924131269105235608769546654484879075323353589653811760837667967458685873078463727220076219320526701236524338302760047862673515382120621130987235083274384477475876398750784076478945237539273891498506310953748468427678376258846085518002055111795984878904594680911463,
  110905819787031797082340705879675071436999804715952760979324204451401780715036485126477363741449248024992422827429673508158945173934090164683977971528838475834539403846075035399265886266764215304202969015740996560867478895003949273953033577983643312484870196596941537189663001119343710894050179922668331547876274837735480483888222951864475456904018468054018922682204363128899883379221049589218878700339601605790233244208780,
  21084211865017700779876470268327700226540971404281262301190613649522626046469936704123025950667794826486341073631510021845072422525939721578842128423518748164028200394751980322296040594816192248763980268366215750,
  19175978982291508855318853940258244258168499389343955620693026334611345156049622550178551165202933330515831985640324515925736127994546915542743016171156705863830641553019319106924861157181510345833026,
  130934481529365013038345504051973858566816196012033101312917500826327948781639396410278742629413958035702451951401561647043756509721562278575912042344422359758580270427830728269573537415821875678230507594664813163793660804171746298379595221557670389190595498095528424004267310919762845895810633550440742296225840510537953678368917431419431142437570216957953388719961905559795738627962056120082219857066816707810878649573732743976663076608704147,
  21084211865017700779876470268326067171086821710594570820214397142588306624925936977971621047770692386603452939854050477458082900972108733311547436296792809419531176601163310379928150692421762629079305019741703750,
  194350444965444028717637275222479978083997538179783322752589265931497072100174834058303261166160697626488389830072395773238269839616184390967809163187887985061467007895447386933375120407316169888449012905415272665050861589905694081488425341338598166899751922505276285060432071734385600110865077961272089010044756669767763376748,
  127865704618520520544475317471209125112018679044194291267652837838560412349569799710993354501103556660789279867115608222053837154232205245437733385720109008357789382240251155767717908463675728687811010748384223406360214833390792006775406828824347916534287273882095824879524843616382989981904662763086366531711410115177625187531818452364571695651301053668969810407953935807185947949659687222673254748960062308298904500652660572517462822620818,
  426344695726885299887966333758128809301473689671992816224704534816934069637296742404914634059684601365951193346237681654700393595868769740897965269324059100462843073257088456184623224421008953469549410917046970773109031297898019086279123094053009217623869124738736947487466810319638855926085142948155171449122202858297707363842910871405268935599819593536238584231734631215522645666995126777503067156129825102404415992982375272263203472,
  471250356107057287974012117501485345819203191682143999780076360793559219505780994763655249212795772238496233854541803211685080392379738439005341584599269621802656236234821522769720390762477564070249205307264884790353494963228371930239123267702608743045932911875641152947525921793886003546623801933084919159644596560638975700521231008859041438890785776778421180091429561978128487817522282987444579278364808809764048281354633352394901576027657198773350483329684691373753208672990182575228261379300772082148829150805515704834580148323666655218568775217719595546949288530940429239507759992902162476480972292809,
  121942238443871040863490407439431309806841544193453112857487523878631985044069099150651316166976505909718780390850051766048408053150050617982143112413399682521583204280778469742028063939966133166925896854909983357833177614123310098345705331650672864177086306335817176474728382627369199780405954274017534128829501700367690469850366688519782252498828415885989958260804653457776839671343725109296987340332052031912260559973927629523783312,
  1609008861695238286183635839731984924452702613966439734533590338764603589423506507303457276863681621043699683548996097504549541542234905836730884749814741966615661596359085222685519094260031911864712815405550415486462602844097691965606153081993060007353898349063113709458682600139960219996528772962415148272006091196216699335268909194648701422745077083403218352464218738267726290650880354698761009179017307141196871395707329720986131191624349635201145475919245385055737505861082896411773742451952008289838465973651961915240909427200020730398876717554572107794776840605676344948580308984441997055749000904,
  902455415331737826941518665009638892589093453716967338345719756558564433577225013275893842131743623454300144640220240456919346146611540120620911145482943426170354122836134324608907546331989102285968760925746482139323996724187843083421477250209926345657940,
  169962674279702092545837689574160533568941058288750959249410092240919085603394122168516875975469120109751310921758968796417777493300300820896354973673577880086741868184480164161883441710838372418604918018569319109018014105560584975864028006209755026563176093463930459108514386226507114429548420908254368220283788851145344400244719783763110280059890840621814420791205541278507351411493917866646475187670875139830370885681750037126739661228526126193229887633842483029878849419934,
  9809483506147408724222571698982876588270252421927602725584415079915943673365066764057509277957239345681229380896554176245697815813958878907105770240830072401308619214149480702897480941413346556667996205568629210099004452922466938047386651932362280774323421888943034032034211926781446792772557349485906882099716508457119578322171723987877459851338257250207241957951049547549004074086938911647285224948675777110589492837533409149973341879228515201535627537106838839079689008525164235087805723527886830036891638030605856307629820335518263525927094666692902077539005550006053224528452660007708134858107137605999792534094038274338219324473909959987259289705103387282563672368167575405851409797395630241666469301765492734587597960340005498062862368830545751044435611215035157175751736785905203449490684322013934258679127121491571144027785921752200249482084956317637083137286007560675569564789353722501428529443338475044212988172750623370580307768949738270045717188258460923894183745779206626050889,
  6716792959896063143321430432986456312816878497632011067479707710198283413366696883891444717807037173452336463071666236129358961387741210454246764291543619635160811166404757936809051114401383780060390300376540799118097764172525496245033625241621988419691421672201637446232411849737509671553605272993648794594673166945569105321359131225117931417503576135048707157966946400734390700922500181339717168939901241891832705193244082142204095784068099512421364432445941732949899932,
  438886094938085682670393525066517934575271338815788361172013944498818200096772468906993778379722401654348077069903402131362662994930342146909682117197872691269316070525698074628145856030026364148638783716978477332068208938888561165556352687465551920975872672634574471616706862059250184426806611961856296980907233176959013965170582521871992628251640637930586477129509950199778211457614562830827960215142473884368433905093455569092345103051330406784996770463915170642519933509669063496755644138778992332766365652616287667359979199586542543476556391347508033214071665824633751511404681195775633043142,
  9413667468892810329288577405471629454602923766861781995727406624760052545574867489252639970346923537906716196,
  2351569085847523078113001738817061348119199782311685335011780114295286433746121994736533416653062388361670412263322561150205682248759421925667572521939757893256592571522953812726808816402959156534077297603635985050427448348881255135452430962132711018821507444762886757708558446015956550509496429227552502710338740602661103281220388489479932652277727283928690696652613873806392542731252328920106410832821752836985632056402843747033183614040489085648593289040378910420730943952037526895773381651005212092684814194282998620602321534580271792560637662998156357052577899399202015766220970037795525716340723978941395134881036158835898952968691786480794382040,
]
def cpl3WayChunk_9 : List Nat := [
  5776446534374159878,
  6209670521115183283056948745,
  126073241004504026685746755334351291790278640146463770108554292048694807,
  5998734999513536781237771564040516110679303828139537,
  237987082259549029860550214104145701370125250143528547359909936000206670377318949839660040335903,
  688955581544233437076453344462244748739844473556920226222693952107774845092437850581131400204692421683645106387960691061136026072537700293655805619137778349263658651098914361017580826366178155651185698693724741,
  35526826712486371086623823741803398025477745038006560370934050292078769612099868297847664031845789504243222920819282281511324021284453853452326907822898677100879544020014952824458219761183520479242704306504389760238273505949230101677314016838364407646473138595570236985657265756,
  261669564204857565941655196196634553703339607242310250740019281056343218818817421239180961444526439054122531,
  39062159068361768617759743414270352944323591578834505263053941472704614422494760710421888042453323363153052061463434624407217324699533242203979259936364593483000097547348179750967066078233699039178347555770929131478296811507302207753493051471855688051918079739196301845651304849842065378912,
  24308441673899156831093849341743628527369616378071094700661884449926247103331105504033349979233275954300685649531029565921299928272567929112506324355869279115404464695445757731830191390491187549740401135070798552211536779855007308,
  4035198722459675144106059901959584247037895814469063589970860958199920536451157479000333456247432439401996734785276618891314207114995232074964385630905663862651333910241488488571008431103843808575582823979306718046991076337382153800392665891927502628162313377790974690159149054052572919563905219292318294149767110133579514237194416274951981364479254150282978370997519068673660,
  91739143947132659219067055780242664179963325008750708273251581278266297639304709027633448199829174589707244620908107842417510895217606440448893537221132727995559295748707067600500506620404368406611867469664849197870849782560237216598148556374528286441033822712861217642306221445843768022343408388317442494880134849646933066958239216409305184783151471980246398849401071584522779525968270381860010628,
  22108398540572800612959749688081986592745425630940140678412672790240576012864894102768571017165176078009534494336932761053220315193898201714484106657342863678569819019866911931535941475893170336123022582902418455935560,
  17031690708694488072544407533344785095657857877910106854717954347410242693472091124621093851845661975477803183345603802157462894224113117352053429139819145866701647620739485151131361853,
  165979174101271574750776975492413901564238935282205552359880908608615147219380260169662282644697935736056870967683899819395997465294268168241680693981151086562239562504950686620637545499586246590681859683681248579282474002690684942727979689185892110706248588203057109397334902877476518135465437951247565123963177321622559880600497204296681347629515225722294780600672287694600672423161628678220701946542243436422213538417165313770749828438245044749000205548131298386317705885,
  35236167128516888290176178560364331945649021721868790280977779415238513224143850583362073508753264399478699556,
  172617871077424237496022807667443979514840835580521025918256286796556750662445653129054133826301773547918463185333233920849122923982740821251810426406947827137254421266241332707180973577823985721523503494103899549339741516989560638151979558097968740515206251822345504596640416869477974258431165887081783170498151,
  134076909086069773350443750492690579573460098395774368292053864680072767123976040093316512561238531508103908527825073017808908698245150671065431782662571999285125191437162053483821716151550063878614836944363227810334357700560013791404272159686911788610784469512989054757020236942998211570542268548699752400347963737310544426215426741100626195653742012987232625131543671239008095744218100030108976480151415691189916420627581897545495399068987297428,
  39789199346372681469151249603726899970293850952082758620640940999366789766597972474470434965257687953684933535203560984869366654843436,
  716280543502863940152593019250937613871555915368085330835801676839298461589284696499388084743175390197897603765777640700629953259955072129170635726272793387421439361902898666036012255434557958808202401648247155177365873463352075245225997005838744421490273241788427208720565431457254369291767814937613024456234443934139422082430807973725350752940394193161453177702709932175265125967771976078067973751262420920342664604047880281651748515657115401711924343112394918299619768339541481414934234787,
  127865704618520520544475317471209125112018679042600982944539894752571837543464698880497467576254397876838596847367356317696158676513213328101790567562944909257032712363633942751150738382778905979932976508943271599008236659648161227775836055017849736403290903642812657401110645850127350868070903380385301729384707162307743275968209574795031177903405721566852543096103416983196823787763200368251470578283752543591880355981455021005688607346322,
  1687168076160946181173292134282805813274596931303081540579161022886484041430015509263925490569260704357073947026854248183063137591535684544264264305239820591821516475073900710425793870981914572726275694148508831747277887527239778633701690122526425756220981787562656254548400847184013645371229609623510315050700577961623304093539145757429240418698780330555409881709139548828930068529864176122347495833276987151305701069205032416395892548421128640068760598336993603516945713060490073874422239205128291852932698567058816450725866507851785764921932461327021929984062412626187497499605759934186302891319755675799242,
  298872398094381528346502097363237572889143039751638496987429976391306197108364333399451186314371306862782316721084396272144670265859354153756764779399381261508976554391352985648644367271353466205532326653080363977367834935757258446293989425667913823472497896587612667200627705900982755724056212181630131189779335691951038468622890490483889404861878252159920408202297067768450708957640591139626872520574768043991447937228733433099791686847411539370278160750968819934395038349436125143697047915859937451182567135049072173273466374039929462320338519879138126757648522895773368314476908114831402068840874655934173271897128364189445178163923,
  15861998040875874527268872499554321969122157844061572264968084380803124029024052861465482825298310291730424420283951030848113434403792900804344491249998221368206378153795402298,
  5170675842133047693715535276207252177366918152744686938863618706905771030865373025069684500223125363624591203605519382966486202054511195503527781927024113543577372197221605917498076473212807535703326246270138063345574276712490834587750907010370685509182759471260028854832345869752423442532793765017631219675583138333781668903543140036120754858767645462343373930608682438879229188617790202533501810643984327520011332744533342974672864469850975425421240931041255226757557715684235285873042129453720189496250013351440352504065920341238999095904978387310008522938731866877074663147679313690439320578446639585846198495835652462081985692650548243413092798262661395393510791648177716538356623013725171886785076782182528186650019930006057476508751028945700987313952423336294605263079304068942450786915397923324420929949591014817039595533791286276898889788092735847283233859408170745501039777536055214479263479850089262,
  5965710556573411998578953359550120006120080604745235912637919737554067201805005357232620537828038086172043519780731056671426914117742877200931030305092068419946126282131578066278133500334298648990829772366365090546212148023852869234170293248117989665938606755625561680595946833827189756108571281772911016534053955724886990915719958672552120242385932278360544918497995326531216432039972535985332386001457331562953983089098459428893135999832341831369366602391,
  460205425885798132791790560940149109765199719370104096604305693866792792984673288356619901564011980793281210689088511863345251210933902367254643307467409536595329145574442318786285461432180653219340283708819996072317489128599927529287783564276810936165774785334680638923211884000937981415317441688075063806728416133722662681032385161408657419668619962740943671072386419485295803902761207578006577255308217679754658321123333336669455638472891855929205677391843249821827058869901924393142661131817102195613472214017145509873004055079288775830850207432666973030191673494019152870824468227354607293253201608,
  8977572888272104577339723020049695636219906902684312315500518073640330117086753043283148340379050315298,
  93446628999433014237165612719161134396047174810458445351825763878333307201670684232728316793465038129628579823554000989267491240177190742924757735511526292907892016258761376906417801641422362907788094681853292302212357519361776109668754537040,
]
def cpl3WayChunk_10 : List Nat := [
  5647662438709765,
  6220566219648686236281867785,
  99454251022959830175975738720790373830157,
  10853219480372373013778103662368923138355040585760001478855758863403658271934224375458154873044275154480288619022065427731713578,
  32047107314171524441774504133130864983498222978762682214305950098115637958273562457042646234445344,
  611915479659538019309342388807100076011242316515499540783457234834030598140619839303450256022547312614219367066646429852326628371395234301438220131730519523628383150447719850200184078629009526336,
  35526826712486371086706406835465125317863195576896491968958745449258107712461666117660611382215762413127777770327190749485421505744908721362462552873155670807734637139928104825496976809313396170916099067174225919374977544629567676457707683024527733558389016859294017281758072412,
  364357182824318331904807299423075975314711462237432089944796034106609921320718582771649141977493856357553584315889913373224,
  42949298101699487874559289023908491673151266476122932710696078261546085276903660539547580289257083763521303051922133404585738703677746116657084109036834215722273342124599455625133806074879725478961940299978319669404574117892896737829199455978016836469413884715765139817831129234670935057981737607892580,
  420486777745456104847245620956180874853750139986871980818629796633839513735589318489586138192555252220916193612478707097236716254852343365946843791608252727394656323127,
  168572139724047106919964459101338262164608371108727376062420928217167444291926676676628978873981399627923509138544975991603916689220486665070261949672831893392147033471501148052325141809637263026304506725470787079800202366106734478382770112958806962353205316688184911478324107556776615084921528253283290856038,
  96195464603508575273292457081823731835169223483177110721253116304910067050136125758341263617291779793090706284746339810346636047959722031485141462428276604507581925633124449216605345636130797229000085720780097980050627536113633140451161205474209139182132625812482063376671075736072423780034953054346210928358207038735067039327478298030794166287557620953830796327681775876716885374614514625267162788412038,
  57089409436090902170225045238571427385014683708133487249953186207604103800433688168798813646426776217225270795573434396161723197469107526272809567939934789767711351325955014633938493612683992806891727832910693059112675601880039439411146235528231031148226867525508669395486863572269931909067602476259297678350027195360025404914355898682992,
  69016861093841338670639041061882834133053021112887689415226652377895369710885717503015907681217076307419397061688509541450448962813196725942797662638770631318503121941751092766146190805744505322467940489469667827397007959418678210519098339853828008851794694438974052498018720020149719986820970468976857923096584139835085560572856683654016812080471172765136719480,
  11380425660410812417910817872996840285126144064650943539718267895537627845365498397983140229231143137336011538179561626179789559708204,
  380673006084441478228137526226631099661635105419176817677614165215627402936100176373028289714098470162190295218845337854757050252648679672876803953722371195887243002232592772804134662195338658965269828504576888195421330312277456546230889296517768168653085941185348641910724508802385190916123504446611710827419576356982282596950768934426050151820627156154514232058967152159439463800785879095024060031018438899017121448848886525958786884273925231548588239026441387402466132146501401569470757172499335872494758135260258467415996516060372218297384097132346800884555294241147621215936,
  79571023335553314764663365519571232013728222237195576686072621637769153060656309595931448527765048081421777661123279698558129375119767627684459340700329006049993588548371002555982409273319835102594097656893420535280629480438579149306767915310302943310057964101760510255746608768304722835245259549722607981230373631270379758972867636988613873184817025200549655995735517195945381502,
  154580151756546995370441093568155742253053083446211994074480904621721660750377726418277327396887040717170489576827366338799195487241588307970249267264268798397829180345490566810551058465365606173794305340690256994441137919606534311568973430109414251028054927939142648660341328055296633356082875576654200781369244228568301637676637592874103642274732340301264623323852192837691453640200709172235770984851078646754692421394296687640317650355103631300515892531796381338,
  35339908196594544049019548029845783050623221079507237814568424205112142436922415522167315562691747702292962372187150887,
  248400726744923549031400088177418745788926264966619260538875597031174762867485474771267133391995891316493925340218773056895917634245370000317773322721635992504488635665606838297817600665094009409341853619526425184958350730917641598211824382066256725573853100018444990884124882414643947508504099576483816947121720074924813047286940833865948976388227872085661620356829906935547193322269623794995381809193698385893701745388049408709705418433133648444552801971899848344143837945567258150761347169228234155326052509685286032128686,
  87489265391476306170527511387102760486566812413327314629590857603963395051675377868302868404657758613091776053796850471385717279311183706247754938934995190068244241597082665752321151979055435845441326857012520853084974346173093435502184646118144432012838305257299084658681138220810346898340349526960511327718362264180433968593999442174426297076306343451726182826835703598750982134301062085250,
  506001216927041231661709035644147197929182009263406926554514790497758363804153663862061636196921896622851509156106266464763796334099522341394489243853649719686798410489119950248462209721587627718897418496707925648925338852491991647157596106133104210620347116748496694572143594756105072203398127721053382962432808972066615397453362758055568353882036207775359777156455111035791373012253311297427388114479869359093647489528057318076731732046136239045368292892360116865363568044698768698456816686293866226157720731040300461076615908608264049103799310783570350232584412291391790578520601458256535833075444671573709033164,
  4901072167028447929086878990477972925662379394922191709712421487541800581888752329645421853469883609464912812730542406845861030574448456429109069875588274690434356851659557832124525212840411275711509874483751826959147043322308174331869820238249704484061516042996192089663480777574528485194833040460370976585253413439429079028697306861301377138162627472711480714564658774904089860618122558838802613335751145881269895656004133981689603728,
  14088284353231616676599522452621401996994661448835703745324185459256160183571229592894165372472690382226567269693574352061305740594392777613159221106185567351349,
  286386539624191512378564457126939919449576466497414182246724033391032583637997353541381320101466546840096134518847012086129030407746159469293693776284561725852192340782636686925278928241881139859510226096389282075750409065037635798648600301736767909979475413398247400389261730750457722779689528720739211885505985101239518722619802098585941818793709400695084556632139668686166639235513576857297255180127024503858521499057221510304408941575790510596100014629610728982284018033634099571326591802081226913256623928783662311472824706590782632508084,
  96195464603508575273292457081823731835169223484375782678333050090439361313431574573359770579584076574576863735614374177183528729756745419612150580457529656676821497189767427651240102783432200690438066542128374365601548471485722120269546663197164230368792779860847068468887273504005140532329972215824316648338609937718897568433823002457529588048323966470823425672627873250674101326970048930891535658686086,
  7298105015336156296291665620166122078700753548064498035235048253249652546254215767533600299380287101466498558778601481223287659115683615708498750589236836003005580994786557193795436801303911112613942872929593399321781804270412653403725171098751176079578746651091496650612660119140546374057276706688821761695474357380102510671944206653197455117737266529485399865476963553616818848966062028683570854433450685864675456058091322710143632101307433300652752671498453436430286332115614,
  8126291539115522325190921961991715673482833798048710820583964634410479793711600952148993349436273556994100603297184856667728214109693426410012850333941809738459458675640780862011,
  82997279271020309321085772963720769720239167464422576394001541791508198288403516536185404100813867715683418267817118331624018914440546573030095465660883651633287897427814329726219179442934115538388879224610132736306018514830923,
]
def cpl3WayChunk_11 : List Nat := [
  6220528395699909029715250697,
  6543039918277940635846729508338187,
  104285340720651126886703747511025058363713010191,
  17440451285703155786285473314145059937953646466979949419231185251748088518115200555477369281656834168837986210682193275167895629508289830838537051020103543941169514911221139709718684503614,
  21476639514220511315100391791566776855725799530950180370,
  19175979575405355708723409011082452310581831434751087347431241661808270513862581930279891918957854496631091609742204107298394574805006477226256417299006191126236300177631183186684287186997470176122434,
  20107471337335301189453577069300420867104715593002161901586345968507551394036088043966659956244611635085400788196302605783153865848699708172047190940232973450417191491050567885067186414715489603253462634052,
  10801694215702445030586949173302188108579118030131275257666461809597359487943427412307862422686093935770719712937674417562453277805732578832409999857743766639775022160630527822046185411828593590511614869261325641287,
  39062159068361768617825780230662817439697737232220068154287089880061266231645172970098111893888144066059988551089695254121216930086254534855149694136581453995862531480489105344656734954335688117440393671425290654735347605189543597031215358178559697004799676614184798652173514542257034759776,
  226962167987393407688665594200273228998303651946571872100744186401564283730811070176046621,
  149722136665572864195862886928035228852536749773995850942772392692929845285411506840337540035418406272714539130093115197087808966732046891463758297711478822648831362470912463227113013361735183638416396978839261926275307926654120718963598791048148017737778051994887916967446368549567217241143905,
  328444006452429278741338396193097467082879257526172785584531229905606446466048685639947512554289252812783790884324326020737939128681802354145683464214849576985187365052538304448373042121157580993006226355928602855708743897564770667622693846427449289072285789295764524190038327391353938982625942098080548644147721212747709500972846001936779927764970483226676064687749883745409858308048984246110551535237,
  69016861093841338670055456718986074327279038184710299975223312590526093882847478983312552538796698697252160643347873933361760333505483870551321535945077345478398091379466948685235985993066490353474811230312585693435149784319889405423053835131758150355918455864112975510765885900461027420670044355178520106518110651847392553854302802929621797248567401265757163128,
  22108398540572800613184066697226176749235894408309227107472203327167752507302764652373207893446511810194241825928308411750946431898207294021434392507749026129434229919687298600917443757207012991953391786185555155367496,
  10107848478578429423456357725716294990837468561163120330553393607020520624009572683717497402638890180291763288327096871,
  105768031870872304040585560861728711883240251264728963260038230286070909819646134322384579975085634252734616191885944311672024975277770461116207462239063229501667858891424377456630311588297097803911194412225390314916900299595366920776835474130347458677286464386872239002329153382128316346543108246826737262293528123524436657695943783536385865193916901064626762687435546535106216409594732992768987687586248837422700170,
  75884841285279574169791570205283494787862699435434482080751036895512220841332627862664956742854009870666798278669761746739843149513873610818646737777820590321393516561566486421376187525164102314624333230953547775846242071593172047723287748399512528407784202036118104006228878549720299766887963230852398005299409032721151866467470608278190252294752949715107659771035512537724,
  162089037208273022217555640129322475588737390025675429646500133068923360889779337867808316889205994482804367366346071517684902887493218244264232835798439411703783889765372453610438324473732703136437717144913064018895405806050753130931120878338483014365313474922244509382972514485040846904105886983893131859900642572587433393311626385753678189660849227306196485674088396180608921178661367140982886168143003809324349389402851473443851270959653519183979931800559640256712348,
  60976770572940073926338266501323055040230385582590375419205561324737602140558308683874554923166312088978573818117775586741129752171864686514183263772638879576918151738268349951638336704062,
  186875936658437336090281629536685677380993990411624042482105340222279037926652741576635652270935317321521343433421395403292811705774831515273944926526025234886193913357512728342152675895649232457282755097661316101724878106441483486227744139844297185208573974026362218235299389956669950538504304568224501461935882276011239899348076396059707095344995293339376740113201474579154914711436172068827389240033513907471615145623901375712950274950819484524458077642216692198254929593029667427508898,
  77706077476126283949866567890210298662771404221884909650689061781004514141524610931368915704682506107562801437357836028661599385102206577478294259484488284489106960959044082095489216025768040770175317228496432922466551881311408176868646654361100829089571022884984938502378371634913586961293274348392855557426594849506459511262689902876866818349827020508270243605540364838874749,
  530580732040489186530908213759597292215789954545386181418826900960977474084304232237825142236823574673203144064873284464556162504824740738650067953363084608470304330077039440951731510021023468322970579497604009845247536112590642633409923494584625880755441098291671670007680042014977632190750395173231272093215945100693723307000057307390875642240209998604255653691607074509465974747696528147011220919528843493080980509979372230359627052662009352993236103087899401902215468726038056086753055013647277071959558173271314096273873602984819083553065466104193065232377645265349791193757967006558635745895529354066078947362213582,
  25368238831678995097459897114096309517120810587303081916865547235404240817685061271452272151154832143269540980233743515220801794471932908025556864236105810791542956844538036424644966260865121543845706977793447853049241465710655420915047699745330828960186695678846962776411255688384683304441046644895815254906220879100412523,
  24308441266865742781535503643175682361948344908359073120913448246077756876787038966748337060080442294908311639735613100947998990113338535020862402881250461808857495076080790797974721590473106592037932739671234589997969928457555532,
  360067905068012882193136122513980020433318008604964064901645579536111602297301064054134428039769210734792020218329819053103243169678954938766686956611580562975454000053452642859636631239073262376482072584861715421151922950006502240603429506959095134097625479150638509921719457698148035131997105748449444679271629393386563387817159721031151587201406279965365874701081822334478697323101341106365844476137094,
  100868255492088607825767911477030401432794403683095922051648707682537378467163538203178448838765345288319880433234178014008122453370238781935092406118783341191327511402592193232916701883435040270265677991373710276615019914232178871720537450117766870513901785843247367973160568299412923045639565467124554106380202131026319271344930698856295895635136629095412668754672998539999497660115052036047987450315093481096,
  6482019379326825522273183839564334077732568982157078028225648094861857148045039671598744046026296584865010571599876137958851226908482004514854280498458681594625102379924325996003841511331621128112650318912807100810075592774251032860388806876584745068806678115339800295136161273692950834097527407607960869114082631430397994407094769767139168619374049144608385000656059874317110968325705425637624705389195410511749400990747569570998749189978334773212467353697040025,
  387958553432056903248205319614096032290453179209681795223434800459686566856222839230964796089942033495368334851147711699724007770287259504447795904241758741192217591800433504827533376346614873836815379292484739205576446068716912027611422118632339749674524117925152174492595461482421449833231429436014129136390468974576366438539848572002260728580221653929075739541978574015777982995576587093653453402999224592670711099346416993691183805246261585129495622859238045542316223370762387309036964353329039774386183291866675389350450355911176130317221487790279344737006663783787861798913722134809848128102355926820770339739845336934680754612765132248708373222828827678480144094,
  910666742906272030363309441670640415700579092933967508914346778895182341520436707517552213898668239696413939914083987444788667291456152610278660507701183703617690973557164628904218262599027805198980131789537214187467841321350011492145371308523429070548728860208795707604606343597521410592882222588908575599721732746264092523938051612843005010537844908318304484319977480754898712161843881882570301613033524916880717757792533548447086904452866217757486314714836330253851729248225964006415739983956765264009522834213113548782592593584,
]
def cpl3WayChunk_12 : List Nat := [
  6224155173158752917239369225,
  5811386854651004422,
  92623989119157036930388702368266,
  33881022179113741957384497485604405706275172783752910584410424660928828918897310369167910940376055157783296366049948453412457948441421327185566615799323221294846926184777016482612311325140963181427039084877016673178498291179620368872118136122811371585918928178537659633242,
  20481719507427703204250709334913994782824100531728,
  14426403419272510345305382061972166596251090963837653902499189915223732968156860050269538134102381305321490447258931629830682583514307262932176153481576428010999350,
  12512910133139258196622329914041605352376337532754183287886133523208186406943260111099186863037933327213687000125388713227610491082028716279216688,
  7390819099887741981720793739434405287248563262218731589683716239055189590471050312431620154633835863664493978780872581893742578425149876733809876277300753518389377591,
  22108398540572800613184066697226176749235894408309227107472203327167752507302764652373207893446511810194241825928308411750946431898207294021434392507749026129434229919687298600917443757207012991953391786185555149065800,
  420075231436125113575278335458827715283724212606802709408341378403787487064793627174914215430982731364547446979226377424700413640003085679150,
  54444703518000509424067394348417697708546001120533853273866698899910494277054572564508617903831712651457739189033736927405064437682507496241911763747071591858822798704207185402687943424385529895848903713035447087489827549102589599207489223396718714170213591777125362678541085726602475337750504055969202872772341220961370523387543150,
  49517170218361078179791640227897509557240236933441750625996881233276187030824518015225196098382413393548127687418070912920094662603027337382169383001508868415543968628843370364904596531128192415505855450050279777885825268889401038565881775456798036872442143086699507822033815270845629621684069758264981903149879916498538,
  113567559461920560210468626990374954128180203189699163362042658316786569102090800046562010544271484773383131068022546499971807951345311059825035962665664510324298838716713753640650803127839481731302182309850946703950607952481079154511703089894861401027313791811561489267803664308624885864683884512654362887320435103253843026998610594456314522467022074004973883042288406895577231702485638454005032801503145361395891093067404941,
  87489265391476306171415198041964818283656574608654691657518198622992173327179451192506561479926563987598453201261686307195024075875171191079173591396881186391844055007685573647868582981922563094863373044732067283396130223884310611958468825336835743263915071418018514112989241240706142092237424066492819345235232269571539413941425549954007230708332084300573529370239293972002953868046282788482,
  8165054976663763752494308409995661019111054795470692911749682092377343103259366256027667998,
  87489265391476306170527511387102760486567807205916126511813718107477471961312016513474891853169607724864239331158239729590392356970652219823039624911108574157145420858059134005342194212397897395602695898935586869371875577155440904872777814606079474647597642788314205181722596115341472822109178988530856106491103806930890300981945495623892044000155771108417011603984884766276433487755247357570,
  113567562974570012550534435462947880128173170402297209670284352531292835136916369426636696422558795042670510528550830176313534434835872520310118985304322372863639164449115475216150425644600922066893763800879165226782898351674788944481800357822512997795189089263278836156227067811108756003731047802903124933769982756489185370554446519008189464493022080601767553015237076097925991215319618223747235380385755498848546478140425869,
  982992823552526018931625729946698890634417667998832466637892598616742610711264464238929256763555329164924982794364518042165959432310189028106845424899529704360441863426629686964641021911088763114997666996930144585091717065377331517433164583778846490534526822525522551631672784547949497337765564293611221339906111420997082660057204740099606460528154751249356593149575344317849411085195408405214759439282533465341450331986255897430648671073177231573273844869663651049598505040473048702728626006902314646934480711838531492751811223163918628841352008016311906856780095190853117254250859350396220076560945007741503376446976477299166400506908186399529734018884888015165092756327305535184465079972739944168,
  491541968078588962517825643153653347460983819864193396203050817110370132967175455085586246990430173868249808080168580961468006710570176826757989018761877267895735497715788443715220642195580265002755507637474044681271448338581241206159637488840730040225252757544056247096908634878735184110854476356329470577213047738736316336322081279867558683711877921916017764765236211493439917217014036670267664679504061371339235833916032648401944971077236753248041622,
  195953622157557588128203149973059720845453154487417354069320997108452018496998383104186886005953649837914087127503335426248131748916069379970098719478058327479286122501815839560654293168982470948616867986946739048899652683724578524788701638183315678368471674359736317719471923137611865235668202866545522306510297806455964290665636836666107178430564775751352707908620284677175889926062729789219913475634177573235456415438549694456407999151420600072074293815761223730589469896447884227377529414308,
  1080812039516364234123070971825042680535604201276378254049157053859850896831464228740273701628656434461033507944663684334767731133485870022003174020355272568082154763111953153348819026442346537052042072902078228714268823303024008970984919492408869188385254317844984569130469116848506945515717941958414250323011867370220046002764962591540654408804081733322178035691761620101095552759549301827707418107833417754171966770225699395920941785992333422129715586046909274599878840025962191691953190626084058180010453532390120214841998855451511774346405632178718748882440132086152431573961720345852200948192623179929865230985522531007604338712291217185631747944532514645321737389350370291967850430405636094095580506099436,
  380673006084441478231999924040326473292295809624879618000154895151811683479796112698583633049632545821983658413066231602741654835275490241603988324514161246235045634640536431904633949229955810537945668910961732726540837009459138066203680929835058248863221176003616710057629493862217409614089302003931395833822647722883361905913212119913183279228632139354333552922039538456798454553752761761973199889722565515523883040932059998625398916269341438960167138362906015810834212561520788078351471624750999491198752069501055184584816904433709554211058465458824437312372855197096725188288,
  153315467945546612901119344451104635860734777002362078692198445111524509304883649329006664547505006279542309557104569421408599481824956228739760830871573125940276355783388991635277894889185261404891434178380775163826056820094668129677071947055842432234729139166868231190900307007755207836843391586,
  140589829021834698661903688418329737787874353106838737763665208030973159964329533328175084523835858197980344429311960901259930982649876158008397016489497231776944934750881726598225030358876631186070784137353231642085726311757730313741335679435988242519489239809262169655983787886271891399751384868091386892721217756646767946500199427141164644200704821530071803648930854852973092681114194241814493977650026331773475201428726003408491543622465853297004182,
  346220082141773198807766244705477799208883524027784743880005660267462087607361489663484733680909449363863669130467963588316160914720074937756400796006230974196755382410473057736803436114199242445924945768465382680889699814370581806754624899236377000311305372957666015671157576255349100278880835585928583699094321431094956184404942970659340638718229311238385510649020087340617755264142808438699217742469883062367153761507664024736052049658129371171816736508418766475234876585526112121486689878857035498868939156777706228279205097809744200241928316846337290233309040316,
  133440383837568248320406680862386067142971295621772645731430882777657638680720809291300345905328642826749117555373495274931607960634910203529024126112562139598267456809486342904736320468990082560280177936047049942303980811756723728433381395076386857165114125590407282400230017165883712120089969928625259411350437379589297760871132519371941465057823445715542912852354029472357326925111913581774001928779968807383322256325450428917898349088054749726674888788429631429998318603834159116576285779736796864548937505494968461509861490464433,
  1736797984991996856293762760663956659426870345655191204293314693967226692150197048628679233952747509621238649955725517444207400695107171957943518763041837805412055183493190576963704796758365853307495085900325414809784545239308144374743629660418212675447689724490375347443630723495407665423002220611255358600190937855568327147498648139892609025192362400783639050076437167240310417100596529419136068488821361228422294098984883180235646009527040618368827033357915238364978760754677749551734674070012525582793789581548267033441940565977584486450391115165658708200408592300166507395460136429348636204782069026442400650398681280276084536542961911473489902264121584296667710287472462702519802545068422254036391329527771895760152521340293027934237485428486592600305844536157933312,
  27892673571629704374716055238803420183341600042752797865092189423321989104937655032168453984919287165127826384293763967877465872445040450142891479936416486256617889983490190066081767357376310195010337894704698470535797991111278674022542403404246415839037484413232868935475356214986746537539386816549969997047778966889873098178042018415,
]
def cpl3WayChunk_13 : List Nat := [
  6511311476348831771490691613473291,
  6224196543499713291559636489,
  5327946972067764602732050927383584268,
  22992671879885399063174087711517693607166496831039344146,
  17440451285703155786285473314145059937953646466979949419231185251748088518115200555477369281656834168837986210682193275167895629508288314806171386132355470245249556844907731932322017065534,
  15127180391767091807838936301014526560830583958497031778466990564545641020818047684071431218504538579610454062437543984034333915839910118366797734924979610583486014950968,
  36947799182951724655759776610112589734240868601030288637666556028113139242519862269299469591514249683841063550204454,
  38742575476062787612480260839125180998154372509076153333058122260591650942873106450691568326561467298666006820602141946408,
  72369424138335775538026347775491486904729768536495572250067303071014722175414537446085555705135778025510884559877711751646242362199516506368981016459987506166199261034057044499151869871643858538911236143538731001140491619832310188914423055540116317850464322676135031219165054381170442738449342416645650903981842254028360320631189916470681085304409239297757634551090810,
  373101755212101971870522674609229798722264537331130460103471138925168559432415828758168721384953708910134870339471271294370345,
  4732167650643260720647,
  11380425660410812417910817872996840285126144064650943540824760431197493089363973631483879493233200541977931486559757906584108069293612,
  3539062489309531553198382626347272890536439468023343948321650965212791724331862360235436757209534861219691958568774112795995503923737050407919246948813480298585486419523555894362336133783642096223098858335206059018154994623801372194381928404974279155968940755563735099413595801535921720873498818241124906656932139619514773867087254507585971082382136897975036904692526307881508043867257629461109898486052117078089926282,
  91739143947132659219997862702051301296603476376844701959473802639302641138720520213633760210375476759860035663966173981253329565384883506857035527772576086902014271823738908073387447268852433519759456253752972183754380645639714884244963406996397876328703009927220181454541806623214683650509949177946776650790053826498673367846328594604985165977808542446411921594516239079790962220454675518015409796,
  323931230591549711336773993463727794992198712189383800591163681971043874859159942571917976260814398128468529935755589915732352273747500,
  91739143947132659219067055780242664179963325007607565613988033585462634134422422178593886964122562211123186383005466280766655278610308567750285212229096521535337625004525682611229175492592635425538385963826258885844580463168769618566080928042910092390286820276265368380364843425563738037650238634960450829168972853294260834464683134304101730633351104078003560887107168327045278105652341378634485380,
  28025724680042021607901287868678177861822954408060252580802897074110896383236956537039243950106993405282436633625265831257227175896704216193306680328773429965463511453250108618130603644156346426990038569574336101098240072246786103625983272657358418,
  4356689558978727382710937767666246408811571913587415827964423458521130832000584307934817171159685983702806705235640097699551862266715200589695456763040379698931215240592561555592348699352465860819606343088482300272217375572778668621985907231165905995947597866449630565373238691655563231740760824172490328296168197556698810958228047600905463982435556950307424251716509074415061218372081074690544715019766500134646081831569306082340032686733032410356895432055382777189552979309322843269579101334575076796488951147464105561957965760136703363093654541117365163223978631861869760296466825076652186006908323560012928721292210725534196929441895383996683978867073417748482768963145836562902439699214493182297067509737023961237715866881778,
  28547350497682459494590494468044983604077886320048403178617347759651709679248419412218043934,
  140589829021834698661219964546782751126588138019651763982998529304464385397273073176815129236605668630102714264599573477336398179869729381214059818373908938706310608978160464853458662099659294000037152196784664425141609426634844048619590961225724193045800486599947898579798011546345580475691740968762119469355611153036146548170042531459395144814419867767829392074637481296289888845700418398101147132340222587531602504050848012222065164552511013926222486,
  115741083243192870444812880208183207661147667660663763885215750873995294348968722429522172581045574142762424760733035619433374682384259872104530836926616109872396966934865319678539664889054561000507131298298408291351821913578145857642822578565836944190219429772189109907422957749270902050167325819957864124540944866352726750896231419332794029975027947867710129890072441243959761913150935781968014479230995137682727197135014867059327059775442576264366100086962642570347444243724712846628455300022122238304862508790443,
  4277082810408756615158011173267329709974945457027533181780093351843858703148515266552266433054799377699816228024856407206642464469040463230220729180717921380662344892535190721458348981998148111784973673864071595534710156520578926077231191724655555621529751841178082054503639056405458062074346837024342121509797174197313186764684599880528724177684916672810068668081673221254629007800319818051543481427221549385895056568187947391483259554543959105263270418735880938311342258520829355564216274353983677086720739279772863736136353391163504146967838693792426162666121645490190466228516611137927117164295788266772400417141290175950480523896208075190394343746121253406171881980133584551598636738504852825800334788340440729545272241736420435002016239365820931791165499911579328347926110546920850538862251066069786548533185718650230006513214158049315926370873028454357197407343334527872976031526,
  136171490035460796353844998353026195179835490913655319193685540134741271338544210082416676275145489575939370003525192328738135467092146261282935198685682399446751450063598724358440512540000765366780152535125103664471574678258274930510893294282797001168753627068913153400320499249757,
  32311460665811292607674119458774953562045262130501661857996391926697567862412748688857947292686515004905029645967434361851175259057443983112955313911839467262083996629307140993616346091134061483351783601016956168427960185244739743194984859051237221951018845724479064,
  215453286067059404863301218400889544214044356821498973096495827364662802541410722498236633504118579367450268847526366036172266158399267462123093798657045799199804554514165744929990695767181304838678878033882440550584417809207037891795474434807717615159868517518865509706818054975869905456307923247632371625355340546509191090750611132981981710530434938725609484131163090789251263845201750129768218755996420890896367424404980849392307886447156044522716284565759425119069549199043668587766147819340168070970024,
  21847726301964352751474422073951303272126916359164231434021980174418804151076253065922107376256282618588268731826798418225677632834708753408544715871513071008312164384281035359124053948612577599603760608107747929027174179950237914534137886496092586266318590481382003107842672369259465365668945567292537232539606216910819101804497614669514509349750404858648278127966053085554240882498636279843880985930539097233514777524022671214771798516869927297204003942165825952703610216038071213082356428739936455023601751494580430663165926369130489345089845443612805816,
  1821164683910968095585088580525969018115189999565737772233066748541378695948061968692612974677214874175060054395589822423738749069696780629393289541527136644773566560007240443970316962977967243895820158187528467699245328368313249704628677836833041358190232382483388995631250444797955569326511105224901925455266285225043148029846151970860473238631905195423335520048381867005201364877241244660008400877025351186698005596531334523577699746992147158349900285229942191209196491135417205863212272833740444834493859152488947901224693601704028449090841911207450698120971492889448914711173413857904121057693744237982792837883888489940747023032158394295728408171160893498777420396508712419049980608693664408928972598662162297974606246968260919777402303690818508959698193825348536247521026,
  24773670734061518649863180775486366676700100735389041042371073884817524217660937886059405941203059566937684351989336278057033056083682654018655249160844255002283178498148243976545905693399438791688938272543561743198202044090619965663917415281011372342445650585703082078725995009970569904513292784065088267418079019848298,
]
def cpl3WayChunk_14 : List Nat := [
  5783206337238832646,
  5858139549870647235023791611859903551811365705232,
  6441092552217239271623682753243497341118478659920480990934548,
  22108398540572800613123331487452373305152183213907336147100294772452871292083693852584427876526245475591273621459060423087701762273146025150284852565144307496334563399521289297087831990611744339023873831340956932116040,
  9413667311265379497047404695726221830365668162884268834146165585513099086156398244845664540193538053525596708,
  14426403177709175476871445565637764366586478394484893629955235456665415339584517495717478981116986957416606164625959643700231977599762281872746817827606944716285494,
  32816237889711641045451330542903702655480263495695581921355593404954777307942370496096157942668781089,
  34410319461442273702971537864603473798079111841975355663921229752403664064240290843602892613560041478293027,
  75884841285279574170561515645033761372613921772924381167686572384992333319807474017066607659068453578878101288258331477694210231185720220182360638315547859265728556338047399492742671102528830611297388350447268398251892140757284488651130069886033008106368477614450966495667216064903218839826458100731963326650800635440072540084989451585622477905320026498750823583541405683324,
  12453505547470738811617351926273032971518084850166864620839045953018062501042051581956186239622866632545147472776951334898243443747851087386957431909759348686786679739264631243418954504560875262080907795272486703592966339835606350413,
  49517169389219370190286832284162391602899349772189555090582724000805190015253645516859489003154178734669364722371115582746960486446913694441181706908571485725210249584296477389245702695744104637531587357962330895945474726105863770372176360255272449722311503776707990512579992688420620016305377952231174689387249883846250,
  9870945779861747483844099341519819326989715391760859697806048444355977171884348323942868557264541191691175086256678,
  657039243263467251850560516798252819766849969441337801191991760356688351719320154744273567394916936572690111530266467152725244591272068303733640307557848309768351222132601128594952417722872108053225813571,
  49517169389219370190789245125977311051171627250799030980744885785563596597531864797560001001180791087126137182880309601001642363702740304611519496909259518185621501919894903885891688095833551973829371237534727074724110162507390157702405549608442885214362415250737824316817542857607379359158599216086584589341966067568234,
  400614959179043878150251708468272891315197193724444112213460329440867888512414576697267737799628001560733267764307382035216011694706220,
  2364006916786372995880069768488584726701729260724645282350624551006720377134186940681799953417996231266622929576171585501084646068934799734524633841335668224221740286306859322529198290473063556414050540425792268559295517390742528050583165189351033122901376903281770355320849935284023155745788074351504649452707375205606731333954662291663212176714580085716242321544556308542075507696668500835650406184085357777442400701059184704304889849125040209124094067020533169538937826909332607243645666089324168787730534882076250882341096809259399742386720112892652408426300111500354900744433009607423237718553295803452326284595582117728407694070114889977947794582649135884814461305801796901250251962769945207363654077735762886595289833726856330972075966551692572366836320975070090568655026307812324834652230081172220811021,
  96195464603508575274268478880666145308387286845326310201857202076309406234675008203531233746354675918946996756378994848566691302353019608086122885569656742899366517091855140071864569841604841267646146903589758865511290506892854677582646562274589233967635051748435082607566880099766289246846997137256986995005853164516272801532650733243966359680092002890425439000158380118024932910507328306893146473631366,
  352664066570099182986729113729611130515350733147918494532695468983809213654613469791839849394305441338795598141768974829077816586031769175347880124592691312677703502333266334848263384079600570006858236730771651244060315485320066014794889034456585283315979411247713875678303876283101540272789483378111395200087901100419217651396713440590705612324947649965972563154966550628584332887266070225766008510949115301512,
  69016861093841338670478609454802432746142501272508200221553206579063841845716473930921097392316779597969069728065761923967577027521373497549385161356012519526796231632228717010396560380995977120228856026665854501664778441246405612640215371058154538208391747897230081498679585372479335110052467714550188523754893768092955026079624054563756375928438804082873863800,
  150957179449752925166446380437652092043995435351412488779457825173363449638401470650631181383892497114386173017398705235651384902498472356042239169048481871660289543085868661689999779039168380444710521332993991503939289473368210057353061536708204280661393260740925354186639330712897232259305602820314004206536789186955655485492265478642287876398422217594354844685910476386968671794414699129521091522358252765594951130277640370248456645174980845920864189608200857,
  28025724680042021607901287868678177861822954408060252580802897074110896383236956537039243950106993405282436633625265831257227175896704216193306680328773429965463512596415536531780438945451863856173421036095420727463702736253420982890406494357796434,
  154580151756546995370441093568155742253051325799846388510164812977524172429723105945431853769940023358887316396162030577080493673081292567159898538526571525229472714060474588621006756016708467107889433324808314388086909369589420790085120116551353462896368677586646277640947715797913349870823234052761543618437496967801932842920962528531715755097796850126152358547161306194343488088064369586747341433987194864900364325633425179417103266224015707356347160907687661210,
  91739143947132659220560064950112875487844430280865050988535055647471813773469518051296508197178195452576871837944555541118398442867180397452809621194837884976153825039877530704180610996199344894094405987036229927544477671758103760465010250048142264533893362589324365754627261427796953208793290697417413125956344827914035274394344014723781621067490440144338530839616375147631737492018837325101267588,
  300298052172976239283357933145701748964981550846677540718548538254903797771622893939108813146238994315073498928393983138563349845285179048317237282117633647518663775292394318742069205653458578002448008902271128047434759599503489033120750613535924893747683570360178392053759956298722950459560643325744690749003346503706308268348155674159237807958902700466379656619123448293526201680202679157283248081819230429769766008233251929611475014515030976604418016184193497632475389161162828752272265053490874354980075951403313996893134661402187738742112527030,
  225919144891052882513940938385931154713785775495644975079652135611944893745964046800046867174725939636986955954129239165772402666482814856802781671730166480253875079583544246556284743650724422946730135651456084472622753182083247753134036069544136767709149882055521081795418140275024623508716091173859551111005083316553430596471754389801317375426396163751152954173305711878675285574698016248673056789971245253207942899178816795000105968725881720078928560483648996217781902198543077445148410872941869899748753816234,
  6554610334865563441484097206986748981712942781516878341888979152668501904041740396318185730060491064308622898653224375063202049862610108153634823834684385835738090647801431795249023581184871191658154141049437191813687503073601998215836131527154103946268294737884123786034817072315366371751035660520674189618612066712107102497640611422395580563015992742937392963015230709621732156013842121626129945780777827596962217482235567554641647322753690810557070486836932121389467217948264470951942408298235160022441718298515908438754185609794507721019182580958845853187273618048979270900956311606887379428856014760039025061854683660121903388345135950763947401037002124871887673261561232569960360973448715899790680897315759088839701158793754681932738752589633418445569549864064329983546849498883152446106438631407640808704886265151094637740383482429701154484854240291165788596694756886712767174652239669570183866257969627289906391190334148801037602616,
  915483407259477320078409697588475834307906888819676241468030674420508111214113438218315742129899254894317686948182641075003938594605267328962274915078655584318193091194098912371531602508747628256409619459351869528666688033037356968375669569449828740161233440033689960244027859137170413085056108705075477239847623106600158259578599131692038091750151178411034471091923849348433032028888704020790790023854450614562066365442751295959010867290805677021344980894693870929665065908137890661629856722755036799332651452890485970967984579791355927186054205725429099450894123083891521243123373409338029563280270975544576882311457422927381560031389450425338951901342201367183706301975647525881568475877,
  49112049056618473244659560007036291803886853331846386958118371557488744049753940417547637133684404048170171399346101958347865387632544628697414901970482,
]
def cpl3WayChunk_15 : List Nat := [
  5652065862326789,
  6214512136584134518526457353,
  11933241017474420735057066530885450453793226130513643289069666436648041724171907200922514240944388326939486811209480336356557948185360731694,
  159816819632077752469810461079297721126292828241298121873696684063178944338458125043650529872609021473,
  228049051480503498396146441934220831695152246304193575500470469373535286658220570,
  20590050649431348418057026990899980765987089284052352521076987802207239444649559121926508744663104238169492991574395831442388176823227940147215866025303514794850936084694507160147133988521073937372669378468421,
  35526826712486371086766466970096023432868366610109722524952986504096013828126110964044320807073227919231957895150882455362437418057679745099785343914844362017925888178135943537736008094820735248092956745744489365364292793084341486785005608039005199215943747721825418753707011676,
  51497715951592772120583425406577803253943252630688278129011473800157915961053458409952246233171482916224238876492075811443109663830523226864830643027726831156,
  21084211865017700780090395638681580304370779426869608981582835509460213191321148540852744954535018739885560823372181331397005493066985410710749046809910799149927358550728554155394953698219228091120819962353771078,
  44667148410206639932457219408239590669733709848375280633370831817491074661806069723341022048484232116761787801211632502916350301923143550510,
  1618693278383672222211084476714622657945109096057050504473156435739592482437988103047411018523387092828347754586053359176471701580508909356480979282882494782827127563084417533299543963628420885936175489946476040091589568926705854946788139745365009485848121147002471362580343967289112908253792,
  9413667468892810329288577405471629453563220866924521679853156141840778422329633512300282844122939152917335588,
  3052395663667894418346940090020870108823844598442173963539901624543945091021232235820506005773212313255923209461617236936203669672775128319316261542260223524045468817103078033002269336718991559554501475249644573830499097158770503599395339403374807710473253192645010941214890135770059641391232703064907532060021833066535257297267337961320458131935060085622986049716686173819,
  19636202477866505067879702559375744596469010623981812020375240137297858662271079179693707503984405533744074919478617777800783887745032740654471359068799518715442892498899546832273009194919288789383539267,
  103289093623898734413586341352470257450641113964319777880557611130631420657747003175756627155598366492434371200963638784716575129413397640271233848370436289458862742402790201823398215846457789175691647299489953246549766910403497851386069222680057837023370646677632153688313892180888019881069900902095001558027966909592784820043367686502205429366462013884329360422561801637830810663187042112976017152112597581956745,
  130934481529365013038871217122024258248905572923341130396618481723311207602991221894223959646695725722907138940691322283719295399688101619055719839617046856914860538247121522675384986158399190704814348602604649435431234805494140294237193270599167493551441360292201385659444761850388263423223915104883016290580603657872208317305678469279806587935280277852967066083552913803788490833226884484033870957314810552741905247690153434370316570792171155,
  100868255492088607826791344510773383982887507691124881046222617524368211951930581402025966956817600656385766070816860902330666899056119888568514390859088388842446145026109095355995463186230638037063326135578534992162366954555681986400901201683639680596846892022167065180312048867492536513301836870196382395275257489948855944054101202117358553925048564102861333643848927323099700252731936279594102133231279148680,
  266718249418019794279784247544375252094700768565152007666217793384525512020764365263322315821027603202141075414383293863241552874830001805432677459355547042746316122301293416074572157307698337619281453012884649003944733023805913391341704229909374981730517035886405739272316550773083652165532498209771608677987824286580250242588442385526899810193271812886149258533765792717791492871283525449677221378162879749915193539374627060586350809452740509397436323107343403743197557073649224249072788227253381230882471511716435739530616194799281,
  15861998040875874527268872499554321969122157844061572264968084380803124029024052861465482825298311398222960080149195029323346935143056902861749133089382466224594052484219014714,
  96195464603508575273292457081823731835169223484375782678333050090439361313431574573359770579584076574576863735614090896893623131736603037990903028841063307293380898562770601378187953729985566472978144409969956413359197049297545594484173682482377689154160402839981140732376628416862966731584590162005277115321544232189504353374939465146325437826912538853610224145162080844561031199384324687141904746297990,
  49517169389219370190705533516040242055049894437729458121311897355940815950838603707287756788406009561945827619133458004342148002723169867654104097180588182552963215996603136649353354790279683672994332917702551041591838449075047300665680719948311045123783963457611716545156097029488478779186307105330930274214657894911594,
  195953622157557588128203149973059720845453154489859091969716089228916464472977825151462305715648271295731564212041763535208264752716145881964288100936695242000887235219673256479373107826290282081012218661412860964543229823665462590643298610103057006373886007653131121337968757881361615656321446317957052374708313782784305203732210211496135050889904420481050895518237024525796852717106059288260270135732232257689386767130728975550502963804105320454735647456071304883081886988808913764347773193892,
  298872398094381528346502097363237572889143039751638496987429976391306197108364333399451186314371306862782316721084396272144670265859354153756764779399381261508976554391352985648644367271353466205532326653228910949474583344541785472319177360394687196042058423872563414299440407889342459617235627420203749693419505914996132231524967693043973454929207737825952649705852774260058058674861282695060411619373031887643417486451753776681699832579743195311862458691980952090024361414151124263791812291998522877824797739254279979280921015788641610902368340478243980601225684782815691381979372604817496706504712741030012907991308324709664833944275,
  28025724680042021607901287868678177861822954408060252580802897074110896383236601795608002121630675071519760889096126827087197187647480536084594703309518885834820259147111225385432276428707277878355049370387578553174469589062635451774624956991552082,
  236893393273280667334938133408947798156545293542541519079315525330763676281402981837226346257184914844872139076803719598393550131311901332675717133495003751538896361306036665582477473629985171412753451059989716751321476937806699848180579877636128088838687134948158650150654033082066733301030043620949062796226455062079286323951458964197821051764270120450785892635211113855661348710815804412658121132133237247328643751238002984556394089807554277711802161429732394898723523299097428122720236990546819129262610535906556588,
  363038068851891973713052297808300996659717038850382864867442820523181554855481109472933285481055069385566634109204696768382955239871175294375112451477798850508567402991052876011620038806028272112014603094529723984243585657090623215751623419083702397609023215715725180892224168911415025045300924609538750442348796121146056928813488144380378891134803001466910572060699337214147554483813240166492665713282413159992233986292151820562986494092606153370606268621013448673299291175667759554707127943703408699740912172673207711497559289389516618420346644793667760574241569743310526,
  438886094938085682673083137576520752010423108691026403671532765697328619074747927708640652564589441136114024818004264997842756419631057016795310462099983481282496010693436234533208058532388963265828903080862979486161545605820356127287676706260044277730848768306633551070045916652108519537108186777837776417617639022763531161592612179827748452618370843809455036259955058783972999894195152435877368089217155181152679500190491816974156411895091949247711027522991938843761079371991032889695082589197564632543665869641784835633196616975659322933256272437492531162301790271354784314786907195608715497158,
  265452014231454505785114592487195015814498901597707544819320070309581713548720512640467449396172223130802973330841251240159435434637339804592639306867757353022498060816183760878179114036748723575638143987517957949968494889370250490802038679714750535428030693644181306389412028341423781397283874916976896441477995391917119283765347138045599171596379755692745545335950902989601536333198207208630778204239027032254798487890384835913493321330396528098509837872524548391315054819457438321920572648594852489290159539566694976817183150699128276214711406615357218082980632147900952789767149904715359098067371856201161367431861966,
]
def cpl3WayChunk_16 : List Nat := [
  6230199802256826063112900105,
  6230247081322751546360860169,
  11933241017474420735120095102275205585825759392480085304506682764800682818168166289156828982305481780434835693701215794564668233449307377198,
  193206679661912955530874619759855824015285938814507519827474479949771320792496170036529089922952945629729193019854658777124393,
  597573710605017596981779676569433667979728824722167520296344955892608005996699061819775640647018859974823600651021904152662723018940658497498261847393085472293342920359101416211117264286142015,
  8977572737946872231619756677020687824641759459849898579404019240637897136362344970903536820414944654882,
  1395539902710838025346888521752454726700670072439075094493974208977714613610939736868797429959671958240726612259839266399597190052922929834363503523083310563057329420862518135999155352207470552627497154842167081215881455169610185418854374873839515390749357705863765635560026,
  21590232949778125598634602969249175460996013851547072744280536765510782399810455822900220292386936838285845118877531886346425058113430649030346920931260028048119911791060699286441885658259333758642839934668606801479,
  15127180138469576384781628063402961847965103026780948805217193361750015916901934048397097456580537573167727254452066036858676011557786416783878422639964370178224461712952,
  44667148410206639862713774545720411870578698951522974889594379439975848460978607315813518196506281374096036685601234751506446648596590770734,
  42949299430123107877323525353093767416312313156760213325076400715751554376618014661149354955717429245717918141891699883111369861797379212772234076782872212821993968317096058661102806047086985210210231145707567124954685074495790045899420599761221004488575678037783911388012994584299289878818212499149412,
  9870945779861747483844099341519819533393513782065606657875138303319587205000052509306388933216581620187588834889254,
  2242546161947535617984634373914736951788501269694423404357090895441965193304714349607050902633876446375027082446883299499216338017366238571592665322664215001171807481344001800503259280551172419734477019337266408669634072455526140340306175113860028727774135005344872767348122647483902796427631270613913288798587883905118725992006815342,
  159816819632077752469963421460875419338444892166985209880472978826630964131006547758808385903859349025,
  9824083659352659224702573895503020593091823541809513012242984220264906214094407813638380331805237374132395591733036057343882256638797314955418342727578631136836916661047550448012187881039038772481636931,
  1471600190503834041975202758015601402517385501924308878041996689535549775406630640049264859555066414259038490204084694187773342550695504527636845802284829820639899655137469022180612968161565523750712903624069748043473357956910008458677831874927370670493276087262514622447483719069726012654160974254099664485,
  23182336108079664975770095921110635511006777215087256123444773075988253253097503748126888840078569567886237316864601921160160405774094611535819589558205442822697627072267544850121274392905174550970478009091430073507710504522,
  33881022746435520332756700155906624996781564204888243604621521224119217049921034900748941285728984238337027062910604766297693435340725264345765888180191250601648034609703374273750697869501948497526144961797081210814036265430044187338166850692559644492518492867232401460826,
  147419120556399340983761642154062828481126070410230573985545670726813356074704384140076972981953373859890467809235164300620134121989468507868711681021970071123491457542181857500142515378752070859298542990993566840874961010071971191123947288244105892088239952162372237414929365257947312123938176882983877042553663053429526119297615194991142451185157390413992770848747878799138379238282128462641103086107841723873928985166163189768149208600077603250251885060760,
  100868255492088607825767911477030401432794403683095922051648707682537378467163538203178448838765345288319880433234178013724842163464640761792710784871231724724978127961993566236090428831285986823631460531451578118197067671880756683544011664744786155727360571210870347107232831788767835903465764721742500287340669113960613741951715639972758584430986407683985051541471471074207091547044924450323743700684181093000,
  18287638647357472281760076465852970369499682797759967442219759306537003665971396017244864621355946856036979661598515048909889343256518283407919899150044160713034287980098075014996704074692300352,
  205472265307483105529118746186151069845241886922358487221237017979300310651217195986019738678091601722193020675205904240694541421344085384326585359727796150076322333557704104586115135912060158823379468195109652098756881755579836101446387483387423103515503894360889618688081928264206637498442916894298134150862144833096835613308706054729771307121932417610338423818930906229161960634692203224246801017845561171838906418730871266266844197440748753063636239262992573400948303159369907441490736048803679910,
  456440295982387651015511783708884443927911666478855323970379223431922872332018293949229716249647957142090835611076120206771101589683502397766995783983757552823638671746372643506505024866065947461799654123441420284684418774085572010839045518245828288220052501362974520548621871272649092691681291471662745209397055202181242412429329150443563143724429823498192554271384875061511444434629032455480759442429125656861539394606458801549606544,
  195953622157557588129404571046040025204652060144476790964040849096782906776452693866791884522997728014110156275762142464698399494680066628635446114411309605919262618042175638945002884915972628200871009840486714991031366143134707704213200018630767856169975949669773706015852832295229628529590600807000307056218877602781191958208257682656672129159588947790194900750511945798345397975871532197554298430385297519351378689462179418940043166059148220069057180711987169527223379494679569625416982346404,
  343387513225567704384880256798952805284821608088416917089007858975952953526445926354116288664045253153773480168758921057854729654593175875646031380932446302376807095934226699052075824813197177190008724993852237572158490149593820791921137149613204358004390652065282583682690785873799147432959670769136929290929121691406809363428060399627651941288939130097818500274587616642173232861895259650993950340,
  606713219824142927530079491299724737201147845365434771830010118182831914015897276370065790930173985882991975944593228457840463527630895312613534090925911265498147303640691634482690046561561655872028847354546320825506699815895216967385652036786907612249780898468681328160001017218201995527240419668297558209485568419125767142007539851711527741153953656226676352287094815157600373284351917323430843911572512667356690622826852866027271626812918960172792477454784825519937180,
  314885330355330733085248362124286106655422542108659963942402140293659563606939748973059422866521848141910462220454265235586931248103721895897703155903655065780129196030374130026447377583986947162669342210238619967231152200272611332506260936019177247335764294241120014490910839143874077431858605478254365516404105511699281060417090700104520027946315632406857111743329665756802454008262180149520686464290348019720001605779916683011401766412169286393470517813938433908234758515670111526949297488108201249869434176530046715974843231708471886500480630917086904,
  185988749947233342588012712706600821997069516611356495109164170642685238130892077598294166105904487917265613636928605887044218152852947945831516052879204473661850754422265031317417517127642069055265667941446741331651448299735727998981447935234219128534428685353735344418063957380186904661355820198326209612338463858638292890127203509323769374780268579472640596277327045027960857519736208982062136279828397732283959622985804212767755537109893456963328152196309775356012303805967826960564032137760291167919663830738156254184091393105885492664820483204294643093979954373882547903,
]
def cpl3WayChunk_17 : List Nat := [
  5653167524588037,
  7082056156744247029546278482991610781472074848033734809902219758484327960,
  8165054839943761391277582039966262368254101111096950789400597605561321994502891330651925022,
  109351105431497476026247609009980295903373578246032913,
  9413667468892810329288577407197258216755033913815904866251435797899364403792206037668916008777702601057635876,
  10350436668751118673189551827052025958864742850014058290951735686454240063407254122600647930274558777330847121421873722920,
  22108399224386509330528882723107471164710816884168498696956236342819960970874864461508990056104930963495492144594343142612471152058438851828661267287188410217067803950424543901115307516942455705795107279043366842546760,
  36188065993312813106196017182562081843838178385415411523124415484768774159052961938842758381051449176381368112537853965864,
  22108398540572800613184066697226176749235894408309227107472203327167752507302764652373208210237767407745689508363500709986582292340054637296175645783811683914910061347755846198837473313194929620926667223583874419265096,
  39672397287488294515179787099264185342110077449293981013051517194845850565502061005508165966398942513833990984296593353314857,
  30814611115652225043721498938133991263169152777624494578346271022248622907533637332188602009830811227409715265070319063926806084506028963824903355402060895042940853937441531063386004965983609460873214884633357847639814736904731275355460676329484705383270321750,
  280965555154608872514393127943252248354849824771801818603485652636606614544548143404334505807519493486198324120784422,
  65819607824174250288062531203256677939681089577398586249564468946958631403777579291650074677885067294906779323128889700793775140435588947558399062881056997179435632465348738966855827985424306125926546819082849114108245122717404357959289354685038123146432278537703280009544369138295156779119645793559298606707080807851250883290730400656075514058980294562422,
  159816819632077752469963421637554958794568864002670754969302661007225882975654870787913354339200023073,
  25368238831678995097459897114098292855105199553014467215330064412949227580783097865520530249359820533210148703515744454722114781696430895642924991763713833349241742599337155205866715039420338823188745280277477188211634798178875338340794151106038966274531605429209803687797398905418730263882039961002195773174850189717531243,
  1006584651317786643396197791979687922201682069596255434722785888109217301785446916464971100565657424238541636564455632432147610125584406798708414677861400477664689312793270827595907288084129371728787266558109064320352695233210929642417393152051483456404185218592159980098222491190309585552399923986209789591852452019434465097975882321168346711251960818955840576153026539926506162397143712106819653984004089379843293475197348181084675515063417537258673073767599905468410663330892279457257306786332333628097971465721732966272952275282738582705396633600328483924772724962184483975436737674003551864998220096538991331018795296312924858544452368124438696544923286808206708194185929441873026252761332403803881,
  35526826712486371086766466970096023432868366610109722527601743313481407523472783368650300375165756273465993748596742471880170126980759018873334151839664625511969908427886786957407932732480916466111021239280638854173068701096990820220508954038924567921568741782259080475123387996,
  23182336496256977873891686765426280993532545501887383544393881903799671167149019336360002251659888419089510327146182808664168203783101765145220444270980403738396432255142443331624833472412614434065979364048733409954032851530,
  13758090188702750660741721145138087887690099071128616938793149862554843929268778899310708371555361701393132099310131203184868887299211696887850801861509342772,
  119084217230342813343680152145703044633486968515240375450369902599600475897609687260339600960041838216014398964987258513822366908272239632192622138217747316095068707298365087948779480151388877435150978183252748543392621173200535053369415245873835261830819388334342451936494082739472765971129292372708966130055465629378397869599937600983375402566624339594619245880014191493687783541310840136225393530512065325930256435435978816851599,
  23182336108079664975730904854625076272649617579467794851194348278967157777469909995277655451572875186976554878656987009708539778320623304456053713458206929167632340808504974976823423105726462717255946441669989395144059501130,
  205472265307483105529118746186151069845241886919798139460592333863992183747508576561855868180578854332440601823808937446403989801852841887767677239271450148536725230050030372689142481385982509791409388850777115972487774073453221976686440197515279342444139651033779133553344980947409257357821621947747488624548871790136458545592325845045656422161631571728886189468580300922329503440020021598624785010148219357883320594705336877415289085038616304416004024729649875240821228590663672519843832163338292902,
  25368238831678995097459897114096309517120810587303081916865547258474840032601905078153639749454778478080578211211367883431986622285499699954455902758497351028901290192144537379244852889613529961392500521186417219153670022512736256122816159667303500508418932669348026504829660974560535840164695191282424687371853840911448683,
  346220082141773198810693770181632080407216246691714127675346726654013269451380002249734709071533744661926167728449923387098226907136513775336576639513807823145768563152962845276672907052217174518398263036658147050029050230321274780496308796813467729881696472438176000175091343641556829252981972147611865697280977503165316465870017623274487365962982927738881546561992925052899355637492365515903063553808381356272555920822802012539454274681245758521233526283306652436995100226855356046387316059187862136326280408446654082234106828641725851205490776690025502994850320060,
  160762920116469485206570109464014303364380236729361892759724548546950763980795551945332507013303184154437550676865554801563183488102423348493825864479858296768328698607922695209813253221165907884888178563566958503532602659327253797896165955504233324387746159256157790640186412388588538251110000800839268,
  270884984524713502689315762185418735496761087893500826073802980684995759201479011499541349230045438161114433708018100894690414415656935813851475907087172691191763839790038916009533963372975239258324394546890052045126788552532332819825313377848222545984899368012083117551633680854735060449379076770448759362753917454053091124688619098003094395852923961372393695406460538,
  937455009033704775752961731511220946289063982619755863364576623648037469241391410777406458967511468725979829623744104345470901146359931044042905696365761049274779839459118516144486217281711790995508976045544001291118856790223014538590273830280405734732269717642519505850212802698762393899407995074179477423883389863496766114080685922331181698329563818704915258713784137195427617280300013540241843543053515351097552714475091210778075463798113425726513856112232501058559708708768227113949721251553456713661121321775427227833554892264352244875315594879492250708866774199220589206387519066742348391004122751600675861734676596809906597155324971762555303926948080513878334204791792944554202892352230,
  5219423621137714255941322643899499279906622083394029041349943983521507338831396337074959485247919124798039473790040167379747318512514995146502941279377298266876400863972799659904102890120988821232680668283230991939935225231082999334156555744687908037647629837717617848162221129421638573597232928155683159061449919779109713565301973113840563144207168346774944813338892129237247203661133849660280843986652502414743433311038770434242334284688752384997123021594553895984603994263198,
]
def cpl3WayChunk_18 : List Nat := [
  6202412238057389119975198217,
  6215723427050264193529820681,
  24109563909122712208066832196192377091828093221881165171931668,
  13758090419075498910241491376849131654480241210467808974681013196204052724552322034242902804381892107462533369599295148323440089648263892389556730009413614132,
  11380425660410812417910817875082997450761461808566458678924962107030968487040830594550826841527933249331807892295731118656093099658796,
  167580081462525561373944364621758903708229191248888683435626834246113389844634321822740068370084085767354915,
  6441092660070304096177333816868196578582181571476711283897876,
  63938778180291210957384074134891323761864616792650285031145096390503964977007265795984999511498850168556477539865875713418023272487474576976163395601404082589462846266577126761218025680473689664,
  40959642507266509890136040710361949608947054363367970190712049733682713772681866206691341676003535998841574718401082424722422317197557560593685254132112708780549375652884917852835854392617973067723248479811931792068803318419581852038651484781060302749863662138369481508072179313214371369304723042,
  38146639715197039665845488506506657655954821515839910304076905243155437358941352888559347440227959847563847149430509282830462134351103586711298577183592285949244063869211724934169674162211581218308405994092281496795740574355502126724558971293072715555104596871986958109867324966919210591,
  37252577846872109048299261456944026054637505440678372145427502109229805841665330209263456215127529898859851132252698674138988970021458079354514307281047074950396533584041610057234747016429932335755270797796707414494447609146645698816778311175090535476789463677905724672453997640027742,
  8521034276919597937659396187217425254037935935567873491985703542223869708920390805998299713382491577742650482162308986808849036053385569372176950728086646398771564742575012805801030205,
  1534412350055954192286234945608851880678398961257415291734970597536448987719747235245652583558564264840242814702817869671142809305804926168856049819551641587646099362740002689618752645466738542187045670497319847831036612036189665137273754078634200206273830983600757974051708967825968734,
  141945850302318767850418820619711154402303833424055627938023126161960159464263561015836,
  946293089586892323623029875681147111435501257324722743773201439453153259502672295520783661407135201707216228466263578857354660305029342293520192525285922886040005244707022385561109839302611804918611979456475543255723799189061991749041758928778321105221522045526,
  83436265365101152582671653163054237829749877172390104781926839930989715539276138795351878979844672894348372775228737302548440619084572057929249715447088572869584393600256737065464672173303530885668959111748943996490910877249017380142051550393409244633747366309111281529397064685823390711922661559638384072307777177643816393217462740529251496613961993981132669183400733954675460250702464,
  222752135815905785503786860144034474669952798147040937023138321826109779769441391851448964618185367140463975239596691730764426131635597363645999,
  11380425660410812417910817872996840285126144064650943540824760431197493089363973631483879493233200541977931486559757906584108075595308,
  33881022179113741957384497485604405706275172783752910584410424660928828918897310369167910940376055157783296366049948453412457948441418382036650231240420981223806988849572364674522253718855829412450007762361864886099073508028697999615294777623691151892631332990802568679002,
  87489265391476306170841810019812108221868413464269882346032312465189231704995941239114595850109450363969017109509337558171240067457356849637378585827742790760147697772215707513613113488638914389301676096592990083833746652477677804725925292471668130821709450020096305816037072652000616430124220619624244863730071037420376085763554500373973470506204644032480758984231818120960076202513506766466,
  37252577846872109048677234869635407867143380386562412409102525596677080375332997293565857366189808050205877860928577834194221271068976368974125231599428174360839356145170332770676575042838796254027920325759192416205491451334361207624469161356115165768486596846000908628633329517727326,
  215453286067059404863301218400889544214044356818814253883030067073769468065227553176924578833318652760493236498002280391800510010467645535307879928846300110952045194824940648072890266561787996187036891323592465157967340186845285687425960716549781551782706178722395988744832266741910609443235165055481270631974957786214127155903018665294594228524554986957188565008206057619932581399122434167799582566801179261411860775913743321572614167633453796914528398726270343675668172456514179268779648280510038061092520,
  42597912225920333731378340287895595427111338569186186685175303878761146985033614459813612171655923246475254712678179504174527530677804,
  26727413826028844459439552181890657293150858314571621495058915208922287352787591739280702706938433715362320794197203471266934573791008506855578139600294957957096346995458731820987960552316847155549756878483193110874836264468309027300173680208,
  182496031893005211025665653844419606817376943761351603986430996310819372975246817945933254170835270821798186946699693220439402299331164767601725305928147417910673472564655006491685307746488102331799433389966458077243112048969631755819436025853734066926356875209698264903584586049943373003640253845625883799164168908874579321194840229700103454326546342770024453691956809053351983618357459905487159219088264493923992771761934997155356642086566262822882140708351235143770346821834419101345,
  87489265391476306170527511387102760486566812413327314629590857603963395051675377869574069184886081805276120868443341104853543757102660153918037449777541449335110891776489362940765184365047427599269104444539699931530283534692239417734574096192023623710588962804530069092799928328912491714671538066773842935761428670686708124547896914887372158262916604778644183988142824177240090950676248541826,
  982992823552526018939937600581110014976001554639493124183374297718364537347248797511492376215285316315951858858568665813164485400845343947159668130436005760298007334109704659206676895755307820405483473562510860996491813201680839185661069404613200536915412523647294660776280036575890557211907621935287745041404484202769697490512359565868668597904828222725330814764633396835805665821565096685872253739471351725776229496656807661419468048545238151426066584017418365324771082513440589435001597375519250699426720868399073292337424337475265170446219572892887092038363273965987888678237698340153919357272164553159567731282279533240618358010444571931349893701408940712645809130816260535448874886064624384744,
  5650551496997178220907510404107701180975441312760390961711218183229862799091418853292533269675245233751749890757914616945693957979055562877074486872876923969034153831635467893722470375595770860819832587862490395625091913068942355881677257214668508458565179803857669658955448261083719020746899867902808960150880924622648226834495853962311081015526464403359763981532365692125103071877407852141129968154894105442854949096226843999068731176096657490004949654,
]
def cpl3WayChunk_19 : List Nat := [
  6516388278130792405880825609992715,
  6753975064033743886482074766665053467960649879220618377352852814358,
  21413594372463784239417023688105580962418109967,
  6142704639501861663987478080451463190157814368045760018,
  6441092660070304096177333816868196578582181571476711277596180,
  148841011926604204317520765085588599870395746237584585212611573586828041943727571292601885214,
  16632510457709461008344147981782016694978376833896588725310502292392815130343838988887786964693029272927542171235941213044397357640735466164114676894354634635450827076190605632617020,
  23613814871438956295873058227600935730040836948194090262862408715798,
  42949298101699487874559289023908491673151266476122932710696078261546085276903116899886041803802770528491287337851364020075571577228120514299595973351831362220221144717847844035944848702190645461684445956731754661572014705830468052265354744294550578631322773449275089157715015450800584308180573169389156,
  57089409436090902170225045238571427385014683708133487249953186207604103800433688168798813646426776217225270795573434396161723197469107526272809567939934789767711351325955014633938493612683992806891701038727960625860262391607185453640512996151389599039821807936818649183389264673801257176385864149991957297846735972237696838262970794380912,
  8977572888272104577339723021695383278613122858060411020580690721252366350593176089442600539245744492066,
  51497715951592772200992142793938086714552461119294157050995929574265317280714787827270431155090257659214085645240738207076571296702183116288181837717397584436,
  4652267382485835388777892460824463092088668561945161788034452617228254418165839484215595552709443865089121619687135203374527913701286303170269521067130089590459379575724259237238276570213051011649921004309204870417423462828774604756633543940825754698119394876774443047881018677574086227678353050796796544416024114699204796346757283422510094123055188307985082644924604633637023540856864068614786,
  21084212218062910209384141826079859447951345852032878656019248856659102480944794338133357039680404529366159284681190651332792945235263071990039627367583968071871416230527655649192298307878708592273139074147028550,
  840477100882435056326462575243449669879948211570239940980188321842406348862894823100318985182553179053869233131613806315622614833164531849902971783171355189914213607866442133308302188601334674550191276637601183857139196921314898024705683114202705,
  87489265391476306170527511387102760486567807204825940717685731492483743795797750643342864002344667636035143263822046547675486989261266893694205860529347643921957829624586037001517768199045669385494415600151853095549021869417721257582497077080671302442840837244893031128722002670311091135144382162855367524806102148428168991677093970063034744207119386104625943403497014995354193770403157676674,
  222752135815905785503786860390289811620250201201956190522408370853571606677718495564445513114121548650649891529476290531322410906821765146611247,
  15861998306477570059496520467864929490866861275752809842049263976097889448031808217556074238464624312917724995990935721418799229586249302042001550190294599689303851086812024378,
  19175978982291508855318853940258244258168499389343955620693026334611345156049379826241621691604765555213950232929020407397693603297134303496053422696820396070412274177887889063683077418804957399758402,
  105768031870872304039512413544938630212792622007278167352426928469001199511808797598761623160890635113407554596240890976380756026314621675927163782732254349107409604815156951156557746357066086609490526164092256209365014077417825487959427864753968722920206432136533630124069790557895076925653699900652669958896601611200016734725688791749812874602464433459357042958166226377667749778599363078240872705593975686736907914,
  21084211865017700780090395638681580304370779426869608981582835509460213191321148540852745256650702865358056553233624181734640400257162701890051030842291736715841788359604317408458242958921408677495433216729812550,
  69016861093841338670055456718986074327279038184710299975223312590526093882847478982859995664078642127912235254754142520800480788824296171278072006788211254651439193903628301550996084195167222554949586859614311697219229558179368192332025268462550102110934607699987457894218799337464338759636260171480568207930846451297441128747226625085590516578117438558337775224,
  1506432118797415613522301424101138527411547495569114665128219699951149880013321965334399160241015681579340552068050006598815758970753183650093041829299452164736986900269791833735243272548656262642915932786145961225791388437100258722123773365375044702818223550702542295963382406300123954155870608792911514020409477025332717966705161051388695245083112931944328807852677739498944787004085817997846792642264861448136998016232270540082746362918699638723586130832901766931130361999639254789020555828433353355771861927837825407203410910689695156394925940564208543181419560237189022187764763193969403248137364487068029777814554369502227519115005566770279489161902609180351274412464821873687617241542808301705572176782468053051516789908283564344505626509347655418,
  13758090188702750660759165432564842538651903233070255711579601764280871110565223488143102765629652345726471364159221179174078535064770611510036666183631912500,
  191360959138239832156448388645566133638137846179118509833321286238722674313474983500182505865189111169837975710452476001307213072316716914307915497753754953004889821130408582279934178224669636428907420377745539759020138726360556863484505243693033504194307615600783697351832958114099632527081660244004777346595552944026026334956017961041119464481842442519056997106367921913548614651932855030358191276460915904398819064445314799586395872349948384664495019520503580923400448107767028082182873763,
  185347027745670345990788722250442483982083833865912745239819780284401962375807603891661893049393365503776922063896556637991208877197441473930176890552413926183192260642478358205199356467548532379578602700629494347620832052140897828567910519922826926135780260567928586063797065481553650008072927438041771898663077594271338,
  1849615346136295023251264396753555553943424117950986272545450242938925760957497429092025648277388560165826815892752620528650680059242441562548940534999268683398275528384439288793298956020147539001322595619610319434123781325542677726253185730867584659391662350927842323843472623432601162452856822848854327559507436549219018123491871174520232900173852666534943553020222547157488739778089008871554303959951809431698896427781242412253174017134195410997807712510891250708427992653951531830595379416876396737970475012327297413628522176808836614002593492645141862040789221424966192360339153751347025398402381139121455819,
  5018697899037130679384964086249444275878276500400324310745519603242803795854082385556911977953160816092070720236075424610161695308235219383407687552602393283004781416099387220095513817948581146328586111471361870806166572362043570515834695923967697391678992428028100699815404316236317168839509033431419880023299495361975376925386042225972610189478530532056556251714210585501788017272957500250933876055809173382420373151748233197250154519185,
]
def cpl3WayChunk_20 : List Nat := [
  5787715443022674438,
  5998734899067542768664362610544541237054838482216465,
  9413667311265379497117057168954512197946990318099831975770699215403728943244690638130712550514143710944014884,
  5858139647962438262927511291934455221751410331152,
  11380425469850941405350748568425608114045356767151802420491447049441106192622656937496114465833220095136545763059307425967448970497580,
  30814610678531171590981739575103841815136584596308680160596097938081827982174528875390431660463034580729500898091485826310079671354244406013802038543207718575846072376335435153449356221338814249180768029528013496525687823061624853722653319907548708393523521110,
  16632510457709461008344147981782016694978376833896588725310502292392815130343838988887786964693029272927542171235941213044397359156767831829002424968050554593517140483968002300055100,
  29934066595457882646999722327324736534801707793725489409490855685756607719223087099415042474064416,
  233572543565299224940195258814268527695390585331025328947824219891697432578543719951393088048947187271519493753127781034177987385676360660909361729073,
  205472265307483105531203516095254671347336294282093896361430162974709967267107817217863130178436700208978496762129847693874274389954359319193121614777864331811591849216483630293418423303893670314272478743729989935252745636761183382436620941830884999550782213966221945505775534751692087008956095825513606112241209786745483334311256101454276861809668366113373823163430766239245599240723664019288064215546927156948092015778631768149178149140383640639199392000308655432853830968250703252258443090145054374,
  10853219662104427736197297930796620798837148484044457694500227700869393447301292566205193914605248184968808641767000223865900586,
  45739159972051599290836192674037340845807318884736287368571731781110860453689415396701206577647853687564070708440711682986342709169298995935791,
  4132043491798707347564605339606614268966805314016321116130161621196718629325985258496341459197370817947644656420123257744705748085755117644763530886047399795354965924087284212296712633450336059981396811754810079280118862169479325491602089873333762691238208898857958082722968631349834669633438944555333933209361520776785422578887082265550828917226756249889769851901459526321977981,
  25489248536650482273321064172038485461803840065025303162895473741397930241242995027058979627645501569586807464841193135683348115260183573424577984862208990174401155296768216336951051724173175852424764851636669989487183251961347396603470,
  1238493159817184246005817540285398165408604680893939158443178635905024527329982168644839260652075997197317194159549776449982194217795614184876426987590315112341892940532165007874561424180579969087828173575170849033610289136868057170558125695855640735649505253974,
  215453286067059404863301218400871034516884266479998296990313111565879293219064635384110637475459693147573502405351848988046476631456725403839779856646568177061861626967053094740947847939569998656968750782782063283104509621138321740549264020024487794317850791932474106401030000215218311542464076370808142056246599496707201766370732999795618482240721805847731974350030300773281030296384445960456831361407992079612488066853652317383387993363372128989052785577919825670485910073821897416044446964905582075269800,
  87489266856442899217120336635360753860954065910670487186054870228807345920894698750024634045841930928076674727325523359857518431993916770806722441866500432114860698447475973735925443450191360994381299326209364902815375822651788328847939817991363427212627982017516570849923786077472329072972950066271065933907513835060355974643159463042315276252382527400669841189835764217272467545828176694914,
  9413667468892810329288577405471629453563220866924521679853156141840778422329633512300282844122939152923637284,
  169962674279702092545837689574160533568941058288750959249410092240919085603394108700471454058247261510476499680110300306063591652371072064499560069088341529158130338956144942314833716601855790642095463336281031637423904800203711566904465917810282280112403564186774560323828248387832026465574416374503241442174281824653909975076039667402666545232757650497712205396691429076746862235236117976521547810729321977822064539001365081113302494801541916357113717807303361554564241886878,
  937455009033704775745034913965891733774583499907333819044010733238928423606171097032989434530835123623314545089900774038161786233721084684487440067324675426649205617780755606985053712846796312418775809172725173346687947807457540688229472541229363046813333796823898054597504396959864382708585390209832109788610912017723938308420747027358809573708428161207507072809252265031299940432317594971127688467408982365378951622427167965124810649546649128877493186483703035743800443296906915110551125635469726892028572295574875720468133665858900488873474960153737206126036913083351380061640769612562749813755052863966388196450343566554871375626299001343561579660433766788921250653503846208778008251076326,
  69016861093841338670755718017093169121484535728927204370562842436804506469168221899114186040990160715257524297551242326011973707068505073420322796227063143739134255831173404800609313194973612141753715522128738519116814435347694582819301019164949818383998509051076269506578056031271830427557177784343072325936790346240556066692889653527934882288425205131954359928,
  5022921081442694962318092328874698646114088553675523661417204959145810385997894666682927164441747193929489247941192387627245833883859742375257997844301590872812646853919896320644818701454961463304372283543128009520888450410019935267774602602318506932220085445315367231393494838648444422463033488267895026813015453879815221479625223787815872301440967581844023680824914901207486641222951013466132190422617427797941820858765322790699355379071365578268854493169737300567815302021913044455730840683283427286294253110895178571858571901233941899755974559109179540141633091507914726537340429971056049969172625498641481361253458323105989560787622257419717575562875115044112271198149882774906720908273673466120530081984124301592912948230380728686921431125752,
  363038068851891973716735767402960274975105104088668458911679494815649831663169865625836340144870858513336861261287716992417125521210911762881142773246813617599350002257134300991851027089925065742651597073440308180385421271120988536797175644601284890613925476160392536099194839025148810693329968797845636899514426685682463640736537982492000253002350298965095392318584420338863211847343724264835592091748165906142775236281461578055009956585527502241349885891611314758474962883211640826205786482839547561194444343816991471711779191768837077732492903115283588401478540335123134,
  17440451285703155786138002476699248470468449837508935770872583379410351263086975611779482746476040106873297007368662657904509474707303299721054390975042612358996664245069250545565384174142,
  134076909086069773350443750492690579573460098397445073160270342089406322939862502301754567689349163029143779925942015638177144416168938412134997274242787442647313103624110967425012438960883816664706467573177280541058861734952956656440481766670687940452229785330667458088854562650626996401201597135005814956301309531278177344741925241534339035056175619968767251870812819928764188805926339288936251719245010869312113559207645985008133545219115191956,
  1188365404888536074837907893371767881525951143521747133819783649267557828715316062072914393070943701727367702131929548359631345865567970980766972062102647562362329699678189651528691320757970010644198655104801642282358794460906241039363064131825603056929484068635552110676797238365951043369896964809369573978767565686597352556103270972828343251917543513117926275411827779993367326890725215579360182194412246527786673321094299303486822976873056242406342481277367786985298976769496995330452395229868435501061182594793291239790461344047904725950326281192534954174192533419760572855736230641023191025596200799345610248603045063623098888673326999367335153761558207936337253672715303620413312309597006667476777494128136651677896432,
  886712364163288915968067125607987351228498827953278893136251442806997216508613144662312693243361218063823047671028590748590651372048270562593798946135937840209604535590299001587687801136303969344967652752509926460443192467820149449283862320077999552921799669875546184386577591015940111496293181136849456179717117020292457590334553289609381003175200328375930099683179901158879901585070524448413601048031066834793018454593133622173540763749446194642777316963551563766289180751251262753206858710844006908017075512050454188,
  1361737630140033964902759670084850592452699028846588090912566915967480756981793693335741763501436426872080642010559614959816833010624630818887155638536243520983807014481643915493586889522886288779497717036229169718248805542899807594138993646273848242365441634677047195340378,
]
def cpl3WayChunk_21 : List Nat := [
  5657572018798085,
  6220566219648686236288169481,
  114662944728937897421698612865249098757050188117156839832083,
  211374990630329966255152220092968297189384374717783063743956560642984028654928410,
  22992671879885399063174087711517693607166496831045645842,
  22108398910767534135715185899423514700495030428141227769614039889120175043059168667902522991239919859784649838093864168411934695343011210975027792306591726687998705549251327914947023635004100016136668889976105092517448,
  32311460665811292607674119458774953562045262130501661857996391926697567862413157677882601007925952982185032212871527551600005056344224279799222236821326107686470907415279752502140882768451217832083293534751824369756180662146257668895041194841494149649046748141719128,
  20107471337335301189474822589260228731253292415680727608923810781841425858349634500681134706896158646824023079443780502707443967770895899422677713757741143629928620808352971162840546587262175630594368617028,
  244918563441527200090890183706430435696721878404065215326793729197156527063479059691751960360908058402912177677774864937560047729115587438499700308790218291,
  41721999493822080844196740704477537863250845055931130704557436866424109804391180751833581988620266748852895834989507713047175455834317535790,
  16632510457709461008344147981782016694978376833896588725310502292392815130343838988887786964693029272927542171235941213044397357640735466164114676894354634635450827754628403467901500,
  12453505547470738811617351926273157357227144509252177749853144041523646073333407215271608181814581500054448478935531388323076481772706338917555921383159352700414890826426821927323179045122735090563898518309249113011378161122418888269,
  327479851937835412348373322414754530139651259200913104815886599259203287417495688763787646202917322384375456948264235555237285707043115452294557104879987094114270803450792884959479698626704032336858356379581632992223533574366685789394459340618682412330258993416135590379526054401274482308505963145261780190841481629273915484934295564954619828496476002297063928109384344074422822198449776902786,
  1215156928131429821297239311630839617400577951399823438072405359417113659588505239367721680185067084776905096091779803645432717216333930654518751590594029747817000401796196506897405063597260578413525686873569820898005498169060853004861701703257433847978386801435277470135753913948,
  115341738536745948672577402235382722703594213223897657520800832698004057438852489487645838465428069358300018622113965336315164317778803028854989632614028290097877453542071535099829595290304119343929923789977877902717377706742570969821235640837647725448186865238,
  11267699651119162838766656886558837128468617491117597212488122794705457049112297131979428770889340707474406635274281088094859379895994176571505201232243777960004296299745960930795308496214135631966827438716817980412214704977658876598280989026598764438579579526394688321463343867654232417331747729327186252181442517415032310805660190254899263836180387456378111097641368694343466974349483959940075647086737354750980462223410566155124558013640121574805416341996753447971699088029,
  62770470548908825894006705864676630521475330664588722546851838621478694087470376338920911996582644846630590333273218773233553294011534342041764565601235741005173676896439085253094562870653966165831288246040776643194826546008488675805733146366156249723395232280638149681830465502141931252264763325507153809310615394862134309187703078852438115930148468,
  9413667468892810329288577405471629651444925100389105470538271239585482792854359159113670176006427799128652324,
  13120737255766630802861901421678626907053088256004921854775571692042201928395059403517914168254755237360749190199117895979935524572933777621008803434034,
  72369424138335775537292070584567541873800944743570787506819760222923489419300678122191630772440538283907360931665312345913855478912619212428835707970245019560458269557095404963964631334246442221062588274736488920193709352060884533335661978702527285297229508405921282149065805650585566337403850458660007077267807385363555982456585157321794226410322170824327591818694266,
  72369424138335775538026347775491486904729768536495572250067303071014722175414537446085556742117298762161873797829091473240331341863064775866788396376588963009406441442428484112203711192732650325151544007331664121421432813359144194874331385471906420761819620626741350374131704721721805062833050585679678543653575904688056137042295922925909010934460613210620671726456442,
  1736797984991996856289725525595740367161108742853783473230946484350209018608943767159427351977733457007195966847431370302257518184783841349018093373339747793726020779700332890888000588983769946232020773249360218933620709315659232652437605048805126428816863356681465278793525689293247005194453133076756525022243698516569214775241937977480149022090067231020266808119063843335058558570152187352849636464468648107756580650541147472232636687883878944349928104584669716498609984328903545112533387011031633765799726015227326245836704915393134126364825427531470654419637403182863255275157146322467163732739929303022183165977149876496421224758009855316788546381762415165854067653012178612795283957699089499709746648001841625226153218584805257066813355603723231067356831253875658496,
  169962674279702092546520104154688881080315911430768710196524029545141595346211469794995766596168852241650662498175925884057680396714965694271348360406670529609080950362406558012154698383174437418489349419587999762336831278145549428458921415562301365474771856625610766580887682584936323461205064680053052711803715207943343896981541281019168149613937315702504160653854870945639648376314254928454975231904766219682636058567365054111028778324316663719232032898057332061251008728734,
  18287638647357472281605442085007391164169925256587891320042572398567351098881494487598786246754022376030958847200142812670331044161309464735183220436904751932921242537854980920745000316054399552,
  140589829021834698660714906116623517166820496135447504006208673210771981859790300216889455475413254414641563988472703766121625375991175442812670891817740674660818532272157989551223354557193135458158211420121782643994257971515522836709063228068638945022841460277024843555843671954661523430379227721654865112712350369300099777947103411037506241439722901927066753903497489095227888811465487121154649856072198459269732125957460847082437903636610951054102166,
  2201653008150284174718027718820222398919732552696620377107173717586994522376160082110948817262422508808433012642126144376662230183309688916918480621032107830254119156214277560384197431125737313566776495823443186058938053800484657334706899886346452983935714609252075064294831767073094084522218249902370534614382116737913765566692533818043883650693198598822084841506377818831950119053349638419755734145272603152584868725354145576530715120819788671944246434767100337368997770130903439699207000543413110604664212588535934664700967317914374457545883497821479618743902204592527576274593642104049826935968547484632730446236447475841482273304367467317346260247117788335177486431177734351703051441161205483795075288885300145315527131868216887987072775906795352785219160662415808405488746995749233882829577630474,
  636184921190320494598990072861779328585488656247128242825174047062331094469013158850185663279806685910689245879722047540472843956484532627218540344172479611414993573924120054045564428255449740471361292211105204261826903426282474692311583962305054618355490184734664680692089505881541940450629586295834650346666448757165276678837677770860812765141927947376857859163143356971072814382063420802336173391779030022057377058178987971194416660023887854563341812304784731800945906599582,
  503598994556746282078263829095421132747285254826706806546026241588805933686072899559488739195779396658615761492029569438750447847475030899337702067819834985135099291089376047427117639390407750461029448009588403692804643304964368266100208616178344174099524154207916706782794989061426726984516601756838333171113702288650112287983826033677843361588617011650615443065309598659342586939364330204005087428020865589940653708283937553436726847690396763843374669580059863207273459909505816208555746382792962381431957636950325808480124052396965370702789677577253345540227072171822076731682666862145783563525703491987765205531483414704936900177950333887318372394809726449530068241944454740524279837304944699717353,
]
def cpl3WayChunk_22 : List Nat := [
  6239871208813743096510549513,
  6239929121282592365614206473,
  101841153047510866100199156450089342802179598,
  15127180138469576384835952905434184408457783168975391822923940974208394555119983542164846247784384052797653471661946662757312576711832547918047837027691561316956843402808,
  109351105431497476026247609009980295903373578252334609,
  26727414273566816100229908185259426931596423400023972289336284273860076100641614753493396622038009453831056224253318933442302433307062250687250285054875653818858246566446625726844626774274825812572695487264627145829165694998862300960867225168,
  37252577846872109048677234869635407867143380386562412409102525596677080375332997293565856832397598329601276923265166525002686433874372992377423948418218091960775882225505504469050869873753660366586307317545451920352250256735871339049255775269184641427716191429498574093884217701174878,
  17859022116560031525156324673684541376464533982187468205292733697790042642549965368808826144416598188890097879738565913771925124616487234361519499399532001531135546209186212219002728740503103,
  159816819632077752469963421460875419338444892166985209880472978826630964131006547758808385903853047329,
  37056579577152320620744721594943571808090294666665381399679401456403224738870233025374984582196683956614520947238762461238825,
  75884841285279574170561515645033761372613921772924381167686572384992333319807474017066607659068453578878101288258331477694210231185720220182360638315547859265728556338042436926635637089585409340422039949022236595821178329043942131701647400322615686203807408761064039240892052950919225267984031893540551455692664526208329339655710968311517954023637741237226282810020908240508,
  820778418830502984693811108636181318242136925361562442363465158049224950061420725683905258967337088919794172980091607730100209798012238134670870882003276552650599226432072395808888856055990893115421168591407406110487496993471580102251643666000,
  83436265365101152582671653163054237829749877172390104781926839930989715539276138795351878979844672894348372775228534074245994367860108560658836513374950026019041333510396568886681776562370431904111930566342995515900897370760068030796881529379332864609657206587648155521588125152693393978139017801202153285700332534820620427373186262409375282841210139243854184406788697423891504404610688,
  1001288672854343261104622860877675574753741148207540485653555233413687806191017933070179823268979166641800480854984336593645543847320890359013182782477622089473172974914798451594123360472722423532050629065488373168817196370443329424334232477020618695071683635955549725331709648893094421348298346077425742590659482131649922653127851751924583162342474369504916660389660265830096732900189308094074444519917369352150048621950161230332218973965417106782439032534683063711971808857011741030834401844497250819192620668835130195515792347273980828888756,
  42597912225920333731378340287895595427111338569186186685175303878761146985033614459813612171655923246475254712678179504174527524376108,
  377558563624596675958549902801219113905886864190958799318307915207657759490494760541628062016229039915445277392455408343426786309889279853872217542215944700402549653560049158439186340238142485169682065742743958109449798759226018093442981698689140139331551734425859926179676902075293274086568997157286124904011928062799709090943766071639960806701301791420963487430561572936198334524268311851590116527723855755912,
  33881022746435520332756700162114543718392040605256484764335172738374267943766341755906448182530997693734471214004623472652628107166952385182777722921269410359815827554920882767358394000103512201126449530620206152556656338932509014876052445017279346195769400788897739322970,
  8361016296103694082554171811835556883569720110561989541631674462594399337737591046172332335647,
  39062159068361768617759743414270352944323591578834505263053941472704614422494266273030045161979406228503000727734037373079965234163061523649780026013407857263657515612778731300924779512914226476284259024727862511530248713307978047462052105488657360429352771249598621836129235674416257437280,
  1955460689506946336562645177910211201783614634216786123050700856384582346670839642853455601978416308391602218678896236149588921001294118544072447304167024233704558572290357396980373599793645412573873883686775331066821029857724896081367393817581803879988657443480160104605076091986410066889428671557001257687586563294525068782807627537007174512500638917719872759365509490365253703328595980810216778196484280230102886766511490158864741247430697399018347968151143889564911555583840154514525089751420515153647461471321191118279585302660824441963079598059674594777763442957105572810210863655274416602394655856356848910425532181642859090971694067075630810670840809918460252891178236335664467314723694205285140914648255249230451901670319670981285877875972158238000267179120380645654522555591429,
  20107471337335301189508815420800762466784266878957375508864245900593007270165585080006356484080031266553932717546104604468002701050913526430178671686450707164613523297696540244741535063976602926972117302852,
  140589829021834698661576883462965801697851248178701948152108832098782878946976063211831749459333499352314607879570272159345207322560304013127695918810465300793562179219592226535420253766996827249844462317141249155111016111508677679687354817577017124880299893771281216234187366210561275799598623627045838637063482305718113603839350747717694903923320450884508602911152921686290817461815235541167445779295943061718527888235956619006027225311281567782407830,
  54444703518000509424424214590617587456717189510472762346223055083850959587510765236662686964442039696908255382131037136232112119168384100220498626651701726691924430204348578103960507977184288794414235151985130906925451652152238324776185032035245513000318344055956505950345291778759513389717742335154246875182108118637124159401889390,
  24193037826231951806507012476061146597962569764151065078096451199483134823592279305954485177383251698694370940700287298891176969238692184107708923114503701543084852790200381475321497954769457648457284240987279117786059187106011605549095777248547877631246275579075878633982108705061725105073744177940015903796920707689,
  134076909086069773350443750492690579573460098397445073160270342089406322939862502301754567689349163029143779925940996330636458175873986505840057317362858001824918247745883181417814361251178428602191869384827547139131928820500290846033830075256530018967049167851790925168146971546587062108748909669763478614270277499686684967417607029144749929511814168820401835720775721597001228640551988200822632469613472774112406583363513791747626744732447674004,
  133440383837568248320406680862384888124420921388572123106170626128657158775189121726304795138425528788974787056550341321321064175563413457153451911108594277312379279392531039657217755181739865340740562421324960622878755730962854024070364055482756262621752413553890075700584707459869125158236409849940095890941539756293024500473192854044902896179324298818873021667903213996295393010226554043429599344146260592999401119716072478606739046774195796112046232186555445058706017888815452305735948981143106298627886107565351374776086397205169,
  343387513225567704524131937758479959951590185113613075568898639627675220879733588762103483554206456177063958195430101342168537630054301308327684598859714296058339313354803703101423663966296785999592302852905231544360367978569418683060087908492400369550955280057200471219814881685683290870656946399794994799479365611481242881648207621410199474216655188813767545763909459537017306342910086378561746564,
  17127011114418254745042218038091429358761200849129390791127858303173318691634250484586407473992017004348142796272437925308114877935249301678299703066795282207688325070826179407024471952274819425163025328321150306841789069435758387618294895941145240187449115570166947436621434503421654987944332531303383031185870838635163130440295299499831037368312812870495270953826786998023864779151814000758400636088807687144616559205790071258072547919060641127854480658787597570864787314145854375800872773833932594854,
]
def cpl3WayChunk_23 : List Nat := [
  6517658408242599031369629280778763,
  91799882045851946500254136526508658188,
  6142704639501861663987478080451463189479376570210597394,
  8561680543848869544585905990191183156557516736642660641691477871648961205529452729204043642059296,
  145352550709574418278828872153895117060933345935141196496690989830886759710671456340431389,
  15127180391767091807838936301013256187389698016550577256199742389719254475420651360750965674221289496614937182140839241395364970305177999613647218515746110769340244561464,
  21084211865017700780032474029018758111145194257647834918117804310276862423022931912025859715009923434821390055256096878511745791735393220585890535728580442193642629481970792076795869914381276067273679512819207750,
  14426403177709175476837910991484315644922533323607760635211965910278308027976937959958197427914039076082978592246705943368231155258451593937048330708587991587098166,
  167580081462525561373944364807020828472973841140464489562691507068312887466805583559077404553675168470273571,
  34511629098236859422870652372896272509284031827451648147384214233739011022138494956609375765086821068822914275490342,
  79571023335553314765470711829006921365050015636965955907288115325165720903150441874919635192715362779925683936436768187554684187375797765597938988682363912077420586690719186342783889796849110184542380961585940760699787887555580664691186624440687065776843557449041486011057625315063079667642299141001604138537675755369837225689415303127071982619878169319369779589114660376005316222,
  63751084508222110766015718287512448396036978756300668486394754490264027091861741352998888245362899395259482320350897495778682172615903856183158734678932888474287200948603316458131293757,
  87489265391476306170527511387102760486567807204825940717685731492483743795797750643342864002344667636035143263822046547472258686815015669230708590116145571783410979081525947141349589416150058452395434043123307689600541279404214768633147731910650288366460813154733309665595994861371558005147648379211609088575315540983526168481128125786556624330905613352771206125012238383317662986447311584898,
  1049927271426915839356041020967669536709606635174684145850133570593783523947949712939449315901832278753981369769328618263489657493734501540585140076127289774964768895742817942043930161072840681093224609353671644544752019061513518491832751504347164538251636077835886805215365752263423579640892612733529531082284410112754566178392252029555213269995329480092335427769840875269826962426629329948534048408218968243076636887133748920144378668972685187142623556841171947550966597151021173651051276866784498700992217973665278320418300079725314712161651175094,
  105768031870872304040585560861728711883240251264728963260038230286070909819646134322384579975085634252734616191885944311672024975277770461116207462239063229501667858891424377456630311588297097803911144771355022397031211741041500038159099194224633259349928664712359614102004401357393267282881789258293968979697313112864727137119959365954615634288146367320852869324090884822968742937396666161342051661640308458961809034,
  335339368384343462244734282152708638863002889421735019331467877641424166315515585294118549711787338121600467915022577208562980564012150223149626475397106784373013302733611914198507211393744929112942956932691592184036898380151486248339926364793530790226185209258122844548634679706905069883910106260748062915421677188376489456572718658513530704380391426352193462384009568332208969931212571548638851,
  32311461206851501782185268556704086035148659329658970608077213991522090858236638790041397268801686948523017133717177841808918101469948182280328486367482577029032488978101879815184333236382247057637379483960520955151882546623296152117832585821320525597416439233384024,
  280965555154608872514393127943252248354849824771801818603485652636606614544548143404334505807519493486198324127086118,
  16632510457709461008326574099567655250004737551426799372905745016070670818382833728501411723157293821341658093678542609818740596469070097209325984415425314612009137492689524098076220,
  2086496869319312859991401335674301476678335004352478315332323692892929257764092921046433583911957167158379525035444025121932078061004740289142216595760313945788752653753423036649772792089688705563523604150434978756680763223916552916061687865353093597142273895447992741937003688167979856490614778563280081509,
  152413196212842705221141263616137465281075347902937655419638310439325221038489218821849521065503,
  2201653008150284174695689229803984653962603821303401681922924117343854648426694764607343675855388541060134364715853970663700399443498413581025133480348880413687932939439070817335012223035499027363562292360971837788164965131144987600722519449519127828523786770310506662063191686925186680681248900752694080756882415334113991301778815911132405293321264684652253374638416699084341970560497766797886371272354241231203083266690976235684845959851086382262863568764577596434486923808596934651072089039381394278999005087371278266580463729777750314311071001569980633293101544515781053284079071310793933218363796443783859492307033856644221358802133803689313919939185286934939623045500038975457867821556313949365895561839557056814000871608155339180001766111342445303347907771398624691076575991593724282962447437578,
  195953622157557588130191341490988417956672949106305977212362444853506057040317361085761194399296474656084534418229911512254976644472464865868684401300300914584724282471164350789469168952840490640900114768724431929829354893456633932530041639166722297240049566236707635408187422510094906341444745158346153185182303575239255961951436092361913698165206167261681203027721754715307603246302888165530179493490798677251388408499995121530871856405865462630680226076203883009529952966470736708045298994852,
  51922515409470090316650205449197165393293451434789355188213307508370179317493454191346929649436543096722509648947681178645190947900805726525799686709425484647504067251657094076068824263901798095985193995106890990723462066748234522470850658224339792274431238612172505931512835926825994758430663613714862450763172837342900535916,
  140589829021834698660714906116623517166820496135447504006208673210771981859790300216889455475413254414641563988472703765102317835304935147860764596877783794731377709877302111323437347359115425752770148905523594294260856044582608384043252821416947530864919975096407364679310751247070419390444935268967399870376008338268068186454726086719293851850617357565615605538081339058129557048505321746803561742452948827731636926250485002950244643129810464386584214,
  32311460665811292607674119458774953562045262130501661857996391926697567862413157677882601007925952982185032212871527551600005053399075363414663334581255067749135702763471662444659924250499024106662792800442910239949519179999277599997479815768349005365755034650819160,
  775444608613404008976303495465470962573487601299306226667716513934621585122227898270793676064575019989637872352862354991553934546644131595636431923715901326977223343148227039438609545122199920257405651501990366570952083519159270565094890903245200337189281069972543443383928295770810494751047625339269287414544854286285727695543737829025455171711905072243623753239857586726706736003364243695766993327745970949558632736124037102140624448188276718008354665748027634885611744562165793586704296612658392510328603766113246404693052546238737543702020204699855993846029453726675325717067313824799205560909232577244387361505816123107985020168840352168493719022258760527534624478,
  344576414896430896604511424298511374807198713338946879315776850417756224479511416648123534529861936397173323129524466509477327867035312628771761609159694606610168173407404107696217559365068447151349725561078311155746961746297048042887581291431551544233360662702063064161029061076581750731697904426948768979465734315622077565647846929490859802429094098085447552793141149994443121569302624594692394161548672709010375592049164789475150465531209048466174535879597230983876904403456436019477248661057917170651928065867633190102443039084753653915987148959058543496030790185488783589244204863373779799115255777983044974953147883018530545297128542475374922054361,
]
def cpl3WayChunk_24 : List Nat := [
  5788843545178197510,
  6224196543499713291565938185,
  5455817699397390953197620149640790393357,
  9193034483657597165153376141557140818307607732519367163838573452541357538906642718903382979748962183548451,
  1105178787958202357274093912229399954776979894995587017613075076421513276353384971451052188226701295913612826636180947066743753763452269281077634869319835841285567222981805122706105124595761097601576408918453872409377707453187079413384437160182127488932007328399119960,
  1274184391072342156296574008432619282655428425967021261400210522156159372716676469875248128521736903487028038039534099387313256887834567669992654467858725336846959013313848548416453411966561108270541110639140348517947013248121153000425863725194866954577784918701797312531784151800494686,
  152413196212842705220995389060304375769107799328559378209750798691304733500973951812744153927199,
  72369424138335775537904003120504854683900204666467321816260702243804015189960786085424831825690925313344256821288453826705521440782335741150055999428244656382384469573866031449565081421770075201069880250049139876858380569754026353928727044339568949443086766282395213896149698795045480436942582751548811943236831028301707653169237940852995028735117138448452652696079994,
  87489266856442899217120336635360753860954065910670487186054870228807345920894698750024634045841930928076674727325523359857518431993916770806722441866500432114860698447475973735925443450191360994381299326209364902815375822651788328847939817991363427212627982019234433502210057513698602456290681084915855975387450912627925043561950818586213897691419832822405088732174347031518043767123546738306,
  30652484193748871830527715663180530211636948780774901155318636222214766304484441189801003493442166305,
  45035603206287642197630016313248516827272057754088592428838533838246436605488147322430450914162785090526210463285960578106498691070319459514866591152221661273526025906805139730215697806632450230306417724959562362683673328205207617462100289071018112939064081054268470679311033387984297793405049499143361269350,
  34410319461442273702971537864603473798079111841975355663921229752403664064240290843602892613560041485643299,
  62770469497846842087077124799993631942890979504384845536310298756073658581798360613846286322391605213894218093698587303746001325085125698151269380686301973570284961126576633635578678314601996142106524901037514232591924408463200729947453695550453760376955966249727873379936049396083376641467694025794585582598453802544387636105788812055211778309634676,
  236893393273280667337341709469328950335769292054503171120036911676929625072083895237602870815990276908070469234850245067590074015754056325222240159479032581098519103104280221452205204512953012698657875055034863429768213322125138325691572183561127082330696147994396946564168521967342814010372423982344113787764964875222532109551096813550013166383623422393691978967184857970798489302167944689086284996873652879367118727819619168318482333468207340798560021649596869292137214578073264076519523107988693461282579153697812140,
  38146639715197039665845488506506657655954821515839910304076905243155437358941352888559347440227959847563847149430509282830462134351103586711298577183592285949244063869211724934169674162211581218308405994092281496795740574355502126724558971293072715555104596871986958109867324966926560863,
  121942238443871040863928475797199917704690655759606144461179689807553751070412038547837529596338444612144408817598258719848770634834018799034765204841308914711978287641822430627818829324392283994270586193462445703408072855198875831233057896405110904566350826967690341457414500726066913512551007227996853016709434506592001901956574236532584950427910454810583554328474212028162155419756475930888629740801219921163616684333913530778313360,
  33881022746435520332756700162114543718392040605256484764335172738374267943766341755906448182530997693734471214004623472652628107166952385182777722921269410690794771162702156729086727407672751090709172829775054116281902884561065481151920287340605184060718666191009211223642,
  105265901987143361516075747393354571862708541064903241335904424525840661168266706605666431770357441467008490879691022523689060556901705598912069412430458731791500633992277658824070960964380982509098626156521684078651133241451506714577394387027193850076216672775369532522361844620149435160998996168926870515780329211624884128591886330696264403195505461017949833964758059962204230324890637515537047019013862466815427200419773525621367641252165058082258826075358758968737273767017563050416699531529149902503,
  349484154492567141082648658584792716021517881082656303876628530193795694551559778944341635614352471565812196582049424164155645607546412,
  224502826556848656627207,
  186875939787586986895027561099477439150444898112993006765027971665638651885151575260734000639375284594669720111779474519883380147792543983560242243986469348782973264999810142858807325974324150499531851560095660046938209181252124126586734976843830730982206884970859784507106424849959168633666873069598976031483292624577187508804082957937608888421647868104634400921349247068438503739888962097918019720667956997080016208537563227188834178444831377464402718932995123950354351720333747562745506,
  178218781145512901392251615082427800828542367541733344533826031232191730289365888704167728830921505446268487200573555647511528896684444199712961101180906989304920997369027759282095754147608727659592521420467966884116172246881676958214076447301412870016937287294575423020461919354524485099943738434731383651763008126154442085745200083448419267350493754702828515187845677815453280959272067023763405582640618960476015598857541156917737238634968305707753102881625420120813029992424279712,
  457784131242510827740491966860046002526312525436415528220741498900251964572315020538699646614814736761352439943873526960636128727111014208576579994639172156449329528135961755725753007334084342919846491682437869161474796089983998969460500001556497360979235452585895259084576544650849431030718575668990206148512402096246591134278074623355860139080067690744565377101520332623236473616129674094773546920347192836683895568463457309693063656597491347,
  178218781145512901392251615082427218534347174789136948372697784382010197175821000399392329135055859502532686844060290058748143975636889783727868809684487052138827513355147539100019670710806267476829600925498896170466196863998716966604770329066109599800786070104869536366721321407364797598493081958196631767064913705754319456292352919381442434359251904294982639073804991289500566451999295645844880760520260972544606277362339146801014467653458903534982307774036273793867469940767518368,
  162089037208273022217555640129322475588737390027695187898642889044626412142988074856771566852518225607047763278511792269078208671945131385074146118377444929868390375351210336500149818081062937775093709360489009865030062983643716517274167921639479731977890320146771920753878314203027753318444806969745538615480889984676497413924458816669818843016189851242736045204357261665030861424658910958569388480463261721886275304139688476705768072975345272654894585936435263369645724,
  28698342072363030126490918777526454130506705313853698642742166603889557896434643493928185804909561247009215112832272211207400628118225117381946040656663992284634636898729509408543169480142708588721583140961710824922831601923503086479776250222383898195,
  672590983440659464522824977106834919360815315891838770258073641085895572809552498144301471828617393319370742858704264355252685781386099601832277599980892090684083056709339596062735952089034613888598037947890467589165839709420595183278260955221388623959897490427435697611211611040983874319981583800118515598713434898867755109646031700946993361104260786998604876936047360184129255612161925537349431803121114889859311851976963849493662826459432136360039253980683561828686806424542123666182579473901182136268560206636056535397306503768348314533092335089243585197875466524579961586558790893188643191114167762051562351151734589387399490871388793374298345176,
  526239832807208942617607239170315471711580128800586530637287664146243609280788824495212646514552107780558289461905247914010837640276640094994959350489443042733794185344556434590084062141472583330712821147061000436252829836698486368157128262647159284315898011339841022408586535606163568138057678177373963326879813087684847288283276365827519964633223633595041703309450765760515417963737621601405913715483811331772621423864606332138848045487266623945370262,
]
def cpl3WayChunk_25 : List Nat := [
  5660873779106309,
  9413667311265379497047404695726974476334324902466693000546604620962509613121292570070498676386014194866064932,
  18628015375204725573212917274680871436,
  8165054839943761391263778547272575401920243873190009726943197337754562268292400820786312734,
  10350436842064311729619310311133486069474402378717590711145545654166446224150592529150803918372545887885209142726870699560,
  1131703078869199213848672166122905553691627412475481106035788878255629594985866210765877440744142127015539534475449289796345603853775123743823498106183511901476420836333368445651051647586059363944014242732496765347202772432063569319305663652026498548666375504280698923609,
  184256248151696162730097408065658401504037555735168140673749412631447182738450552857833423081517663816496459262796500519,
  9870945614577406571569015337993646582474463319791849413825736700489734679261769518711637720446205717070299540764198,
  15127180391767091807838936301013256187389698016550577256199742389719254475420651360750965674221289496614937182140839241395364970305177999613647218515746110769340250863160,
  14426403177709175476837910991484315644922533323607760635211965910278308027976939103123625341412035957749103618106523780919221221795903059375404275751300216347402806,
  24308441266865742781633104100574505741589442425087334676897226372927458643119968090195900592374226163215879180768616824082436357644977031385783561940584830413252987004930013108760765417814936309958419948861055095990187658817059404,
  41721999493822080844196740704477537863250845055931130703397195349352030946300235585390310814130045403723132538604440901973735086202987482670,
  67399278411954432294976031952134838210233435727256152319554016201685638557468241194441570688449347656133920821980864131742953768849949550282988425316517259516248730530119878206369123732900658828264650213286735974432629860994298507772071267201124956176829997828156950091073108511590926290865848268065608178514807843941781653516539519021095918873625035234100855,
  3416736568435982637662031094102929427195484174475569697489931129526365965079145126640798733268554699858988173706712075410401153127866317417098229318668122493405637385764481011979772451606973166568856919274219817947601718172490654143759881656070655674229938882096361576017852876091019680078729047395245665284503940990520616753711506608153170251522882061451959649480412534721733463678,
  173126086464459632054264456366285933737344362912199884163805770813780773439854403661504733899762159886219879179458327273190699386185506408523747476133692994075296845711363884441725218861744532865696485197179625037183259179801861095191688762532481064440022828172909506707303563188781081861015335704113450063082566339006058,
  319804542908042393983230233936526631270369149826855321497663724213794761827630853610221565388185207875234522082618364186822184971154831234036042709771959392704821281073826084893267438573015087461107154371079278711377168213570323578939900872868676071990645166547300837638499947147256832041740110860333712111161203767551862973187175020228747223772983187900687102484132737519380853382773008001,
  482560364653626662888958910843941216880382278311274709024273717310536621749176057690435685357996458819571528171735154276380513626276504062357088268168534345062600682678793623155588347911883159645185144713026675815399219273488242681648861836892058957801124120756639067697326508368945243074285399876179403196018983755871524001131993243037114636610464959756438272016358386580194429853149131886963328266709534516521886638159785541342304567615664250023650242826081481448435173215667988173706643183549596795816020685271550023840725594302881972900332235540510401640506625216607050619278712579198380836750119324528330,
  49112049056618473244659560007036291803886853331846386958118371557488744049753940417547637133684404048170171399346101958347865387632544628697414895668786,
  13758090188702750660657368228898649278384489750247021028706037789109861566768970864882230143563103474570722847863781466808747199592554462757510082559890549300,
  2523510197356149823129240383259686722655630838079597764297490382308136590847980258945823693121827305693448584382913909835381087874509997722481686567120599689840519695961621295540412592971882830835542512153393026722596455126688516599766830251141507546880468959568935886373195156924208276308141821398627,
  195953625438708812370440419907445655234616909483729755061645970417268715039124698180599415454433578419140396435929274274161235221851714600105664571230356083869454974320440920358316750640852920434197110781478866829378279630440627308159812215078996652570398566615204269399323626543470785209215875095827815891188625047108648969231750091702386177785617834945685121580504708094034972497557810644099227128905359387038250691004244460435248089172382000609198078929531419049938253247403042146339672559268,
  26727414273566816100229908180362242549328316604835937870030206089394689182956836122980028607062699266381854824618799126973468783795629250877409399099086138091820219787737907503353725955811389301132632257198920213850629112427413656583146584656,
  118457675340435928365976597597385277100719569009043248748399317786329687274803196423242747845494493722324611474318669220834503357686908286476053403896087054576845689218958531896512571093009735743527678974553273005931559353903099460527304524449531064825980042292204933233242,
  215453286067059404863301218400872856506380497687624955760216403478592543507514148438737125850079714696105055806405034307675623608420482869242219349000287812783854465734847819003738493743778943064139007075948662019472426074834643287989131249556906817292618273525990164004859131887910971364538343068698707213505222888254677496721843591113983097950505812103582757532915911146408191567634442949993095522604037366086238205119963130044194051160843181098674229594874015528494437427127879573382514077955727699229352,
  169962674279702092544795622904244444162935897483562639317008523532879382068361258984074973690416064870801072315533698288187747735659553528993295665964207111113717215582859927174238892732800142607725231494116204586060215865437822969394425992544691354341697234176663486728238579560911987200350435006872353712910553142046789019087087845108924945664556853691935065159384452039102888189543754143035408429739402614423167772169428070360292956932142085123988301292537034356163416690334,
  254362344186801714210304496330619098753643768849517829576700013527417671223418942742312659026270778377287215684452637456363135199912148201768290731084231092341211886781261148450573573558739074385031039223662881682956957784252683206437811501933970660170763909523177077053563466801347886769846087396792501256306489298451357631047019280677146849829315546693538997450975140746299716047102964201914880339169765532204722890387329858607721235794068436524130222342293143134522420462156256543360903252031422451338144970758510126210918063,
  2465798905761652359155418911281838935971612220833614006783182071623089963663753136742257698134892640745308337640655440808458248891228362511826848339633944295389842019872207231080226542147798183950087447556484386917373265949254680634240053658170828277523371707231090073197538627632715197488442923331727586304653719380723309217380837474357189899712117080373597955589847027794516098053160736780689899882843446531288310386514339595539987298563225724541161142889006328697306314299100506295988964708293165025740489226353759435847608193088282152793551010272678504784308419839702442974466353244638444821159221939354318077353738392346150971963205649800653833451343578,
  29247588083045188894422262338081540614288911095237376639001489296034121633090189562908989104642802224139765639059857302206375246753867314443168695245755375257038522700844687225631513955923200931073414120362190738748038589690222495495120043222815695821958403699619372671569170514443876538883993459445260139086745740371763440895666341636225649,
]
def cpl3WayChunk_26 : List Nat := [
  5858139549870647235034942690492788354494522986000,
  6230247081322751546367161865,
  7426074240960373347201592343019369955655625700546461431369388121170288198028826,
  91799882045852033955212926224392271372,
  5858139647962438262927511291934455221751416632848,
  139439605796311855272861862723237393198449321802681334939820826220518932460029866223160954089570570307883130532799852021066603171439238447480950122787154118590124049245458675789597575811310451144611880870153382087756786454231997741953919644552103626906083664643170217989475874716168798,
  233572543565299224940418810662391093311520425269831597579974288947134888431521776902024679562586282897560925355646527517344812529055249748476172439089,
  40959642507266509890136040710361949608947054363367970190712049733682713772681347751508752635767717865458762491084445972514697625377766400222591740557035157338096943091185070952598501602533848661127645434339753617952354055417735152973577979059024560664720514596619922061667357906612305948069334626,
  1775953840078075008570648168539182904986880295327696733882432353895356681188131935086536335281433820524851695141006062280574086858897839100265798539224435331246832232140874667186749717954391172237418263037753057378188237016114560287237796731426125455216521836566331209239409710696150881688301118856487731087091326091281206087276,
  25489248109845013102891372268146584308362347710627523456834939908079229994833846171597104281110368030614714056905069171348113630680401927118991602019982305872492390751671040975926045491480722998671606611250913029209943943672401463610958,
  21590232949778125598812565134009938231675678133114479597140823561687258307912856105833210833443859189642814283133113683350533624900593060567807023933348658329525615155946039455124432586976489565307719641450261765703,
  23613814871438956295873058227600935730040836948194090262862415017494,
  21590233617564950518094612034284639809287907113445799508746324553535118135619984825692373101664971644038566547455413225207491359432069191238927018835144931852605277295336468653432917497014116900190534684905709434439,
  438886094938085682665940483567756922747197739483922719750624486052951979921926739405519561108942862822205046056343059252654277153664813543382672400969294125616284595911677184394162080148774822757436765639734827246160051878445979181577889539718598660194636555327548237138056123929313770319706334760101592840047174649326376053053198285754146024149898447968876613057098256860610467863890373796058263842650423002571388724421397104581592175346602759418182629208560353452486934080275406740660557146269350921264495763302044633938298566718473541757153897975045931066924062575541733241544370212195737276102,
  39789199346372681469151249603726899970293850952082758621747433535026655010596447707971174229259745358326812586774356568633261778013740,
  234955270972317302695435119140642236348835015983201185428099106901572464896195578076635012728384362844528430776810997666086097535994880231305452501212423438285424622204906361927751483932126121145715887506394041687339020371277709861441968369990655416779455919969669709028988628256355519604976928861233607556123829337986126258650968609664966838507802228,
  418554396570287401836997375582832222318389574350554390694113949438572677255047408841620093062557541531241748969704349418432534422447056888632802608204103405523421802996809428302538813085334262184818491477339606008670797480761102000054271906822449082852941110585062644149628763425327931625921018463057348166129728948229840389930199426485787953606080525488104181313565531639601866035957782363602836212219511111218770631808395390024984214989691472328287831276371891924754285550979495684907274734046561390401362174918232860644597546666196016224808670702201514535400729292322983491412202177081028,
  115741083243192870444812880208184230296726640823690023782344546055039813636026316000325215014907789488504961206300539959302219016608086029082092081627307824166657702216655329457234702557498209341234495242708166537398667427433074831142988630919860672274203656697801114432230100635729545346602663390009973588882338625041717043413743238605758935646054299235097372717385463747799466022975102967671830412455179369747429304401703029178342485279251199113953822593482650078286572578582680836404052257494679500532276348490411,
  87489265391476306170527511387095984097535967031404802734617549577644836431328374977049868987385985556606571583260526582170479018288018980125510697255164769055200886319155141780951752234960750060455782081264594969123687910938113144718234993830845453812764397075236170465319163906609619298895438642511897428718527752583177402805612016536580714304727886592087507323271617136520654393545778531970,
  220624171756583650934809996337469140023392130424128680877817424576255571741252154336339968016467357161645237047463385171722375043452846922647814356549209431141626353000287359450751637030326380802834752460831190098670837091316381999704985066279201404737466473008826950146682922551997775615603813895012825705199945438225118318027474377425850386707200585907123337748326417555413782178024934317152561428148259773861878170559061366338324938532390108752133756054248405690030576684306273219059053615586096551729885865,
  72369425350127739343294737005077067312172120978541557012560868809900559278766607999525188967007812305163489898704978163799148201319143925180180158375077867117302838640761448593787128133103558255573560765023886051094440065057443429166690494174074521465363724075565918773275946244403770735472846842684514108029443859757033357469819794412390176472604618390721211058371194,
  23738712572167145342865087247796511737377326593932680749459335069490863275160595800432642305699725741147658574997691196072108240673896207508705734933483933428117946629265861971583829475750517180483562868785903011792929640273483,
  105211550885218877096939669255513362867233312599995586066014501535130498477246871068085052632218973054211918127193098744984303889615258752666496459134825740179804477864208084888730861810488313551139753143240505478256671659933995731008686402363077996137288277,
  20107471337335301189304800289465014620863744459719248600210568564022356629301011064502354667444889437297299327711153485735018635723217709838435589119713601512461830712474165325096646186724240297950892276292,
  1080812039516364234112104798779699086959181971471250229860546505067357273869962284218456061648472175688805008315518810399463572845025997045642694339750943164041459514100618138614104403230036848934159577229520648051945515329360830969016157394409873458614125495653057019330409822954358312190211155809958244891595036047204488809905493892861733550583202709860122234272211485330117967790766003542958388598141160150640629907178352485072404433997176179279154219248830336781527568778047987227705179597499728885509595660070532319739954679070888143472350102180836275841068136403798182358563802962976696514185026397597761609394879800649755690763081115550937478330128834507714383802570044382716456319861193313048695673982700,
  26727413826028844459439552181890657293150858314571621495058915208922287352787930047072643232447617917330204614281907874352671790978149620240503959969304494824851523831606014841204265255123468806257284707617126561258932831018795112652318194256,
  2585577553407930384153752540316265527469717066753637289869165939363038879421586439680369538755961307622255058756437154282024982434109454486257442702858431136285923042989912678249958851869133238017946255316716445608308408609893944313853460649030477700257627431189332145009514557295161306687660901993690650714789521257427173500955484146188014487236546138946805465021818794104077365588946563814224932713213488103943708728140369832475655860665939364068009408092704628843728433622608537211208479198382404266378443720227290343097723635261158631476164202991062136082672016049190198855359778617563639823837473289704762576938978521501479302794972204842397921110040654122716,
  105768031870872304041233735923457213818549923625900994281124309970285206522976384283521045438245712536007687398551507325473973360613431449087668231334338392708679149408343243511552848035556241339989963210722645242303621558188836692309301227393340076083101182222286418703473978446050362304719610132745397925783618682570585698096652484772278347967515515786017221571261734978539743085853419383844545794031818721856600714,
]
def cpl3WayChunk_27 : List Nat := [
  6209670521115183283050647049,
  22992671879885399063174087711517597877678796376613326354,
  5858139647962438262927511293008316514335257644560,
  15861998040875874527248780428210824122691855871409860174379423746492708002823044682967745730707008887082484696053431272079617210579750971412696059469611817326364355151472365114,
  316339092374560264977318352991921674797069054872445117764808283174847534041952999445400074869176414870767940880687806431773465773611,
  10350436842064311729619310311133486070617567806631035219493024152322953422630210872270144585157323073852177446096682530344,
  35526827307366372168440689629189419794056652369697423768247518089313536383402735573041359809445623437705316887696112062460202170100694264245416333589892993237454241194228719568665595347052540409808367943019613286623248477252494572782671568586438707716575094980261678662702611036,
  366460696781198082527879399824207606994979133674127416493739637676489514210096091267892316599749509157063118177191871744751631624861050211886,
  62770469497846842086851626590019872607880677773855768441738575884779578593995646754570178515431395848148504155517523805369077265065968798183165566945506452559469100281270213221607535097406087632740138726874943048547922636834063802109890599823931291989589781501026193004957540373437988031398877098141844807790563132307740568534471282720873808504955508,
  9413667311265379497105121303142816881909909075674335307389765524643833336351164608147831200261494059746463268,
  138618994435858171728924629511436674220999837328179324158225709142539218226819883547,
  48102190431623461380800356407232581731564886632798329920878826428580045918337059507652643549599406480668983692337746827765219693687711506219352469668998680116,
  224502826556848650325511,
  236893393273280667334938133408945794857908501593226681269527051001715433948026156207339414016719714466566014614313862854858319887394175525183908721314178650914318083607103327204030845365779887084904122345113086344129665951245150172719228264142484867810167305581946062999067789219760893114982785477772115734098583362230379470451439114839723722476685225313971818015917012052218800947868217792570078561164367213617182213624805692056167714523755755733187689052189465463513302659719483772160841762025804101038529243198274220,
  369795076267808320899492467158140720802946077645772402137714271825574543388779424905976120751126095883731103921286052829947224581422200850951459834735917301692811706653230027341568653307781332231393069956725767513949398892738477729448189371169198760696561442505838404961000766705575354175743021816724720297249723310869539734880130730363877036088948298561793867911750420834651872929318402846734319432042036398466409098,
  75884841285279574169791570205283494787862699435434482080751036895512220841332627863133150559362637170242697280185420441601268473352932856313816712444179578277602626236762515609465390860203127443575776706186693683155669015209331571150200326259761817733840558028733561100983307089547677536081018982954457002977284602242263573063770159445927310953467486324518521945585694554748,
  2138739624431330483378589395958498574321440308139431410782550494981734161683902970629721303672404614884286087918854394475784993441571833164132871180450633486784044554635155652949188672671649789147589440790059045766569909765594163207169610539491952645278470111335862416903913744259526539152123393612404293222641720403898693096837495756995736458163528440174044632515183721258608758845171520264063729859366269016710850855531733188173086530120952158270036397122359148470267944112330008285956129417923574653936188999981284292456135059978564663683429915770333553241922596542865398026809181089148205330812948443082137838453011988635154366432546516,
  29247588083045188894422262338083827247302016732764563786280410833268490968958184687829138129572607774059259617802308497656730566910965055234087367477289172417247793434563965772407414967910789804946311692157899287729308534390338841399598063400701837499583469651437871083863546453610378682755219556774439696198991249763545386492880657145936497,
  20107471337335301189304800289465014620863744459719248600210568564022356629301011064502354667444889437297299327711153485735018636829710245498300833118188835013201094714531569966929834682032739898088580189764,
  3063386774476357524187282965520858638281570621248820203137563724276105808212144525851897590851905283585090824896684424410931010985001345969835123835779107830201315703129037285985887681983613637612958554122275312778124956029023974735672755539676084847800177928124428410196416739040096415555352887942188657048378965154510944875,
  64276961842082637715462866805428869653990738600538851887976282748394182745569665371055013884500628322949724501271776023791158573067811166250766915175665398789297845141953623299168832379549661353811239163945755282631502383112692404025070741878943999716756717855373465274194396674193337602319117645319325500734070164338825532608207952744896630712472289909,
  10853219662104427736197297928807106289983886780405944385259883780992153020253656766875400761824744355522166765384574861562613290,
  118457675340435928365976597597385277100719569009043248748399317786329687274803196423242747845494493722324611474318669220832519562737239701700040148666302174380059093988573690417118660557723294470758950431919072015191812770176307134979571957013263587479709062490520969809498,
  17859022116560031525005314536138647181985334508630857009068798436877007266777371676360490464436816038060573077671436591038495077053498602948909369842768059222192738666445213380293074389715519,
  1429825198281936508289824078038153825127696145349938760271215239848884853215757188748689036793223891971753987035302131505904652815670047751066216746586755246020357625931398726965232134222110037704648499829324446867914728141003122883949469556195442057107732808210636070182588686147105840864375310659404361752422435197650371376523342583514584351497385563021059855634421212328245331670467225377733484793447493572843747922849781513083767218502711291964275932388523643186850393742351035838607229364398394234886540853519052108317328323581054632011200466901204330701990647869867773563749271398587650360935884206482210200131338348897750713144409427234385977864637675987872487830066758048703955977680218543427646624395687658425690692359419080579422143283828484849411018483171477061726048823213411946202114312907535226411721269365383868101693205,
  23738712174673576935148446571136078103193208401375021927623012637662369564129187835164319182410624191463992195744754697941544733000318263762999002581203895467655516987909094376267185260263897822470089156270069140627516929518155,
  2585577553407930384153752540316265544125369256072827640776681923934253181738683609112649608079493185662152435449887919501169916789368671449201349324580002773482698985829519569537179626659169628533646895408988172496271589716005676000728898504670134431932347011281547504593182264008601970921641526775489585536988578453361324685924329035511564756280532879669825849880579437016662512032191072730548692459552449789992171351849660155732937721578232977336472586565982700120106665822493612489822924657963213810030859231013119654203341608675738546647650544147684135832710985641835828844394030819850001916793519199492955923632269683641569467407718520057252520070500232203996,
  93940883401863843041853506508915584499552696607605812212259896983011137304032786484527624393910472143438716762055224874105240005495992726991677052103513994215581516840834591441080945660108129171552671730725099445805545135880298250716170496049297678882706803291468150532738315702064080085804329674155431040979297103783972120979808271077152379973110210707802655579767168151174899191827289420903698330245,
]
def cpl3WayChunk_28 : List Nat := [
  6522736444334279717433998418393611,
  6441092552217239271623682753243497341118478659920480984632852,
  8977572737946872231528668113448118664106678869804377344511640227331131365930550628716712706236878949922,
  23182336108079664975770095921110635511006777215087256123444773075988253253097503748126888840078569567886237316864601921160160405774094611535819588671701510147481423431808305613145077451119845156005115258940886488715707289162,
  36081835139601293590367083287914452141294602778811150540651867408856424449824827211621746725156335179591680274981,
  6753975177125879187953243983118308177171364298136434488838424890902,
  31554161334815919709165301324906334018699862626620088484450404288595791853746717568399802020314147410667008919645681486141521583466746271758133287468244703821666378113367485597132140770650945791161106462236685820442304330815103850211996999585329877394968085725783,
  14426403177709175476749460547985630065731294724355020322196462280755775242781837775480376294486735556556205454212587803240375703664195974214984549165410054410201654,
  1215156928131429821297239311630839617400577951399823438072405359417113659588505239367721680185067084776905096091779803645432717216333930654518751590594029747817000401796196506897405063597260578413525686873569820898005498169060853004861701703257433847978386801435277470135747612252,
  11933241017474420735072182125512542285881034564231342169273895426196942870224174297179992361866202588644909328831197759409347349513094538798,
  100868257181080096479812200569208663639215656694245647107754180092025536753790347067186204272065113048088096811651135844047181794869043093569079773747022839728536680136150964157586350588763350924656657209412132089699707561930981772664763410613554823890626870741099559109528999779979657564779883963332655085719411405906983224703324294892621402957195833272038628059007587721025053512943284607537441916675213495944,
  84989213973524796744791831514850068738319666370430244753621713213359351999664814221039672932591318691342942480501765551366537269725834394730407891119700382904664067881506394437851971838250385086342644029145539987709336984012983884,
  2350202014070143758439682781006849112599744310676676932999389602158345832347851487757473898233684995857485182939948430131544440867854280138836881674007139811143763080203553005624946759056190802562555775189206960352693176946312670223197741667871836150885065048531569434677432437356755394775648,
  178218781145512901392251615082441022282594671641944925767999019834784543921139470650325443526206319161912291940136545809251399472039616381322264561906856135673432186892878155289074138971596426740751000841861022468004071771131285320311294987067801086801524467846340825827846352151668044857115663382396090934070149412480583292075215066129792150649184919834085292058573361262440590824342897177149586676142889197955391901465050753044738386542814283687173223972465797396618833203387165344,
  34511629098236859422870652372896272510374239335456286928289476762804826598557046408366519104191159865520471066588710,
  160762920116469485206570109464014303364380236729361892759724548546950763980795551945332507013303184154437550676865554801563183488102423348493825864479858296768328698607922695209813253221165907884888178563566958503532602659327253797896165955504233324387746159256157790640186412388588538251110000794537572,
  2242631040427706792939187754456578586621203162289360935844102373923207998705058769939633902704806147165735602137489087296398102030101652590175639447443055957380072948188353443169406360667274311171545532121972625775123600355025258631271877187667872340164826837583953251337905470746986217226320797660586152732393502377540207113335834825345375300505089502914607771677140288587674932705695454208584976463678826424722325103721267187032863325806102051698342413327177887380111025221170602785079948869326840140315796285905711640109563929977658925278010040309275779123285047975706809770930862880764082144967748124377454719976241731395149706360036975972054,
  259230482647904790805775969225776382631346583591511274237617256161700892137422375625456493550949436651174778643399659414218198666638027152922499323113044290061033262515804453982596791051512425366834124981012339723521889975376860211582419625877296493468159875391169967425831202604919836563320661056809060246950225617385786465093455979802368657705706013441642018564072811060838651308624175567488243337454865039817322730393455718348802070478060307881968118012968091269819262188080446014670671939768949520923572903686403262155405053212055026377085975462277596193071023667058431483619719537613704454369659948606579938028237,
  186875936658437336090281629536671203101871623151694064776849951956150724513833681314793210915120332933727714640197362708641893807113845406670509093245951930103861184212898759012445258062359631244640611222967865548652924701841866572146972093233512531351330338703146871304484522706635332863517208469824620282659433864243423306856943735711331524725463389694382761554630758346044545294948797105736032003866069512240266044612069532292165021509885561722274858085279666518817678547622475729609378,
  2720834024284675155935604853781536361518052499207716191109763780776470028588093908663034872976198815650664308748826791282954050452681601130886622850883245510368371802848696892938818054460282558449220994598394540966990145872927064672517576884015331060418121758570134369922414609135416099721418781547111949112934,
  1693681564405512817927025002040083794581299109771439298517639497657162362278110442244087538987573452496387190953260481148313605173967208004251287974571643191572983009472727458178281515077963993298929465329888398531139599815477905547368809443880200820175668560568171961225679260112046871869482141757300895766187950444908138,
  11380425660410812417910817872996840285126144064650943793529109488773465427695327650191054500566471858104489899928805425090274417184300,
  81052030538105770821372825159883564179921061976975172259767130655769724891019059117368558692201042691097088152165154620726580971133346262724702603184456691048132712331849931373260917424740347205457889867783332750298846205514,
  49112049056618473193528755320559554736283803448366211664439058915700935712922141170475443195353456442129388978014660678274409130961912382174041931255346,
  110379298442070837445080642898734290753505389843620075116363287805552763318031999997636959630055975096476006279690776462014555628189334747414141499449363813278576819357743568113841690911345063210017329500482948581077405847147117721871195963446384993369895510276678308182301867238754305022916901465670678804815749408041805973660474886337816830927700508783192564769769538170493554362994579796093042379571079586055028099833643892383812595790033391800041064692646471769085283158655529305540211039449073769792933545,
  91739143947132659219997862702051301296603476376844701959473802639302641138720520213633760210375476759860035663966173981253329565384883506857035527772576086902014271823738908073387447268852433519759456253752972183796873723340616696854926955827221744642202727407309110197953623059128151722374152949352150907518578755946887741855441914550491698395981543041542420798209448203655024653178145538430733956,
  2711174568642274010494405223714668441732086042988261974861850544033537856028369422574283169470570884101313720490589845488428627980828755347381884239592482287162148040726190676508628853057528254187906012614981263670177597866528152552843206353517782185025341941286785143285496736430331062321320717968936167763911137042027955880937897744073243478968548604192285487290718663846477027699795232098064723044690546502080878323318516437457993319753648034616977033100215848894441386014260369514780142283923027936022043002381051198804038658567604673158750355315555970405023891900795661954957735223690411191920202393892356336438857695158030310219406605093014854408007994361567514334,
  526239832807208941461287868281876406291674175227043021108150787022409504893921255755379393759806513054223831753594065475169985081806232192309357248005863413488081448230575643961918484733190761379619965012445879553170824871290372554808313200828353787254242134151957917157952999114938029559596976261262277672939974439050911815475366019746118295437063146084214316666258567344075661794000967825184348246841942459535354917775366801918409975665400206246034070,
]
def cpl3WayChunk_29 : List Nat := [
  5793353747249288710,
  6239929121282592365620508169,
  8165054839943761391263778547272575401920243873190009726943197337754562268292400820780011038,
  8977572737946872231619756677020687824641759459849898579404019240637897136362344970903536820414938353186,
  35526826712486371086766466970096023432868366610109722524952986504096013828126110964044320807073227919231957895150882455362437418057679745099785343914844362017925888178135943537736008094820735248092940071683639191832151798862500234250499840167418788704187233813094867495696363100,
  8561680687210182740535471935319610068803031815081814493035523029758022332616413689084113542887968,
  33881022746435520332756700162114543718392040605256484764335172738374267943766341755906448182530997693734471214004623472652628107166952385182777722921269410358347545657791830397311073671419471463907577407492856365878272126754465357916365454792892169297120088176849922821722,
  250742583806101224249609579656765812575385379742066758253523839634714538009355021077695172126,
  3582707963984328930269101916530073327050932013734894971115202024074238718198829680312502172535808012959338383232689321185536799542205551651951192906051745211645309627415376441617701878216233495108105712984884319824224419234437560159447161667395943844261332393233074435934496097400017052058233389601517118721364004428076146233139796753150818649660857580469050041413572802674866630781057664,
  29387102282099742849526700828187089029638866241386187410167978602382907285948702964431456432691006743793904794044860283839784878234644550605439975617482075233132488055440157104327121147376372624106708657622108287196140468246755982431074094845138421419604,
  33881022746435520332756700162114543718392040605256484764335172738374267943766341755906448182530997693734471214004623472652628107166952385182777722921269410359815827554920882767358394000103512201126449530620206152556656338932509014876052445017279346195769400788897733021274,
  16632510457709461008305485250092672713094235783494707199311174047685016581857925253264030119020002172703038589002522327067757835864566034975161458978332308903919632268557981921065532,
  1866226290011093188533283376188872381965363903425246966353464867638979773403008851939354282640453067457843749612689658232926568390523211314379974966252315619625095804325560633879708321864807861465509096162637060721697130343725272987171835760541427282538448571074541488403160698512772150598906872386953274210918,
  186875936658437336090281629536685677380993990409295419759102818592502611634252913574396978383973741376794898154738746095153223931979957960654611689479844157693510585987788472589998732960234567241744210065758800642821356171306642121375895920920971101453665599614222228815013381097830259659947842080263901654598506120791128750482410010958122540317920293689523571469973923765489740272572500781274409365701614439895374850365088025257197104302162224550838566702875215212052576635845123550997154,
  426344695726885299887966333758128809288005644250075899285993775564259274247331603963766805633099436317412681066309714102032657748334532772266002221725718763271676789539621179217516873899748255409173070364677424101399826355548000269904092882807611735092011247906567054149440244569260041836550389652707336738899017209867000774705243504199592387726607952132972111062115583545450920117439137678346364780226971309805314986059899269936778896,
  96195464603508575273292457081823731835169223484375782678333050090439361313431574573359770579584076574576863735613612957763103104437946785606999494957891005742684244309748563497064381793338590937200482765715985199764932719252362742340757077405203059116497665329257915501096847849836953902562103915255032634457864965461232914290524883724401321621585251358406850223640011236359993693653781549922687209454214,
  506001216927041231666843042948975472590092040602361552647966107633782483527083520700527085414582045924306499510247038576081100424517455329135521322605792349546257553268072281612636236321748788956176333180008614480615392861305806253486328076535673126714419759390398500723075140812946769399039588996985313228932533130733883591017491342142263690068027725924831286787664566055786725946672566627228851339996433574718567438814830253562603557723422703347736021876242195860510723827915151710417151295454431754014090480319148641853350139673264562350396586890437778849182950760880862560819202457382261927147698393766939332300,
  3248055293596931930299812269026899482054044595613592071493102019301742995002885863843686698519537831079720977859066424499057965074883294410168662007505845809100630602316910747338409961320419427368634969008785779925118234175054314155617837322266893151312685469264183214497855704857191635651741508098973044929584438957603428348080893647762222612511009247157226614428163308295281229360829392778816792513456467677954255498,
  17440451285703155786138002476697897638657553231084821297918748473512702408962277027695791469176578162168528396163512295936030348685057229442294306487078182834172596353950403691692455458366,
  215453292731038721616025387048309707054093877367313164919743578687749581778566556969082000016081403478169176804163462081760131878371920822898256207567587335099244485351843124463624645537428106252768315568590263617027043081533814348242523095332434875701371058319167222129734432917416824402024644273386023049054363177206406578657615380211535102024232927594679458988558619014493689638009155847024632889811803737015292001594294996031799543861160647990400393638769211607160227150578766070162926648648450935986856,
  59862584588858453833438517179508087737923314832549827996958328137178787785038366559476232078816548298712707942067199492548111904071390567930644772344254568688536765990705854500478066137290963484889363328598393087129414162272590699880765616039294422838223139907251174347036219662294180448685345020050094140808651307962237810642002922745013871218,
  13120737475467204008332721113518026151241173088467178725782747601090426354882830141259156393733510377123740755189603942314514476875921659488634770820658,
  39789199346372681469151249603726899970293850952082758621747433535026655010596447707971174229259745358326812586774356568633261784315436,
  15861998040875874527171620208445573071429181738199589626175792225980044644111028393471490342213073441585519175766586142214665222806789911419211857178745155306307312345805765178,
  2405567109933097954367720042476917799197717689468487967546577195589945178912208499584671771919918836725631785338258906579467214286451501774003909393609060952965104114661920215304742988153974995276815112989198813045672951527101721918287197943957455271615460543190589701031448726130593411452449308326047381382770351523894409835,
  1080812039516364234123070971825042680535604201276378254129738645694747688205433680514790918268594952688610990635231515998979923904798077487748997330672852719289308756779049364289592729565871839405813666751057238244783926569268531615378849098358260202857963058240490932136221768073031667373060755699987207821018756274053595570239003265753214827187973509234311490283518915834696075840525874478568594507958342025363510846337364686009070262293415146003059715785215508737359507898436129457212149249010196322321138069581116536714937436981992592388507920247517528144572653496779607627762640335472202804539718953938271876277335705502656938533076602353223801546136345881886059380588123674840372156134281169349877158293228,
  583379684352419943421924984646513497940373522360426405721237927262141763741072163242398176979627158275311078776101471206409138057824077216436810581561630120350686720778996107092483835293345397206883614232252396304219752588602807143043772327729792676456787215405329552791733137423676686010427477302266042847303900429612600770548193727875503028450543480643295753880172747025237631413235604287689605710052896177511125588075846607092594800565410648426226288360129034740280392792908124192905042609687877920096477585153704319818418311201274318007807425523692924252517062046926391898365540199747980154840948286281001715669415759822673940178,
  467394863085964954639884066517897670582181546474347851745668324794289021267986733004011229439639508113501015665741947091733608027835906455313403682799367734091405999868285586950661145462851530200882845822404014371516844824663625739099182610683728167137333761395685909041788796183192670916281642466982651094422584527033592230327633050054208659173816139262149175573898112062987719101060129234412297669047424672626216340077013812786797409937,
]
def cpl3WayChunk_30 : List Nat := [
  5666376711199237,
  10350436668751118673200488080803156305244940453658944197829892787604496103109978005179454656487416041952444340162429718056,
  91799882045852033955212926224385969676,
  45035603206287642197553881047533870564666262396467080290050850959178947915313962706414906170464293909683280111574831878714762542163553696402213147353369922471430607043662020907834908351345477541572981104493258387056015496417498346137474362271839339770666361665192401250862556064174412629397137733333740949094,
  24760879542633975036901387904064878784063300643789566211618836609681603096,
  255536683793806216739897652535775931350917585197568604238300079156585174627751387928887657660670350638626,
  35526827307366372168440689629189419794056652369697423768247518089313536383402735573041359809445623437705316887696112062460202170100694264245416333589892993235914636035664726350690856386082343709738351887639229358374070286146181620138605971936777529741089605462254590097032744540,
  18287638647357472281605442085006034465551816313664956779751004803808618554344881043923425604993248373941895123590663316069029829454738670232964314597309163317475077911711998654589256995804548672,
  3182083897698654455749346962294475573297109617363260777192126148870555651447870886550097477872441243248980654130421649115533710576469374277720441407214964268175547370467782963048454794666704876878165564755182543720679095175574211537614354543453693086495566072032192327098783921535145193411716304156226725582502727387957849310442345783257084201577009690415076585002627721851,
  18287638647357472281605442085007391164169925256815769834878489989648588486042688539097282900368862344145319780180468442114348837718289999981595304358946209097051519793312300116901858537562040896,
  79571023335553314764663365519575345830678822681799034864355888300885882891918314738609198551029847044323323035457999617936661284563573307513710755146058543483202569915029572506054941702006428837299483840829037200191292054051093060520782777367949663198347928272736714191735272542101130035507372208581167279266452915766438347221340775474279607136853661033853092710967046180003521150,
  14772636853974195688282020855279939220400674123374346890457053092124987420648385641598592349605924820735082104941080351661282531119004732800413978369331421539740685879,
  1657541917064880355544150504155773601735791714362419716580512190197342702016499817520548882967948383056228100696118639796707022418441123181036522785671674657614978624598443554098733018755502987198643701705191465053787718580946795465511055099253769713508476054530530675282272222504051618052066913,
  134076909086069773350925411745817900778377664584781421645162233141582434075905495775380642139132085532787326034584780806347623438253152463684756836985844042076319063723573618018851832982134604859729651498575392198885151137587543959760664375324405295646206896449792415399479478862895942182556972400487752040738994530711115712530036890947006586901779679157035251564504461444757326528993818197440022383721880133268275581380985981622752606257451907732,
  32912854288327083037253048298736832150730163409663818499931539758433352491510863262757659688078963651954871844,
  100868255492088607825767911477030401432794403683095922051648707682537378467163538203178448838765345288319880433234178013246903032944613463136458400967697841552676577265339313214052547707714050176655924753789933864225854077616426638361159521328181078552730533548132836384007600508987268877452935699256253537096188250281347013680276555558177162506870202356697556338097549552137483346007418719780606481466644249224,
  1154407243253022408749717986583191286413233802666494241337101086770811376746279508881336370439134678876325681538828444244181196444571086382954666665395709221420843906558520156182765538828998978610889314351805752100819454513533177108104654668416142159254970922792308037730037790019084106346860354612695459068294365286334024110620943796705452598150595857051008780708181357759167957322372676551957839475906950420971041811785299156747374691263776835534169901533586598752313315114667224358739699360143259496146283578735182406862324536239948262091459750251129313704634,
  22003439722750001061746854680731535281180281406288626597279832245729276232145910589684460441819454577226194989827130307672366784716019249373114612213870829496818148599057585631288928057863818013130184481678539298159090254541702645328489564987336402457127483745317213601864294583052464068898217894981790309,
  121942238443871040864727662058569731422612045820188830035604966372884525293408536476370612814912903438367582300125917078839776831665379797840661190491180069156569788277441893084217509400606794536216242136059042290468101871454549659836820442678767462426322546287351430445317899357282768889829006779637338445083764037209437658275299529440551042928766273488520813442609203719856542432435924859465783511518710184152578651388181124590090896,
  26727414652708892734320113066434277587058888200920599308810814682826047679620911263512034539347263252710806880991996924082717838633643934174395069733720735896451195111185534950848726043120756491807909070579153197298578081457221742178084064848,
  813112605921408722117195547455394249212558262420374197991330119911245502933679940216037169773830955923545606871039128105026640459078386555978346178814309763433955946051941255634387514529645520594815386079080855595487394701772177039471202675165536466761013430946356943468920910454320738740455194628279041709728384925031590347140680652982606505707208596541336539260384835726997566610357301992631594367209193841012139469234737401383414095991242140955764394939142194214263324737865184061410602960249340866971418637955558285370247512035350711100245325972506698973644943810952776379081585289579832530177506471391492075603297203859330719814832318946356731037145478640484412528701152,
  13120737475467204008332721113518026427048014686060441189907281175468185736154461557660023455897184635945399959964643283423746838916083495391120472411698,
  848124495620161323215169312125668316800686617320373197006384636177851205245067093072042068372171595409898031422946590413142617132008217843508963014651748599756402348444290814184182008277077222470247787136701639552977121989229292925290370927629545505694668317755440404968699832512331124261929597022482318610266689357942424104116477685270956864644479731650581772594804350934941745715004133485632742486424263607556799180788708998849658324269932322350757096813627989237446072716668214752055123483558006215025067618153312164525,
  1080812039516364234123070971825042680535604201276378254049157053859850896831464228740273701628656434461033507944663684334767731133485870022003174020355272568082154763111953153348819026442346537052042580167358641786312409201760516250614789346809878633817319652236786161716406396381812786992178391511214485169463882534227286040529409922740034326307901517025456319510915742084073566045036862664771947287453306715399300605297628825284313181209729259574778023094823987161136651638259900537255113629393708665987620335929296487325818042391350487247258838101373244091908592803528274630982357583814689219501794375136392202093015496305713904958515285053995150713037164831032480703177557921239100645260444947063969099435756,
  2136572794182976368631194967730484712118615044456937794900299461522359559950431151151547989925844139170180633636294681724858447934468854056081629794058561480487682717443505189529367339099841234497048170650045418246841101541290550186047168374121567843473688468938744567743491776684011373046389533248798803781222,
  23182336108079664975770095921110635511006777215087256123444773075988253253097503748126888840078569567886237316864601921160160405774094611535819589558205442822697627072267544850121274392905174550970478009091430073507716806218,
  611717935899523094593588412700702537616325106574983987054742787355056391145223496174609441100667366857557428349540137817855129545934899408939279052952715421660236285603592745264266400742974101098424747452234763333353134273758688258078358554879855312948642886470714929476896093823719699679884117640511078473782686797466163766918413453235136252002915728633458454993449896095842304460506933066393754762651229116218361191643460156536303991009571560469296530514426962609966979090944158486491544696225575006862805107390094143066424398792175501661209343836822038176277923473569516043904831585367000700682937498169087121774233135126214688025611988,
  126819582689051326415158925985179158542175704947581738163929092138878687020845302302111404093315170440785481251371638657113925604793884254965228748415054463178031181306612890456648756977861585529922559691194203687846964936022738177623349771189068550750399879622183850348122,
]
def cpl3WayChunk_31 : List Nat := [
  6526543114796688498341416980724235,
  7426074116614255573280187079283291861356923503253719652041761344439293923908122,
  9413667311265379497142917977363644756411557567371567252797148879271123627658282240210146890114976606389811748,
  10350436668751118673189551827052025958864742850014058290951735686454240063407254122600647930274558777330847121421867421224,
  21992078862561803586662801194564379500263218719692984840723,
  226962167987393407688665594200273228998303651946571872100744186401564283730811070168696349,
  69016861093841338671178671979727390433127757543969226229898047763654579446432017996152704017084963107249896198239408037536620944414630801346141809988237777294977161140259047044194332053053023976027207062493960198421518739428467258484049998763897143069890321362462101793228335349964525541832758927095440462163294791894718868107830468118556034925974642954348405368,
  40959642507266509890205285331147494459648494516012390181895930872060882825307430959589382452720100582521967194686715598595312294901087021608331895673715163987470892560099894973001625860418735091270629270512502846881650194934640005655591134475588980325377081595316569706050337941971902954163157602,
  154580151756546995372956809042734976426008091833257804559135388282100663495413707344339344056997115422299251971336852544210353030918357469410776969242143431424105292622080682384052944484764205530430638902926331508209853227698162105061591946448570402923786878070101103007594183470860422646162590641942403195169704430911128345989726388629798308625395735921463373344987131896394268596601694314664527109788220862638522023886626364501131925810669919818004381184671051418,
  19175978982291508855156708039728710197360643545851904728804960395400158745860761963828384887476345766971151744707234331804231984432400000898894653843823125062741624919607410348516766286497319839459906,
  83436265365101152582671653163054237829749877171350422589956027500613921924398184436171401979775111804995673431226774737687675302861395770698158674980545983187549830897150409666852686732711836056763319426857289531472717863360501172298501933736269445809156648033527334719289105974437281053531835892078522559764948715926288557595784309925955961870037179256531176094406484689332632387461760,
  29387102282099742849526700828187089029638866241386187410167978602382907285948702964431456432691006743793904794044860283839784878234644550605439975617482075233132488055441300269755034688509168957672758188907169977417616051065797131009262429007537522875988,
  49517170920787528919566817667746557716825271219447433224852874241548477305546290237376571988417742664214423592156543607775901734129394857096977621240651339306379181176530202827500425746436668482170586432469614528917363938029803075876693944690253552488562710182716172708849449654941840485405472439019062800851258975468138,
  143963984918358731428572063863422481578822551108753670482118439839709710729981871270976824471671155988133807104231818185262841799372148296944702545671324734789759585690195289087488088772360670480774187785394782561889765197028797855679988969630890956983313595491132026203859332760715251668191732887887902202492111332530093233027460545796636263930980907870598471301758015709317743860245095181043577784660453782324087177993194367193713100835695590224440359575,
  34511629098236859422870652372896272731599425148137480574502735563583814357384387761352697894867076473659007404346918,
  102798732409319688980542722063822942556352717656288365941833041427240486552968621251766532314993417911674833185682796372114266853955886091491339262062091206459865737108274892078565145760164655009300754871669177507122425220112425947441901977589712472045696815733498249372748534417482377051298414790696165342643623620310617586281592851819299935295898941143595208199480118388769733126270193416711913775253183754212249163383286346107546794964031681232192613829529352271077486834167995774690258353435503270,
  1210483729501281225277144287499456378544405745193521924863783660474171579991410256664955030918684475637083078043477125843439253749578321950210257943390782948530458493305319369859861699251302520878181587840028986286364930336527846095368951492805903220584291812987746022459716604538864943890818976861822000894460989074037145025085161602732261523242724152994002401275455988388285206308058228176447179896752709355560264186401969751434155338750194822228715120572240162871150810649374241635022365532483908061916363834383452330340441636731399957353242702345468966129721424572,
  1427885397261716254781876123818892294831681336871839954016735766477517102232941303783218755405282202743818831276864558816104895490948732885545418110833780086259116424017104250332603366268350013143250598138981037866482459520951708647831889401635246694586585327140352878618460830300,
  108306464635773239337559614322410200968438017295082458378279147812936611655317641546121809894487689474800246980491206975152153574684436952182996441332800747009707887504818562515589439066416228151205063078118799682474905906785655726875479525509475797685541339532157172738385053063299395938860142844750578956588572798489023137480646434341259125958570906690177804991933999651948765603425006584595443392088318809520845191819,
  47223255313717773846937077472320290374900101821768925044794223629171245664809187140275577963893416613606157703734638082824920382724496919827316116044254221567349309717597492369784666742065365358801459905902368038212085591903908864842885973556764409873890280349691553152345747765148247605471644019924127646272560744,
  852610363866647072202760438368587480262307492575706295032956971816054164484175584899198673170186039551407419493652428872970399331044283285050967265864684807833227242227732439744621123277428503474988334654662403170887451446594735420034483733113875780179797863155776120582217435045396245276497581718703811863410427612041327607504342547388521724106334330387278622155068216057395173746871990600959685216565004332407586023602532920022615507895398461907719663401048671877999443449071862597811911225700155237817823406466756945814802504474745617157501566365552663946242584555545372909963472833667151438525385277240405836804235619911916829410857285843761048141419158373758814693027885002466,
  401007440324264626357312794643574595311880245196220379656438633569564355598058050622545374100260975095027584273549710172280250714130703131898241363894323818530357,
  594237776634396052049815309716445890462669903966797635628019021600441879860381904413817765045025924246448592830334232327480362659559554864120589030473198327346675519474930252595180536936522328559604510113815158213757491724983560996815946266489032818649257896062236467890285955075454560630949433125405450429261029675610335157076016457656318309501039647413218734672993549031613335602089743520676338297055741022076323010035834286795099512513675881457985394413224588661744250916510,
  169962674279702092546520104154688881080315911430768710196524029545141595346211469794995766596168852241650662498175925884057680396714965694271348360406670529609080950362406558012154698383174437418489429189391144098367106995895641876988801913373028632214800510519825435201335559168369778068239997188640467441766358323680244998141316763302757870730209003972203444228235313920171151687636568548213300156411522073845913942922010629467458084645534209249538486916285016536091095731870,
  46655165111934208408660102628905946398358971006752953071322518596464717606357417724401421237289422938331467208225885818039115801357272131960522988068937532121947194948403873878994205591706051457200218196577807577154974930562755426875960181228738288589356055184928721349582793538478198637982000937114652246141304409934830283801627267507946441513294230279962010150341907646377803050778556585432320910990356347655543616862352099489779658242425924504155762838225117773042298018377054917599607692908453712715599739593891704768120666746128269115097081551897839246359681005693030730689266992799502899141028873584342045505773584022685975496696465102924727723846482239665381207774,
  72369424138335775538026347775491486904729768536495572250067303071014722175414537446085556742117298762161873797829091473240331341863064775866788396376588963009406436479862377078190767771461774976302270402500510738421918671985478819457438760765625706938418584461938847108266200748793476413243448547197751279393660214921651121695106526281227048900183914562060706567425658,
  4931140749104545301116058715360809205959688992727403611709907084571130696761625434657358079003331443801547630781839712113329232473488278980467432071908635033780615288529079334614630244582431235932146591908592151711579800657515223924666208778197528220113184844002933892963096886639522085110826970024385068565012963638161281578757797692969470025406474916897038638854771078663122757973722995694496353545917709095817966331625398993015550070615895581052732689199338999797355816936927556323484383387495142401301052087083399061415818242403370327291769137224299249870022919211086709046104732265001808827025186786818255023065331694536740851867636847017836811404894344281756271770843748053104625824725438398406594560717215383383108285268640057293676723766891802833734199026037756478449530443958215962100920192928291509887761817824286925419478796445678453244683468946259473208075156381413175264865430350282873638700,
  503598994556746282078263829095421132747285254826706806546026241588805933686072899559488739195779396658615761492029569438750447847475030899337702067819834985135099291089376047427117639390407750461029448009938825306791550251451389668600986299996182112375749864880238719305203321462332610718393330376007497252935974714139436583869332944940289458568024308112122751991647689366596815507500896574525752447336666871196810881418085811906667955426338165174293024462529998497309967073977909291432762127875730777187132285076812229709411833091887489341957828050804805497141872525582362751432272237768044734190387724653418119063430774512092897100687751659747153833588503022023975461339626675360401859059096113647337,
]
def cpl3WayChunk : Fin 32 → List Nat
  | ⟨0, _⟩ => cpl3WayChunk_0
  | ⟨1, _⟩ => cpl3WayChunk_1
  | ⟨2, _⟩ => cpl3WayChunk_2
  | ⟨3, _⟩ => cpl3WayChunk_3
  | ⟨4, _⟩ => cpl3WayChunk_4
  | ⟨5, _⟩ => cpl3WayChunk_5
  | ⟨6, _⟩ => cpl3WayChunk_6
  | ⟨7, _⟩ => cpl3WayChunk_7
  | ⟨8, _⟩ => cpl3WayChunk_8
  | ⟨9, _⟩ => cpl3WayChunk_9
  | ⟨10, _⟩ => cpl3WayChunk_10
  | ⟨11, _⟩ => cpl3WayChunk_11
  | ⟨12, _⟩ => cpl3WayChunk_12
  | ⟨13, _⟩ => cpl3WayChunk_13
  | ⟨14, _⟩ => cpl3WayChunk_14
  | ⟨15, _⟩ => cpl3WayChunk_15
  | ⟨16, _⟩ => cpl3WayChunk_16
  | ⟨17, _⟩ => cpl3WayChunk_17
  | ⟨18, _⟩ => cpl3WayChunk_18
  | ⟨19, _⟩ => cpl3WayChunk_19
  | ⟨20, _⟩ => cpl3WayChunk_20
  | ⟨21, _⟩ => cpl3WayChunk_21
  | ⟨22, _⟩ => cpl3WayChunk_22
  | ⟨23, _⟩ => cpl3WayChunk_23
  | ⟨24, _⟩ => cpl3WayChunk_24
  | ⟨25, _⟩ => cpl3WayChunk_25
  | ⟨26, _⟩ => cpl3WayChunk_26
  | ⟨27, _⟩ => cpl3WayChunk_27
  | ⟨28, _⟩ => cpl3WayChunk_28
  | ⟨29, _⟩ => cpl3WayChunk_29
  | ⟨30, _⟩ => cpl3WayChunk_30
  | ⟨_, _⟩ => cpl3WayChunk_31

def W_Cpl3Way (w : Word) : Prop :=
  ∃ (c : Fin 32) (v : Nat), v ∈ cpl3WayChunk c ∧ w = decWord (unpack55Word v)

def B_Cpl3Way (w : Word) : Prop :=
  ∃ (c : Fin 32) (v : Nat), v ∈ cpl3WayChunk c ∧ w = invWord (decWord (unpack55Word v))

theorem Cpl3Way_inv_iff (w : Word) : B_Cpl3Way w ↔ W_Cpl3Way (invWord w) := by
  constructor
  · rintro ⟨c, v, hm, rfl⟩; exact ⟨c, v, hm, invWord_invWord _⟩
  · rintro ⟨c, v, hm, heq⟩; exact ⟨c, v, hm, by rw [← invWord_invWord w, heq]⟩

def checkCpl3WayPacked (v : Nat) : Bool := checkJointPair m4_15 cpl3WayPairOpNat v

section
set_option maxRecDepth 8192

private theorem cpl3WayChunk_0_ok : cpl3WayChunk_0.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_1_ok : cpl3WayChunk_1.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_2_ok : cpl3WayChunk_2.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_3_ok : cpl3WayChunk_3.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_4_ok : cpl3WayChunk_4.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_5_ok : cpl3WayChunk_5.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_6_ok : cpl3WayChunk_6.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_7_ok : cpl3WayChunk_7.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_8_ok : cpl3WayChunk_8.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_9_ok : cpl3WayChunk_9.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_10_ok : cpl3WayChunk_10.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_11_ok : cpl3WayChunk_11.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_12_ok : cpl3WayChunk_12.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_13_ok : cpl3WayChunk_13.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_14_ok : cpl3WayChunk_14.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_15_ok : cpl3WayChunk_15.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_16_ok : cpl3WayChunk_16.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_17_ok : cpl3WayChunk_17.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_18_ok : cpl3WayChunk_18.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_19_ok : cpl3WayChunk_19.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_20_ok : cpl3WayChunk_20.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_21_ok : cpl3WayChunk_21.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_22_ok : cpl3WayChunk_22.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_23_ok : cpl3WayChunk_23.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_24_ok : cpl3WayChunk_24.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_25_ok : cpl3WayChunk_25.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_26_ok : cpl3WayChunk_26.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_27_ok : cpl3WayChunk_27.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_28_ok : cpl3WayChunk_28.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_29_ok : cpl3WayChunk_29.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_30_ok : cpl3WayChunk_30.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_31_ok : cpl3WayChunk_31.all checkCpl3WayPacked = true := Eq.refl true
private theorem cpl3WayChunk_all_ok (c : Fin 32) : (cpl3WayChunk c).all checkCpl3WayPacked = true := by
  rcases c with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact cpl3WayChunk_0_ok
  | 1, _ => exact cpl3WayChunk_1_ok
  | 2, _ => exact cpl3WayChunk_2_ok
  | 3, _ => exact cpl3WayChunk_3_ok
  | 4, _ => exact cpl3WayChunk_4_ok
  | 5, _ => exact cpl3WayChunk_5_ok
  | 6, _ => exact cpl3WayChunk_6_ok
  | 7, _ => exact cpl3WayChunk_7_ok
  | 8, _ => exact cpl3WayChunk_8_ok
  | 9, _ => exact cpl3WayChunk_9_ok
  | 10, _ => exact cpl3WayChunk_10_ok
  | 11, _ => exact cpl3WayChunk_11_ok
  | 12, _ => exact cpl3WayChunk_12_ok
  | 13, _ => exact cpl3WayChunk_13_ok
  | 14, _ => exact cpl3WayChunk_14_ok
  | 15, _ => exact cpl3WayChunk_15_ok
  | 16, _ => exact cpl3WayChunk_16_ok
  | 17, _ => exact cpl3WayChunk_17_ok
  | 18, _ => exact cpl3WayChunk_18_ok
  | 19, _ => exact cpl3WayChunk_19_ok
  | 20, _ => exact cpl3WayChunk_20_ok
  | 21, _ => exact cpl3WayChunk_21_ok
  | 22, _ => exact cpl3WayChunk_22_ok
  | 23, _ => exact cpl3WayChunk_23_ok
  | 24, _ => exact cpl3WayChunk_24_ok
  | 25, _ => exact cpl3WayChunk_25_ok
  | 26, _ => exact cpl3WayChunk_26_ok
  | 27, _ => exact cpl3WayChunk_27_ok
  | 28, _ => exact cpl3WayChunk_28_ok
  | 29, _ => exact cpl3WayChunk_29_ok
  | 30, _ => exact cpl3WayChunk_30_ok
  | 31, _ => exact cpl3WayChunk_31_ok
  | _ + 32, h => omega

private theorem h7_W_in_Cpl3Way : ∀ i : Fin 7, W_Cpl3Way (cpl3WayH7U i ++ cpl3WayH7V i)
  | ⟨0, _⟩ => ⟨⟨8, by decide⟩, cpl3WayChunk_8[1]'(by decide), List.getElem_mem (l := cpl3WayChunk_8) (n := 1) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨1, by decide⟩, cpl3WayChunk_1[2]'(by decide), List.getElem_mem (l := cpl3WayChunk_1) (n := 2) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨12, by decide⟩, cpl3WayChunk_12[3]'(by decide), List.getElem_mem (l := cpl3WayChunk_12) (n := 3) (by decide), by rfl⟩
  | ⟨3, _⟩ => ⟨⟨3, by decide⟩, cpl3WayChunk_3[7]'(by decide), List.getElem_mem (l := cpl3WayChunk_3) (n := 7) (by decide), by rfl⟩
  | ⟨4, _⟩ => ⟨⟨18, by decide⟩, cpl3WayChunk_18[10]'(by decide), List.getElem_mem (l := cpl3WayChunk_18) (n := 10) (by decide), by rfl⟩
  | ⟨5, _⟩ => ⟨⟨27, by decide⟩, cpl3WayChunk_27[12]'(by decide), List.getElem_mem (l := cpl3WayChunk_27) (n := 12) (by decide), by rfl⟩
  | ⟨6, _⟩ => ⟨⟨11, by decide⟩, cpl3WayChunk_11[28]'(by decide), List.getElem_mem (l := cpl3WayChunk_11) (n := 28) (by decide), by rfl⟩

private theorem h7_B_in_Cpl3Way : ∀ i j : Fin 7, Cpl3WayH7Edge i j → B_Cpl3Way (cpl3WayH7U i ++ cpl3WayH7V j) := by
  intro i j h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨10, by decide⟩, cpl3WayChunk_10[17]'(by decide), List.getElem_mem (l := cpl3WayChunk_10) (n := 17) (by decide), by rfl⟩
  · exact ⟨⟨6, by decide⟩, cpl3WayChunk_6[1]'(by decide), List.getElem_mem (l := cpl3WayChunk_6) (n := 1) (by decide), by rfl⟩
  · exact ⟨⟨8, by decide⟩, cpl3WayChunk_8[2]'(by decide), List.getElem_mem (l := cpl3WayChunk_8) (n := 2) (by decide), by rfl⟩
  · exact ⟨⟨6, by decide⟩, cpl3WayChunk_6[1]'(by decide), List.getElem_mem (l := cpl3WayChunk_6) (n := 1) (by decide), by rfl⟩
  · exact ⟨⟨15, by decide⟩, cpl3WayChunk_15[2]'(by decide), List.getElem_mem (l := cpl3WayChunk_15) (n := 2) (by decide), by rfl⟩
  · exact ⟨⟨15, by decide⟩, cpl3WayChunk_15[2]'(by decide), List.getElem_mem (l := cpl3WayChunk_15) (n := 2) (by decide), by rfl⟩
  · exact ⟨⟨26, by decide⟩, cpl3WayChunk_26[0]'(by decide), List.getElem_mem (l := cpl3WayChunk_26) (n := 0) (by decide), by rfl⟩
  · exact ⟨⟨17, by decide⟩, cpl3WayChunk_17[10]'(by decide), List.getElem_mem (l := cpl3WayChunk_17) (n := 10) (by decide), by rfl⟩
  · exact ⟨⟨26, by decide⟩, cpl3WayChunk_26[0]'(by decide), List.getElem_mem (l := cpl3WayChunk_26) (n := 0) (by decide), by rfl⟩
  · exact ⟨⟨8, by decide⟩, cpl3WayChunk_8[17]'(by decide), List.getElem_mem (l := cpl3WayChunk_8) (n := 17) (by decide), by rfl⟩
  · exact ⟨⟨10, by decide⟩, cpl3WayChunk_10[17]'(by decide), List.getElem_mem (l := cpl3WayChunk_10) (n := 17) (by decide), by rfl⟩
  · exact ⟨⟨0, by decide⟩, cpl3WayChunk_0[16]'(by decide), List.getElem_mem (l := cpl3WayChunk_0) (n := 16) (by decide), by rfl⟩
end

/-- `[机证]` 12TH GLOBAL UNFILTERED ATLAS FAMILY `Cpl_3way_L5R3_B3_N5(2772)` (`1,816` WORDS):
    Over EVERY `[OrderedFieldK K]`, `(W_Cpl3Way, B_Cpl3Way)` is `P_d`-sound and satisfies
    EXACT `r_K = 3 < 4 = r_+ = r_NFA` (closing the 12th family decisively as Side A and
    completing 12 / 12 pure-kernel machine certification of the Global Unfiltered Atlas)! -/
theorem theorem_Cpl3Way_exact_rK_3_vs_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utCpl3Way.isClosed 0 = true ∧
    utCpl3Way.astSize = 79 ∧
    (∀ w, B_Cpl3Way w ↔ W_Cpl3Way (invWord w)) ∧
    (∀ w, W_Cpl3Way w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Cpl3Way w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Cpl3Way B_Cpl3Way) ∧
    SignedPromiseCertifies (cpl3WayRep3 K) W_Cpl3Way B_Cpl3Way ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_Cpl3Way B_Cpl3Way) ∧
    NonNegPromiseCertifies (nfaToNonNeg K cpl3WayNFA4) W_Cpl3Way B_Cpl3Way ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_Cpl3Way B_Cpl3Way) ∧
    NFAPromiseCertifies cpl3WayNFA4 W_Cpl3Way B_Cpl3Way := by
  have hlb := theorem_Cpl3WayH7_universal_lower_bounds K W_Cpl3Way B_Cpl3Way cpl3WayH7U cpl3WayH7V h7_W_in_Cpl3Way h7_B_in_Cpl3Way
  have hnfa : NFAPromiseCertifies cpl3WayNFA4 W_Cpl3Way B_Cpl3Way := by
    constructor
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointPair_sound m4_15 cpl3WayPairOpNat (List.all_eq_true.mp (cpl3WayChunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      exact (evalNfa4Nat_iff m4_15 (fun k => (cpl3WayPairOpNat k).2) (unpack55Word v) hpd.1).mp hc.2.2.2.1
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointPair_sound m4_15 cpl3WayPairOpNat (List.all_eq_true.mp (cpl3WayChunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff m4_15 (fun k => (cpl3WayPairOpNat k).2) (invWordNat (unpack55Word v)) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2.2.2.2] at ht; cases ht
  refine ⟨utCpl3Way_isClosed, utCpl3Way_astSize, Cpl3Way_inv_iff, ?_, ?_, hlb.1, ?_, hlb.2.1,
    theorem_nfa_compiles_to_nonneg K cpl3WayNFA4 W_Cpl3Way B_Cpl3Way hnfa, hlb.2.2, hnfa⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointPair_sound m4_15 cpl3WayPairOpNat (List.all_eq_true.mp (cpl3WayChunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointPair_sound m4_15 cpl3WayPairOpNat (List.all_eq_true.mp (cpl3WayChunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩
  · constructor
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointPair_sound m4_15 cpl3WayPairOpNat (List.all_eq_true.mp (cpl3WayChunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      unfold cpl3WayRep3 cpl3WayMatOp
      rw [intMat3Rep_eval_decWord K (fun k => (cpl3WayPairOpNat k).1) (unpack55Word v) hpd.1]
      exact OrderedFieldK.intCast_ne_zero_of_ne_zero (intNeZero_true hc.2.1)
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointPair_sound m4_15 cpl3WayPairOpNat (List.all_eq_true.mp (cpl3WayChunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      unfold cpl3WayRep3 cpl3WayMatOp
      rw [← decWord_invWordNat hpd.1,
          intMat3Rep_eval_decWord K (fun k => (cpl3WayPairOpNat k).1) (invWordNat (unpack55Word v)) (invWordNat_ge_one hpd.1),
          intEqZero_true hc.2.2.1]
      rfl

end Track59ECpl3Way
