/-!
# Sprint 58E: Decisive Settlement of `Cpl_H7jK1_n4e1` (`r_K = 3 < 4 = r_+ = r_NFA`)
# and 8th Family `Cpl_n4e1_n5e1` (`r_K = 3 < 4 = r_+ = r_NFA`) — Pure-Kernel Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  clean standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
* **Pillar 1 — `Cpl_H7jK1_n4e1(1959)` (`1,382` unfiltered words) CLOSED**:
  - Machine-proves `theorem_CplH7jK1_exact_rK_3_vs_rplus_rNFA_4`: over EVERY `[OrderedFieldK K]`,
    EXACT `r_K = 3 < 4 = r_+ = r_NFA` (refuting gap-2 on `Cpl_H7jK1_n4e1` via our `70`-custom
    4-state NFA4 found by native Rust CDCL `nfa4_cdcl.rs`).
  - Machine-proves `theorem_CplH7jK1_X64_rank3_in_4_states`: `cplH7NFA4` simultaneously obeys
    `HasBoolTri3` and `¬ HasBoolRankLe2` on all 64 positions of `cplX64` (including `.pos 164`
    and `.pos 52`) inside 4 states.
* **Pillar 2 — 8th Family `Cpl_n4e1_n5e1(1998)` (`1,248` unfiltered words) CLOSED as Side A**:
  - Machine-proves `theorem_CplN4E1N5E1_exact_rK_3_vs_rplus_rNFA_4`: over EVERY `[OrderedFieldK K]`,
    EXACT `r_K = 3 < 4 = r_+ = r_NFA` via our compact `max_digits = 11` `M_3(Z)` WFA3
    (`204` active + `231` zero) and `71`-custom 4-state NFA4.
  - Machine-proves `theorem_fam8_M123_left_kernel`: explicit rank-2 left-kernel collapse on
    `M[123]` resolving the `P_123` coupling obstruction.
-/

namespace Track58E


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
-- SECTION 2 (PILLAR 1 — CROWN JEWEL): EXACT `ω = 3 < 4 = r_K = r_+ = r_NFA`
--   ON ENTIRE UNFILTERED `E2_Full_1681` (`950` WORDS!)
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


-- ============================================================================
-- SECTION 4 (PILLAR 1): UNIVERSAL 3x3 UPPER-TRIANGULAR BOOLEAN-RANK >= 3
--   OBSTRUCTION THEOREM AT EVERY CUT & EVERY LETTER OF A HANKEL BOTTLENECK `X`
-- ============================================================================

/-- A Boolean relation `M` on `Fin k` embeds a `3 x 3` upper-triangular fooling set
    (3 pairwise distinct sources `u0, u1, u2` and 3 pairwise distinct targets `v0, v1, v2`
    with diagonal hits `M u_i v_i` and strictly upper-triangular misses `¬ M u_i v_j` for `i < j`). -/
def HasBoolTri3 {k : Nat} (M : Fin k → Fin k → Prop) : Prop :=
  ∃ (u0 u1 u2 v0 v1 v2 : Fin k),
    u0 ≠ u1 ∧ u0 ≠ u2 ∧ u1 ≠ u2 ∧
    v0 ≠ v1 ∧ v0 ≠ v2 ∧ v1 ≠ v2 ∧
    M u0 v0 ∧ M u1 v1 ∧ M u2 v2 ∧
    ¬ M u0 v1 ∧ ¬ M u0 v2 ∧ ¬ M u1 v2

/-- A Boolean relation `M` on `Fin k` has Boolean (Schein / biclique-cover) rank `<= 2`
    iff it is a union of at most 2 combinatorial rectangles `(a1 x b1) ∪ (a2 x b2)`. -/
def HasBoolRankLe2 {k : Nat} (M : Fin k → Fin k → Prop) : Prop :=
  ∃ (a1 a2 b1 b2 : Fin k → Prop),
    ∀ u v : Fin k, M u v ↔ (a1 u ∧ b1 v) ∨ (a2 u ∧ b2 v)

/-- Pure pigeonhole proof: a `3 x 3` upper-triangular Boolean fooling set CANNOT be covered
    by 2 Boolean rectangles (`boolRank(M) >= 3`). -/
theorem theorem_boolTri3_not_rank_le_2 {k : Nat} {M : Fin k → Fin k → Prop}
    (htri : HasBoolTri3 M) : ¬ HasBoolRankLe2 M := by
  rcases htri with ⟨u0, u1, u2, v0, v1, v2, _, _, _, _, _, _, h00, h11, h22, h01, h02, h12⟩
  rintro ⟨a1, a2, b1, b2, hcov⟩
  rcases (hcov u0 v0).mp h00 with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
  · rcases (hcov u1 v1).mp h11 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
    · exact h01 ((hcov u0 v1).mpr (Or.inl ⟨ha0, hb1⟩))
    · rcases (hcov u2 v2).mp h22 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
      · exact h02 ((hcov u0 v2).mpr (Or.inl ⟨ha0, hb2⟩))
      · exact h12 ((hcov u1 v2).mpr (Or.inr ⟨ha1, hb2⟩))
  · rcases (hcov u1 v1).mp h11 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
    · rcases (hcov u2 v2).mp h22 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
      · exact h12 ((hcov u1 v2).mpr (Or.inl ⟨ha1, hb2⟩))
      · exact h02 ((hcov u0 v2).mpr (Or.inr ⟨ha0, hb2⟩))
    · exact h01 ((hcov u0 v1).mpr (Or.inr ⟨ha0, hb1⟩))

theorem theorem_boolTri3_dim_ge_3 {k : Nat} {M : Fin k → Fin k → Prop}
    (htri : HasBoolTri3 M) : 3 ≤ k := by
  rcases htri with ⟨u0, u1, u2, _, _, _, h01, h02, h12, _⟩
  have hn01 : u0.val ≠ u1.val := fun h => h01 (Fin.ext h)
  have hn02 : u0.val ≠ u2.val := fun h => h02 (Fin.ext h)
  have hn12 : u1.val ≠ u2.val := fun h => h12 (Fin.ext h)
  have l0 := u0.isLt; have l1 := u1.isLt; have l2 := u2.isLt
  omega

/-- `[机证]` UNIVERSAL HANKEL BOTTLENECK RANK-3 THEOREM (FOR EVERY `k : Nat` AND EVERY `PromiseSafeNFA k`):
    Given prefixes `P0, P1, P2`, a shared middle factor `X`, and tails `T0, T1, T2` satisfying:
      `W (P0 ++ X ++ T2)`, `W (P1 ++ X ++ T0)`, `W (P2 ++ X ++ T1)` and
      `B (P0 ++ X ++ T0)`, `B (P0 ++ X ++ T1)`, `B (P1 ++ X ++ T1)`,
    EVERY certifying NFA `A : PromiseSafeNFA k` satisfies:
    1. At EVERY cut `X = L ++ R`, there exist 3 strictly pairwise distinct active states `q0, q1, q2 : Fin k`
       separating the three paths (hence `3 <= k`);
    2. For EVERY letter occurrence `X = L ++ a :: R`, the transition relation `A.trans · a ·` embeds a
       `3 x 3` upper-triangular Boolean fooling set (`HasBoolTri3`) and therefore CANNOT have
       Boolean rank `<= 2` (`¬ HasBoolRankLe2`). -/
theorem theorem_hankel_block_cut_rank3 {k : Nat} (A : PromiseSafeNFA k) (W B : Word → Prop)
    (P0 P1 P2 X T0 T1 T2 : Word)
    (hcert : NFAPromiseCertifies A W B)
    (hW02 : W (P0 ++ X ++ T2)) (hW10 : W (P1 ++ X ++ T0)) (hW21 : W (P2 ++ X ++ T1))
    (hB00 : B (P0 ++ X ++ T0)) (hB01 : B (P0 ++ X ++ T1)) (hB11 : B (P1 ++ X ++ T1)) :
    (∀ L R : Word, X = L ++ R →
      ∃ q0 q1 q2 : Fin k, q0 ≠ q1 ∧ q0 ≠ q2 ∧ q1 ≠ q2 ∧
        (∃ s0 f0, A.init s0 ∧ nfaRun A s0 (P0 ++ L) q0 ∧ nfaRun A q0 (R ++ T2) f0 ∧ A.accept f0) ∧
        (∃ s1 f1, A.init s1 ∧ nfaRun A s1 (P1 ++ L) q1 ∧ nfaRun A q1 (R ++ T0) f1 ∧ A.accept f1) ∧
        (∃ s2 f2, A.init s2 ∧ nfaRun A s2 (P2 ++ L) q2 ∧ nfaRun A q2 (R ++ T1) f2 ∧ A.accept f2)) ∧
    (∀ L R : Word, ∀ a : SignedLetter, X = L ++ a :: R →
      HasBoolTri3 (fun u v => A.trans u a v) ∧ ¬ HasBoolRankLe2 (fun u v => A.trans u a v)) := by
  have hcut : ∀ L R : Word, X = L ++ R →
      ∃ q0 q1 q2 : Fin k, q0 ≠ q1 ∧ q0 ≠ q2 ∧ q1 ≠ q2 ∧
        (∃ s0 f0, A.init s0 ∧ nfaRun A s0 (P0 ++ L) q0 ∧ nfaRun A q0 (R ++ T2) f0 ∧ A.accept f0) ∧
        (∃ s1 f1, A.init s1 ∧ nfaRun A s1 (P1 ++ L) q1 ∧ nfaRun A q1 (R ++ T0) f1 ∧ A.accept f1) ∧
        (∃ s2 f2, A.init s2 ∧ nfaRun A s2 (P2 ++ L) q2 ∧ nfaRun A q2 (R ++ T1) f2 ∧ A.accept f2) := by
    intro L R hX
    have heq02 : P0 ++ X ++ T2 = (P0 ++ L) ++ (R ++ T2) := by rw [hX]; simp [List.append_assoc]
    have heq10 : P1 ++ X ++ T0 = (P1 ++ L) ++ (R ++ T0) := by rw [hX]; simp [List.append_assoc]
    have heq21 : P2 ++ X ++ T1 = (P2 ++ L) ++ (R ++ T1) := by rw [hX]; simp [List.append_assoc]
    have heq00 : P0 ++ X ++ T0 = (P0 ++ L) ++ (R ++ T0) := by rw [hX]; simp [List.append_assoc]
    have heq01 : P0 ++ X ++ T1 = (P0 ++ L) ++ (R ++ T1) := by rw [hX]; simp [List.append_assoc]
    have heq11 : P1 ++ X ++ T1 = (P1 ++ L) ++ (R ++ T1) := by rw [hX]; simp [List.append_assoc]
    rcases hcert.1 _ hW02 with ⟨s0, f0, hi0, hr0, ha0⟩
    rw [heq02] at hr0
    rcases (nfaRun_append A s0 f0 (P0 ++ L) (R ++ T2)).mp hr0 with ⟨q0, hL0, hR0⟩
    rcases hcert.1 _ hW10 with ⟨s1, f1, hi1, hr1, ha1⟩
    rw [heq10] at hr1
    rcases (nfaRun_append A s1 f1 (P1 ++ L) (R ++ T0)).mp hr1 with ⟨q1, hL1, hR1⟩
    rcases hcert.1 _ hW21 with ⟨s2, f2, hi2, hr2, ha2⟩
    rw [heq21] at hr2
    rcases (nfaRun_append A s2 f2 (P2 ++ L) (R ++ T1)).mp hr2 with ⟨q2, hL2, hR2⟩
    have h01 : q0 ≠ q1 := by
      intro heq; subst heq
      apply hcert.2 _ hB00
      refine ⟨s0, f1, hi0, ?_, ha1⟩
      rw [heq00]
      exact (nfaRun_append A s0 f1 (P0 ++ L) (R ++ T0)).mpr ⟨q0, hL0, hR1⟩
    have h02 : q0 ≠ q2 := by
      intro heq; subst heq
      apply hcert.2 _ hB01
      refine ⟨s0, f2, hi0, ?_, ha2⟩
      rw [heq01]
      exact (nfaRun_append A s0 f2 (P0 ++ L) (R ++ T1)).mpr ⟨q0, hL0, hR2⟩
    have h12 : q1 ≠ q2 := by
      intro heq; subst heq
      apply hcert.2 _ hB11
      refine ⟨s1, f2, hi1, ?_, ha2⟩
      rw [heq11]
      exact (nfaRun_append A s1 f2 (P1 ++ L) (R ++ T1)).mpr ⟨q1, hL1, hR2⟩
    exact ⟨q0, q1, q2, h01, h02, h12, ⟨s0, f0, hi0, hL0, hR0, ha0⟩, ⟨s1, f1, hi1, hL1, hR1, ha1⟩, ⟨s2, f2, hi2, hL2, hR2, ha2⟩⟩
  refine ⟨hcut, ?_⟩
  intro L R a hX
  rcases hcut L (a :: R) hX with ⟨u0, u1, u2, hu01, hu02, hu12,
    ⟨s0, f0, hi0, hL0, hR0, ha0⟩,
    ⟨s1, f1, hi1, hL1, hR1, ha1⟩,
    ⟨s2, f2, hi2, hL2, hR2, ha2⟩⟩
  rcases hR0 with ⟨v0, ht0, hR0'⟩
  rcases hR1 with ⟨v1, ht1, hR1'⟩
  rcases hR2 with ⟨v2, ht2, hR2'⟩
  have heq00 : P0 ++ X ++ T0 = (P0 ++ L) ++ (a :: (R ++ T0)) := by rw [hX]; simp [List.append_assoc]
  have heq01 : P0 ++ X ++ T1 = (P0 ++ L) ++ (a :: (R ++ T1)) := by rw [hX]; simp [List.append_assoc]
  have heq11 : P1 ++ X ++ T1 = (P1 ++ L) ++ (a :: (R ++ T1)) := by rw [hX]; simp [List.append_assoc]
  have hnt01 : ¬ A.trans u0 a v1 := by
    intro htr
    apply hcert.2 _ hB00
    refine ⟨s0, f1, hi0, ?_, ha1⟩
    rw [heq00]
    exact (nfaRun_append A s0 f1 (P0 ++ L) (a :: (R ++ T0))).mpr ⟨u0, hL0, ⟨v1, htr, hR1'⟩⟩
  have hnt02 : ¬ A.trans u0 a v2 := by
    intro htr
    apply hcert.2 _ hB01
    refine ⟨s0, f2, hi0, ?_, ha2⟩
    rw [heq01]
    exact (nfaRun_append A s0 f2 (P0 ++ L) (a :: (R ++ T1))).mpr ⟨u0, hL0, ⟨v2, htr, hR2'⟩⟩
  have hnt12 : ¬ A.trans u1 a v2 := by
    intro htr
    apply hcert.2 _ hB11
    refine ⟨s1, f2, hi1, ?_, ha2⟩
    rw [heq11]
    exact (nfaRun_append A s1 f2 (P1 ++ L) (a :: (R ++ T1))).mpr ⟨u1, hL1, ⟨v2, htr, hR2'⟩⟩
  have hv01 : v0 ≠ v1 := fun heq => hnt01 (heq ▸ ht0)
  have hv02 : v0 ≠ v2 := fun heq => hnt02 (heq ▸ ht0)
  have hv12 : v1 ≠ v2 := fun heq => hnt12 (heq ▸ ht1)
  have htri : HasBoolTri3 (fun u v => A.trans u a v) :=
    ⟨u0, u1, u2, v0, v1, v2, hu01, hu02, hu12, hv01, hv02, hv12, ht0, ht1, ht2, hnt01, hnt02, hnt12⟩
  exact ⟨htri, theorem_boolTri3_not_rank_le_2 htri⟩

/-- `[机证]` NONNEGATIVE LINEAR REPRESENTATION COROLLARY OVER EVERY `[OrderedFieldK K]`:
    Every `NonNegLinearRep K k` certifying `(W, B)` inherits `HasBoolTri3` and `¬ HasBoolRankLe2`
    on the nonzero support pattern of EVERY letter `a` occurring inside the Hankel bottleneck `X`. -/
theorem theorem_hankel_block_nonneg_rank3 (K : Type) [OrderedFieldK K] {k : Nat}
    (nn : NonNegLinearRep K k) (W B : Word → Prop)
    (P0 P1 P2 X T0 T1 T2 : Word)
    (hcert : NonNegPromiseCertifies nn W B)
    (hW02 : W (P0 ++ X ++ T2)) (hW10 : W (P1 ++ X ++ T0)) (hW21 : W (P2 ++ X ++ T1))
    (hB00 : B (P0 ++ X ++ T0)) (hB01 : B (P0 ++ X ++ T1)) (hB11 : B (P1 ++ X ++ T1))
    (L R : Word) (a : SignedLetter) (hX : X = L ++ a :: R) :
    HasBoolTri3 (fun u v => nn.rep.mat a u v ≠ FieldK.zero) ∧
    ¬ HasBoolRankLe2 (fun u v => nn.rep.mat a u v ≠ FieldK.zero) :=
  (theorem_hankel_block_cut_rank3 (nonNegToNFA nn) W B P0 P1 P2 X T0 T1 T2
    (theorem_nonneg_support_to_nfa K nn W B hcert) hW02 hW10 hW21 hB00 hB01 hB11).2 L R a hX



-- ============================================================================
-- SECTION 5 (PILLAR 1 — CROWN JEWEL #1): `Cpl_H7jK1_n4e1(1959)`
--   (`691` pos + `691` neg = `1,382` UNFILTERED WORDS)
--   EXACT `r_K = 3 < 4 = r_+ = r_NFA` + `X64` RANK-3 ROUTING IN 4 STATES!
-- ============================================================================

def cplH7H7U : Fin 7 → Word
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 49, .neg 36, .neg 44, .pos 1, .pos 36, .neg 43, .neg 52, .pos 1, .pos 43, .neg 36, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 8, .pos 1, .pos 54, .pos 50, .pos 44, .pos 36, .neg 65, .neg 73, .neg 94, .neg 101, .neg 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 65, .neg 36, .neg 44, .neg 50, .neg 54, .pos 1, .pos 50, .pos 44, .pos 36, .neg 56, .neg 72, .pos 1, .pos 56, .neg 36, .neg 44, .neg 50, .pos 1, .pos 44, .pos 36, .neg 49, .neg 61, .neg 86, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 49, .neg 36, .neg 44, .pos 1, .pos 36, .neg 43, .neg 52, .pos 1, .pos 43, .neg 36, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 8, .pos 1, .pos 54, .pos 50, .pos 44, .pos 36, .neg 65, .neg 73, .neg 94, .neg 130, .neg 1]
  | ⟨3, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 43, .neg 36, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨4, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 56, .neg 36, .neg 44, .neg 50, .pos 1, .pos 44, .pos 36, .neg 49, .neg 61, .pos 1, .pos 49, .neg 36, .neg 44, .pos 1, .pos 36, .neg 43, .neg 52, .neg 76, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 43, .neg 36, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨5, _⟩ => [.pos 172, .pos 47, .pos 40, .pos 32, .neg 16, .neg 1, .pos 112, .pos 16, .neg 36, .neg 44, .neg 50, .neg 54, .neg 2, .neg 5, .pos 1, .pos 2, .neg 7, .pos 1, .pos 54, .pos 50, .pos 44, .pos 36, .neg 65, .neg 73, .neg 89, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 65, .neg 36, .neg 44, .neg 50, .neg 54, .pos 1, .pos 50, .pos 44, .pos 36, .neg 56, .neg 72, .pos 1, .pos 56, .neg 36, .neg 44, .neg 50, .pos 1, .pos 44, .pos 36, .neg 49, .neg 61, .neg 124, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 49, .neg 36, .neg 44, .pos 1, .pos 36, .neg 43, .neg 52, .pos 1, .pos 43, .neg 36, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 8, .pos 1, .pos 54, .pos 50, .pos 44, .pos 36, .neg 65, .neg 73, .neg 94, .neg 185, .neg 1]
  | ⟨6, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 49, .neg 36, .neg 44, .pos 1, .pos 36, .neg 43, .neg 52, .pos 1, .pos 43, .neg 36, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 8, .pos 1, .pos 54, .pos 50, .pos 44, .pos 36, .neg 65, .neg 73, .neg 94, .neg 101, .neg 1]
def cplH7H7V : Fin 7 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4]
  | ⟨1, _⟩ => [.pos 4, .neg 2]
  | ⟨2, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 94, .pos 73, .pos 65, .neg 36, .neg 44, .neg 50, .neg 54, .neg 1, .pos 8, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 36, .neg 43, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 76, .pos 52, .pos 43, .neg 36, .neg 1, .pos 44, .pos 36, .neg 49, .neg 1, .pos 61, .pos 49, .neg 36, .neg 44, .neg 1, .pos 50, .pos 44, .pos 36, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨3, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 50, .pos 44, .pos 36, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨4, _⟩ => [.pos 7, .neg 8, .pos 1, .pos 54, .pos 50, .pos 44, .pos 36, .neg 65, .neg 73, .neg 94, .neg 1, .pos 101, .pos 94, .pos 73, .pos 65, .neg 36, .neg 44, .neg 50, .neg 54, .neg 1, .pos 8, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 36, .neg 43, .neg 1, .pos 52, .pos 43, .neg 36, .neg 1, .pos 44, .pos 36, .neg 49, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨5, _⟩ => [.pos 4, .neg 2]
  | ⟨6, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 94, .pos 73, .pos 65, .neg 36, .neg 44, .neg 50, .neg 54, .neg 1, .pos 8, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 36, .neg 43, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]

def cplP0 : Word := []
def cplP1 : Word := [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 49, .neg 36, .neg 44, .pos 1, .pos 36, .neg 43, .neg 52, .neg 1]
def cplP2 : Word := [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 65, .neg 36, .neg 44, .neg 50, .neg 54, .pos 1, .pos 50, .pos 44, .pos 36, .neg 56, .neg 72, .pos 1, .pos 56, .neg 36, .neg 44, .neg 50, .pos 1, .pos 44, .pos 36, .neg 49, .neg 61, .neg 86, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 49, .neg 36, .neg 44, .pos 1, .pos 36, .neg 43, .neg 52, .neg 1]
def cplX64 : Word := [.pos 164, .pos 52, .pos 43, .neg 36, .neg 1, .pos 44, .pos 36, .neg 49, .neg 1, .pos 61, .pos 49, .neg 36, .neg 44, .neg 1, .pos 50, .pos 44, .pos 36, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 87, .pos 72, .pos 56, .neg 36, .neg 44, .neg 50, .neg 1, .pos 54, .pos 50, .pos 44, .pos 36, .neg 65, .neg 1, .pos 73, .pos 65, .neg 66, .neg 80, .pos 1, .pos 66, .neg 36, .neg 44, .neg 50, .neg 54, .neg 1, .pos 7, .neg 8, .pos 1, .pos 54, .pos 50, .pos 44, .pos 36, .neg 65, .neg 73, .neg 95, .neg 129, .neg 1]
def cplT0 : Word := [.pos 4, .neg 2]
def cplT1 : Word := [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 95, .pos 73, .pos 65, .neg 36, .neg 44, .neg 50, .neg 54, .neg 1, .pos 8, .neg 7, .pos 1, .pos 54, .pos 50, .pos 44, .pos 36, .neg 66, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
def cplT2 : Word := [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 95, .pos 73, .pos 65, .neg 36, .neg 44, .neg 50, .neg 54, .neg 1, .pos 8, .neg 7, .pos 1, .pos 54, .pos 50, .pos 44, .pos 36, .neg 66, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 110, .pos 80, .pos 66, .neg 65, .neg 73, .neg 1, .pos 89, .pos 73, .pos 65, .neg 36, .neg 44, .neg 50, .neg 54, .neg 1, .pos 7, .neg 2, .neg 1, .pos 5, .pos 2, .pos 54, .pos 50, .pos 44, .pos 36, .neg 16, .neg 99, .pos 1, .pos 16, .neg 32, .neg 40, .neg 47, .neg 233]

theorem cplX64_length : cplX64.length = 64 := rfl
theorem cplX64_split_164 : cplX64 = [] ++ SignedLetter.pos 164 :: cplX64.tail := rfl
theorem cplX64_split_52 : cplX64 = [SignedLetter.pos 164] ++ SignedLetter.pos 52 :: cplX64.tail.tail := rfl

private def cplH7PairOpNat_d8 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.id, .id)) ((.id, .id)) ((.id, .id)) ((.id, .id)) ((.id, .id)) ((.id, .id)) ((.id, .id)) ((.id, .id))
private def cplH7PairOpNat_d64 : T64 (Mat3Op × Nfa4Op) := T64.mk cplH7PairOpNat_d8 cplH7PairOpNat_d8 cplH7PairOpNat_d8 cplH7PairOpNat_d8 cplH7PairOpNat_d8 cplH7PairOpNat_d8 cplH7PairOpNat_d8 cplH7PairOpNat_d8
private def cplH7PairOpNat_lo_8_0_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.id, .id)) ((.mat (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1), .mat m4_1 m4_2 m4_4 m4_10)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.zero, .zero)) ((.id, .full)) ((.mat (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0), .id))
private def cplH7PairOpNat_lo_8_0_1 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0), .mat m4_0 m4_0 m4_15 m4_4)) ((.mat (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 3), .id)) ((.mat (Int.ofNat 15) (Int.negSucc 11) (Int.negSucc 1) (Int.negSucc 5) (Int.ofNat 5) (Int.ofNat 1) (Int.negSucc 7) (Int.ofNat 7) (Int.ofNat 2), .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .mat m4_2 m4_1 m4_4 m4_3)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1), .mat m4_4 m4_3 m4_8 m4_2)) ((.mat (Int.ofNat 1) (Int.negSucc 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0), .id))
private def cplH7PairOpNat_lo_8_0_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1), .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full))
private def cplH7PairOpNat_lo_8_0_3 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1), .id))
private def cplH7PairOpNat_lo_8_0_4 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1), .id)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.id, .full))
private def cplH7PairOpNat_lo_8_0_5 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def cplH7PairOpNat_lo_8_0_6 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.mat (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def cplH7PairOpNat_lo_8_0_7 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.mat (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1), .id))
private def cplH7PairOpNat_lo_64_0 : T64 (Mat3Op × Nfa4Op) := T64.mk cplH7PairOpNat_lo_8_0_0 cplH7PairOpNat_lo_8_0_1 cplH7PairOpNat_lo_8_0_2 cplH7PairOpNat_lo_8_0_3 cplH7PairOpNat_lo_8_0_4 cplH7PairOpNat_lo_8_0_5 cplH7PairOpNat_lo_8_0_6 cplH7PairOpNat_lo_8_0_7
private def cplH7PairOpNat_lo_8_1_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1), .mat m4_4 m4_2 m4_5 m4_12)) ((.mat (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1), .id))
private def cplH7PairOpNat_lo_8_1_1 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.id, .id)) ((.mat (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 22068451) (Int.negSucc 31949270) (Int.negSucc 14074895) (Int.ofNat 2594307) (Int.negSucc 2972540) (Int.ofNat 0) (Int.ofNat 874) (Int.ofNat 0) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0), .mat m4_11 m4_10 m4_12 m4_0))
private def cplH7PairOpNat_lo_8_1_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.id, .mat m4_10 m4_6 m4_5 m4_0)) ((.mat (Int.ofNat 10) (Int.negSucc 21) (Int.ofNat 33) (Int.ofNat 0) (Int.ofNat 22) (Int.ofNat 11) (Int.negSucc 0) (Int.ofNat 22) (Int.ofNat 0), .mat m4_1 m4_0 m4_3 m4_4)) ((.id, .id))
private def cplH7PairOpNat_lo_8_1_3 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.id, .id)) ((.mat (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .mat m4_0 m4_12 m4_0 m4_0)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .mat m4_9 m4_4 m4_2 m4_0)) ((.mat (Int.ofNat 175) (Int.negSucc 41) (Int.ofNat 109) (Int.ofNat 23717) (Int.ofNat 32) (Int.ofNat 16) (Int.negSucc 228) (Int.ofNat 0) (Int.negSucc 1831), .mat m4_0 m4_2 m4_0 m4_4)) ((.mat (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), .full))
private def cplH7PairOpNat_lo_8_1_4 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .id)) ((.id, .id)) ((.id, .id)) ((.id, .id)) ((.mat (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.mat (Int.negSucc 9) (Int.ofNat 123) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 82) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 123), .mat m4_10 m4_4 m4_2 m4_1))
private def cplH7PairOpNat_lo_8_1_5 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.id, .mat m4_0 m4_12 m4_8 m4_3)) ((.id, .full)) ((.zero, .zero)) ((.id, .id)) ((.id, .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .id))
private def cplH7PairOpNat_lo_8_1_6 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.id, .mat m4_10 m4_1 m4_2 m4_1)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full))
private def cplH7PairOpNat_lo_8_1_7 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .mat m4_2 m4_1 m4_10 m4_8)) ((.id, .mat m4_1 m4_10 m4_2 m4_7)) ((.id, .full)) ((.zero, .zero)) ((.id, .mat m4_4 m4_7 m4_7 m4_4)) ((.mat (Int.negSucc 21346) (Int.negSucc 33379) (Int.negSucc 68) (Int.negSucc 7095) (Int.negSucc 11020) (Int.ofNat 0) (Int.negSucc 2) (Int.ofNat 0) (Int.ofNat 0), .mat m4_0 m4_4 m4_0 m4_8)) ((.id, .full))
private def cplH7PairOpNat_lo_64_1 : T64 (Mat3Op × Nfa4Op) := T64.mk cplH7PairOpNat_lo_8_1_0 cplH7PairOpNat_lo_8_1_1 cplH7PairOpNat_lo_8_1_2 cplH7PairOpNat_lo_8_1_3 cplH7PairOpNat_lo_8_1_4 cplH7PairOpNat_lo_8_1_5 cplH7PairOpNat_lo_8_1_6 cplH7PairOpNat_lo_8_1_7
private def cplH7PairOpNat_lo_8_2_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .id)) ((.id, .mat m4_5 m4_4 m4_12 m4_2)) ((.id, .mat m4_12 m4_1 m4_2 m4_11)) ((.mat (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0), .id)) ((.id, .full)) ((.mat (Int.ofNat 2548) (Int.negSucc 3234) (Int.ofNat 0) (Int.negSucc 4356367) (Int.negSucc 3234) (Int.negSucc 3234) (Int.ofNat 5539568) (Int.ofNat 0) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), .full))
private def cplH7PairOpNat_lo_8_2_1 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.id, .id)) ((.mat (Int.negSucc 3776697) (Int.ofNat 11314147) (Int.negSucc 11314146) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 79199029) (Int.negSucc 6) (Int.ofNat 0) (Int.ofNat 0), .mat m4_4 m4_8 m4_1 m4_0)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.id, .id))
private def cplH7PairOpNat_lo_8_2_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.id, .mat m4_4 m4_1 m4_0 m4_14)) ((.id, .mat m4_1 m4_2 m4_10 m4_4)) ((.id, .id)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.mat (Int.negSucc 5136383072) (Int.negSucc 4605171100) (Int.negSucc 4605171100) (Int.ofNat 5110243441) (Int.ofNat 4605171101) (Int.negSucc 4605171100) (Int.ofNat 47) (Int.ofNat 0) (Int.ofNat 0), .id)) ((.id, .full)) ((.mat (Int.negSucc 0) (Int.negSucc 5539567) (Int.negSucc 4357598) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 4357598) (Int.ofNat 0) (Int.ofNat 9897167) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 23217) (Int.ofNat 85771) (Int.ofNat 112987) (Int.ofNat 17) (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 16) (Int.ofNat 0), .mat m4_1 m4_0 m4_5 m4_9))
private def cplH7PairOpNat_lo_8_2_3 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.negSucc 10790) (Int.ofNat 55013) (Int.ofNat 0) (Int.negSucc 876530) (Int.negSucc 55012) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 19089511), .id)) ((.mat (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.mat (Int.ofNat 114) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 101) (Int.ofNat 404) (Int.negSucc 403) (Int.ofNat 0) (Int.ofNat 202) (Int.negSucc 201), .id)) ((.mat (Int.negSucc 1000) (Int.ofNat 2571) (Int.negSucc 2570) (Int.ofNat 978) (Int.negSucc 2570) (Int.ofNat 0) (Int.ofNat 52) (Int.ofNat 0) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.id, .id))
private def cplH7PairOpNat_lo_8_2_4 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.id, .mat m4_1 m4_8 m4_4 m4_8)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.id, .mat m4_4 m4_4 m4_8 m4_5)) ((.mat (Int.ofNat 59) (Int.ofNat 104) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 22), .mat m4_0 m4_12 m4_2 m4_13)) ((.mat (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.mat (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 39) (Int.ofNat 1) (Int.ofNat 87) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 116409) (Int.ofNat 9) (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 135858) (Int.ofNat 0) (Int.negSucc 22642) (Int.negSucc 203786) (Int.negSucc 135857), .mat m4_12 m4_9 m4_6 m4_8))
private def cplH7PairOpNat_lo_8_2_5 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 0) (Int.negSucc 346) (Int.ofNat 123) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 122) (Int.ofNat 0) (Int.negSucc 223) (Int.ofNat 0), .id)) ((.mat (Int.negSucc 1) (Int.ofNat 3) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 4) (Int.ofNat 0) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 52) (Int.negSucc 0) (Int.ofNat 157) (Int.ofNat 0), .id)) ((.mat (Int.negSucc 196544) (Int.ofNat 153838) (Int.negSucc 79104) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 79105) (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 0), .mat m4_1 m4_0 m4_9 m4_8)) ((.mat (Int.ofNat 1053) (Int.negSucc 517) (Int.ofNat 518) (Int.ofNat 187) (Int.negSucc 517) (Int.ofNat 0) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0), .mat m4_0 m4_4 m4_0 m4_0)) ((.id, .mat m4_4 m4_14 m4_0 m4_8)) ((.mat (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 5), .mat m4_2 m4_1 m4_4 m4_8)) ((.mat (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), .full))
private def cplH7PairOpNat_lo_8_2_6 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1), .mat m4_2 m4_0 m4_4 m4_4)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.mat (Int.ofNat 938692) (Int.ofNat 23) (Int.negSucc 22) (Int.ofNat 39310) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 7861) (Int.ofNat 452065) (Int.ofNat 0), .mat m4_1 m4_4 m4_11 m4_10)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0), .id)) ((.id, .full))
private def cplH7PairOpNat_lo_8_2_7 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.mat (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.mat (Int.negSucc 114127) (Int.ofNat 65417) (Int.ofNat 114129) (Int.negSucc 62700) (Int.ofNat 130834) (Int.ofNat 62703) (Int.negSucc 114127) (Int.ofNat 230972) (Int.ofNat 114129), .mat m4_8 m4_5 m4_4 m4_6)) ((.mat (Int.ofNat 139) (Int.ofNat 249) (Int.ofNat 70) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 10) (Int.negSucc 46) (Int.ofNat 0), .mat m4_0 m4_2 m4_0 m4_1)) ((.id, .id)) ((.mat (Int.ofNat 55) (Int.negSucc 196) (Int.ofNat 0) (Int.ofNat 81001710) (Int.negSucc 196) (Int.ofNat 197) (Int.ofNat 50562746) (Int.ofNat 0) (Int.ofNat 0), .mat m4_2 m4_0 m4_5 m4_1)) ((.mat (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0), .id))
private def cplH7PairOpNat_lo_64_2 : T64 (Mat3Op × Nfa4Op) := T64.mk cplH7PairOpNat_lo_8_2_0 cplH7PairOpNat_lo_8_2_1 cplH7PairOpNat_lo_8_2_2 cplH7PairOpNat_lo_8_2_3 cplH7PairOpNat_lo_8_2_4 cplH7PairOpNat_lo_8_2_5 cplH7PairOpNat_lo_8_2_6 cplH7PairOpNat_lo_8_2_7
private def cplH7PairOpNat_lo_8_3_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.id, .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0), .id)) ((.id, .full))
private def cplH7PairOpNat_lo_8_3_1 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.mat (Int.negSucc 4814731) (Int.negSucc 7173344) (Int.ofNat 41505) (Int.ofNat 0) (Int.negSucc 4806670) (Int.ofNat 0) (Int.negSucc 4806670) (Int.ofNat 0) (Int.ofNat 0), .mat m4_2 m4_6 m4_3 m4_2)) ((.mat (Int.ofNat 6305) (Int.ofNat 0) (Int.negSucc 520) (Int.negSucc 96377) (Int.ofNat 521) (Int.negSucc 520) (Int.negSucc 5828) (Int.ofNat 0) (Int.ofNat 0), .mat m4_0 m4_1 m4_4 m4_2)) ((.mat (Int.ofNat 50562746) (Int.negSucc 20124264) (Int.ofNat 30438481) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1), .mat m4_1 m4_1 m4_8 m4_9)) ((.mat (Int.negSucc 278095102) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1), .mat m4_0 m4_8 m4_0 m4_1)) ((.mat (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0), .id)) ((.mat (Int.negSucc 12) (Int.negSucc 901) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.mat (Int.negSucc 6002619538) (Int.negSucc 594) (Int.negSucc 594) (Int.ofNat 4587870364) (Int.ofNat 0) (Int.negSucc 594) (Int.negSucc 707374276) (Int.ofNat 0) (Int.ofNat 0), .mat m4_8 m4_2 m4_2 m4_2))
private def cplH7PairOpNat_lo_8_3_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 236) (Int.ofNat 28570) (Int.ofNat 990) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 494) (Int.negSucc 3) (Int.negSucc 1) (Int.negSucc 329), .mat m4_9 m4_0 m4_0 m4_0)) ((.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0), .id)) ((.id, .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full))
private def cplH7PairOpNat_lo_8_3_3 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1), .id)) ((.id, .id)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1), .id))
private def cplH7PairOpNat_lo_8_3_4 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .mat m4_1 m4_1 m4_1 m4_6)) ((.mat (Int.negSucc 173885283493) (Int.ofNat 0) (Int.ofNat 6723) (Int.negSucc 69207349765) (Int.negSucc 6722) (Int.ofNat 13446) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0), .mat m4_1 m4_0 m4_0 m4_1)) ((.mat (Int.ofNat 50562746) (Int.negSucc 20124264) (Int.ofNat 30438481) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0), .mat m4_1 m4_0 m4_9 m4_9)) ((.mat (Int.negSucc 61379249) (Int.negSucc 9) (Int.ofNat 23) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0), .mat m4_0 m4_1 m4_0 m4_0)) ((.mat (Int.ofNat 0) (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2), .id))
private def cplH7PairOpNat_lo_8_3_5 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), .mat m4_1 m4_3 m4_0 m4_10)) ((.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 22) (Int.ofNat 1523) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.id, .id)) ((.id, .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def cplH7PairOpNat_lo_8_3_6 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.mat (Int.negSucc 231) (Int.negSucc 539) (Int.negSucc 772) (Int.ofNat 13) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 12) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 48) (Int.negSucc 66) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .mat m4_4 m4_4 m4_6 m4_0))
private def cplH7PairOpNat_lo_8_3_7 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .mat m4_1 m4_5 m4_2 m4_15)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.negSucc 12240967797201739) (Int.ofNat 0) (Int.ofNat 82377360602) (Int.ofNat 276691) (Int.ofNat 11396537141163991) (Int.ofNat 22793074282327982) (Int.negSucc 2213527) (Int.ofNat 0) (Int.ofNat 0), .mat m4_5 m4_0 m4_0 m4_8)) ((.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0), .id)) ((.id, .full))
private def cplH7PairOpNat_lo_64_3 : T64 (Mat3Op × Nfa4Op) := T64.mk cplH7PairOpNat_lo_8_3_0 cplH7PairOpNat_lo_8_3_1 cplH7PairOpNat_lo_8_3_2 cplH7PairOpNat_lo_8_3_3 cplH7PairOpNat_lo_8_3_4 cplH7PairOpNat_lo_8_3_5 cplH7PairOpNat_lo_8_3_6 cplH7PairOpNat_lo_8_3_7
private def cplH7PairOpNat_lo_8_4_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .mat m4_1 m4_1 m4_13 m4_9)) ((.id, .id)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.mat (Int.ofNat 23) (Int.ofNat 0) (Int.ofNat 509) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 508) (Int.ofNat 1) (Int.negSucc 508) (Int.ofNat 0), .id))
private def cplH7PairOpNat_lo_8_4_1 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1), .mat m4_0 m4_0 m4_0 m4_4)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.negSucc 9634287) (Int.ofNat 0) (Int.ofNat 253) (Int.ofNat 55289) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 3228026) (Int.ofNat 1076009), .id)) ((.mat (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 236218) (Int.negSucc 622532) (Int.ofNat 869218) (Int.ofNat 347) (Int.ofNat 0) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 9608810) (Int.ofNat 0) (Int.ofNat 26) (Int.ofNat 1445729) (Int.negSucc 18794476) (Int.negSucc 18794476) (Int.ofNat 1445729) (Int.ofNat 0) (Int.ofNat 0), .mat m4_1 m4_1 m4_2 m4_6)) ((.mat (Int.ofNat 11516) (Int.negSucc 36121) (Int.ofNat 36122) (Int.ofNat 12052) (Int.ofNat 0) (Int.ofNat 36122) (Int.negSucc 18) (Int.ofNat 0) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full))
private def cplH7PairOpNat_lo_8_4_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .mat m4_8 m4_2 m4_12 m4_0)) ((.mat (Int.ofNat 225) (Int.ofNat 546) (Int.ofNat 773) (Int.ofNat 0) (Int.negSucc 25) (Int.ofNat 0) (Int.ofNat 13) (Int.ofNat 13) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 3435) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1), .id)) ((.mat (Int.negSucc 272) (Int.ofNat 363) (Int.ofNat 773) (Int.negSucc 1456) (Int.ofNat 1457) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1457) (Int.ofNat 0), .id)) ((.mat (Int.negSucc 8701) (Int.ofNat 0) (Int.ofNat 245) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1), .id)) ((.id, .full))
private def cplH7PairOpNat_lo_8_4_3 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def cplH7PairOpNat_lo_8_4_4 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.negSucc 957) (Int.ofNat 0) (Int.ofNat 46) (Int.negSucc 412) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 826) (Int.ofNat 2714) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 165) (Int.ofNat 179) (Int.ofNat 0) (Int.ofNat 249) (Int.ofNat 249) (Int.negSucc 13) (Int.ofNat 164) (Int.ofNat 178) (Int.ofNat 0), .id)) ((.mat (Int.negSucc 48862) (Int.ofNat 46356) (Int.negSucc 92) (Int.negSucc 4836) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 4837) (Int.ofNat 4837) (Int.ofNat 0), .mat m4_4 m4_9 m4_0 m4_0)) ((.mat (Int.ofNat 3112) (Int.ofNat 0) (Int.ofNat 23779) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.id, .full))
private def cplH7PairOpNat_lo_8_4_5 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.negSucc 11071) (Int.ofNat 14) (Int.ofNat 14) (Int.negSucc 5) (Int.negSucc 293) (Int.negSucc 146) (Int.negSucc 5) (Int.ofNat 294) (Int.negSucc 146), .id)) ((.mat (Int.ofNat 17) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0), .mat m4_0 m4_0 m4_0 m4_8)) ((.mat (Int.ofNat 466) (Int.ofNat 295) (Int.ofNat 773) (Int.negSucc 892) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 893) (Int.ofNat 0), .id)) ((.mat (Int.negSucc 7098) (Int.ofNat 0) (Int.negSucc 260) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1), .id))
private def cplH7PairOpNat_lo_8_4_6 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.negSucc 38271898) (Int.ofNat 21535) (Int.negSucc 21534) (Int.ofNat 31521895) (Int.negSucc 21534) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 279954), .mat m4_2 m4_0 m4_0 m4_0)) ((.mat (Int.ofNat 113998) (Int.ofNat 272683) (Int.negSucc 1545) (Int.negSucc 1456) (Int.ofNat 0) (Int.negSucc 1126260) (Int.ofNat 0) (Int.negSucc 1456) (Int.ofNat 0), .id)) ((.mat (Int.negSucc 2747) (Int.ofNat 0) (Int.negSucc 136) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def cplH7PairOpNat_lo_8_4_7 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .id))
private def cplH7PairOpNat_lo_64_4 : T64 (Mat3Op × Nfa4Op) := T64.mk cplH7PairOpNat_lo_8_4_0 cplH7PairOpNat_lo_8_4_1 cplH7PairOpNat_lo_8_4_2 cplH7PairOpNat_lo_8_4_3 cplH7PairOpNat_lo_8_4_4 cplH7PairOpNat_lo_8_4_5 cplH7PairOpNat_lo_8_4_6 cplH7PairOpNat_lo_8_4_7
private def cplH7PairOpNat_lo_8_5_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.negSucc 25426318605) (Int.negSucc 19677248156) (Int.ofNat 5749070449) (Int.ofNat 52289526701) (Int.ofNat 58038597150) (Int.ofNat 0) (Int.ofNat 130005372005) (Int.ofNat 135754442454) (Int.negSucc 5749070448), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 485252377092) (Int.ofNat 1029971957259) (Int.ofNat 330637649097) (Int.negSucc 6917536962839) (Int.negSucc 3894520270591) (Int.ofNat 2533910664236) (Int.negSucc 3701394669079) (Int.negSucc 2462246113530) (Int.ofNat 1101636507175), .mat m4_4 m4_0 m4_0 m4_1)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1703699463784) (Int.negSucc 758) (Int.negSucc 252) (Int.ofNat 181523800442) (Int.ofNat 0) (Int.ofNat 473458984658) (Int.ofNat 90761900221) (Int.ofNat 0) (Int.negSucc 236729492328), .mat m4_13 m4_0 m4_0 m4_8)) ((.mat (Int.ofNat 5601424065347) (Int.negSucc 28509293589562) (Int.ofNat 0) (Int.negSucc 3731894808919) (Int.ofNat 0) (Int.negSucc 28509293589562) (Int.ofNat 347) (Int.ofNat 0) (Int.ofNat 0), .id)) ((.mat (Int.negSucc 63087941406) (Int.negSucc 48172196) (Int.ofNat 93) (Int.negSucc 2416375495) (Int.ofNat 3671283) (Int.ofNat 37936591) (Int.negSucc 1593018872) (Int.ofNat 0) (Int.ofNat 0), .mat m4_5 m4_9 m4_0 m4_2))
private def cplH7PairOpNat_lo_8_5_1 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 69685) (Int.negSucc 183782) (Int.ofNat 256498) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 377446) (Int.ofNat 0) (Int.ofNat 2883625), .mat m4_4 m4_10 m4_12 m4_5)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 84043) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 88) (Int.ofNat 0) (Int.negSucc 2155) (Int.negSucc 87) (Int.negSucc 2155) (Int.negSucc 2155), .id))
private def cplH7PairOpNat_lo_8_5_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.negSucc 8) (Int.negSucc 123) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.mat (Int.negSucc 586978878) (Int.negSucc 48) (Int.negSucc 48) (Int.negSucc 5776868) (Int.ofNat 49) (Int.negSucc 48) (Int.ofNat 6285329) (Int.negSucc 307981120) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 892) (Int.ofNat 358) (Int.negSucc 10) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0), .mat m4_0 m4_0 m4_0 m4_8)) ((.zero, .zero)) ((.id, .full)) ((.mat (Int.negSucc 256) (Int.ofNat 307) (Int.ofNat 773) (Int.ofNat 893) (Int.ofNat 893) (Int.ofNat 0) (Int.ofNat 893) (Int.ofNat 0) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 19236) (Int.ofNat 0) (Int.ofNat 457) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 2), .id))
private def cplH7PairOpNat_lo_8_5_3 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .mat m4_6 m4_2 m4_4 m4_8)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0), .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .id))
private def cplH7PairOpNat_lo_8_5_4 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.id, .mat m4_4 m4_2 m4_4 m4_8)) ((.id, .mat m4_10 m4_0 m4_12 m4_10)) ((.id, .id)) ((.id, .full)) ((.mat (Int.negSucc 0) (Int.negSucc 5466671658) (Int.ofNat 1937688195) (Int.negSucc 0) (Int.ofNat 38545815) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 45973364) (Int.ofNat 0), .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def cplH7PairOpNat_lo_8_5_5 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1), .mat m4_2 m4_2 m4_4 m4_8)) ((.mat (Int.ofNat 492) (Int.ofNat 639) (Int.ofNat 773) (Int.negSucc 318) (Int.ofNat 319) (Int.ofNat 0) (Int.negSucc 637) (Int.negSucc 637) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 32554238189043) (Int.ofNat 0) (Int.ofNat 611296258703) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.id, .full))
private def cplH7PairOpNat_lo_8_5_6 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.mat (Int.negSucc 149416668365) (Int.ofNat 119719591771) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 59702813219) (Int.negSucc 59702813218) (Int.negSucc 59702813218) (Int.negSucc 59702813218) (Int.ofNat 0), .id)) ((.mat (Int.negSucc 381785) (Int.negSucc 198954) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1), .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def cplH7PairOpNat_lo_8_5_7 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 2566209708) (Int.ofNat 71881) (Int.negSucc 71880) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 11620641864) (Int.ofNat 161665) (Int.ofNat 0) (Int.ofNat 0), .id)) ((.mat (Int.negSucc 5465) (Int.negSucc 3094) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0), .id)) ((.mat (Int.negSucc 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0), .mat m4_0 m4_8 m4_6 m4_2)) ((.mat (Int.ofNat 707046301219927145775) (Int.ofNat 374498588453808176687) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 284493154792281360574981) (Int.ofNat 0) (Int.negSucc 284493154792281360574980) (Int.negSucc 284493154792281360574980), .mat m4_0 m4_4 m4_9 m4_4))
private def cplH7PairOpNat_lo_64_5 : T64 (Mat3Op × Nfa4Op) := T64.mk cplH7PairOpNat_lo_8_5_0 cplH7PairOpNat_lo_8_5_1 cplH7PairOpNat_lo_8_5_2 cplH7PairOpNat_lo_8_5_3 cplH7PairOpNat_lo_8_5_4 cplH7PairOpNat_lo_8_5_5 cplH7PairOpNat_lo_8_5_6 cplH7PairOpNat_lo_8_5_7
private def cplH7PairOpNat_lo_8_6_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.negSucc 2807069077) (Int.negSucc 583930252642036) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0), .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full))
private def cplH7PairOpNat_lo_8_6_1 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.id, .full)) ((.id, .full))
private def cplH7PairOpNat_lo_8_6_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.mat (Int.ofNat 2229626) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 767980) (Int.ofNat 0) (Int.ofNat 767981) (Int.ofNat 767981), .mat m4_0 m4_1 m4_1 m4_4)) ((.mat (Int.ofNat 982306432959) (Int.negSucc 2714151876061) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0), .id)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.negSucc 991) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 6641) (Int.negSucc 6640) (Int.ofNat 58) (Int.ofNat 0) (Int.ofNat 13282), .id)) ((.mat (Int.ofNat 73001669550739) (Int.ofNat 0) (Int.ofNat 1519462294769) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0), .id)) ((.id, .full))
private def cplH7PairOpNat_lo_8_6_3 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def cplH7PairOpNat_lo_8_6_4 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def cplH7PairOpNat_lo_8_6_5 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def cplH7PairOpNat_lo_8_6_6 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def cplH7PairOpNat_lo_8_6_7 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def cplH7PairOpNat_lo_64_6 : T64 (Mat3Op × Nfa4Op) := T64.mk cplH7PairOpNat_lo_8_6_0 cplH7PairOpNat_lo_8_6_1 cplH7PairOpNat_lo_8_6_2 cplH7PairOpNat_lo_8_6_3 cplH7PairOpNat_lo_8_6_4 cplH7PairOpNat_lo_8_6_5 cplH7PairOpNat_lo_8_6_6 cplH7PairOpNat_lo_8_6_7
private def cplH7PairOpNat_lo_8_7_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.zero, .zero))
private def cplH7PairOpNat_lo_8_7_1 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.id, .full)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def cplH7PairOpNat_lo_8_7_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def cplH7PairOpNat_lo_8_7_3 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .id)) ((.id, .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def cplH7PairOpNat_lo_8_7_4 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .id)) ((.id, .id)) ((.id, .full))
private def cplH7PairOpNat_lo_8_7_5 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def cplH7PairOpNat_lo_8_7_6 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .id)) ((.id, .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def cplH7PairOpNat_lo_8_7_7 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .id))
private def cplH7PairOpNat_lo_64_7 : T64 (Mat3Op × Nfa4Op) := T64.mk cplH7PairOpNat_lo_8_7_0 cplH7PairOpNat_lo_8_7_1 cplH7PairOpNat_lo_8_7_2 cplH7PairOpNat_lo_8_7_3 cplH7PairOpNat_lo_8_7_4 cplH7PairOpNat_lo_8_7_5 cplH7PairOpNat_lo_8_7_6 cplH7PairOpNat_lo_8_7_7
private def cplH7PairOpNat_lo_512 : T512 (Mat3Op × Nfa4Op) := T512.mk cplH7PairOpNat_lo_64_0 cplH7PairOpNat_lo_64_1 cplH7PairOpNat_lo_64_2 cplH7PairOpNat_lo_64_3 cplH7PairOpNat_lo_64_4 cplH7PairOpNat_lo_64_5 cplH7PairOpNat_lo_64_6 cplH7PairOpNat_lo_64_7
private def cplH7PairOpNat_hi_8_0_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.id, .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full))
private def cplH7PairOpNat_hi_8_0_1 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .id)) ((.id, .id)) ((.id, .id)) ((.id, .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def cplH7PairOpNat_hi_8_0_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.id, .id)) ((.id, .id)) ((.id, .id))
private def cplH7PairOpNat_hi_64_0 : T64 (Mat3Op × Nfa4Op) := T64.mk cplH7PairOpNat_hi_8_0_0 cplH7PairOpNat_hi_8_0_1 cplH7PairOpNat_hi_8_0_2 cplH7PairOpNat_d8 cplH7PairOpNat_d8 cplH7PairOpNat_d8 cplH7PairOpNat_d8 cplH7PairOpNat_d8
private def cplH7PairOpNat_hi_512 : T512 (Mat3Op × Nfa4Op) := T512.mk cplH7PairOpNat_hi_64_0 cplH7PairOpNat_d64 cplH7PairOpNat_d64 cplH7PairOpNat_d64 cplH7PairOpNat_d64 cplH7PairOpNat_d64 cplH7PairOpNat_d64 cplH7PairOpNat_d64
private def cplH7PairOpNat_t1024 : T1024 (Mat3Op × Nfa4Op) := T1024.mk cplH7PairOpNat_lo_512 cplH7PairOpNat_hi_512
def cplH7PairOpNat (k : Nat) : Mat3Op × Nfa4Op := getT1024 cplH7PairOpNat_t1024 ((.id, .id)) k

def cplH7MatOp (l : SignedLetter) : Mat3Op := (cplH7PairOpNat (encLetter l)).1
def cplH7Rep3 (K : Type) [OrderedFieldK K] : LinearRep K 3 := intMat3Rep K cplH7MatOp
def cplH7Nfa4Op (l : SignedLetter) : Nfa4Op := (cplH7PairOpNat (encLetter l)).2
def cplH7NFA4 : PromiseSafeNFA 4 := nfa4OfOp m4_7 cplH7Nfa4Op

def cplH7Chunk_0 : List Nat := [
  1126834653681229598877390130340550649577098653671598395238695616411495123559746651980950834972114294873824299263372226312835505664838667098217633002420278677019373577045906780244620583932870350760868378430693845894597931992949924035939022892085629563699948131180422157023920642213740291652075950395375862543893623795779233187471849364544148839828482436391401324059254001419924106526876327671118417726952588084616513662348419466160134751454717603894396690983883852148349134198723830243592944969590201315341115790842764065386306004104184561355702300691230431126511879822426167977629568577451890167789104680703362099822034835889055382442071471536099170211711846745774956315436533740530406466229450619501888817513503854718300201028384548073095867847384796972406918556653157428438676941479741323408375164815115,
  41702896623605037725837261492619981742373794454278676842834664450549002076417615998764802545825038176440027486048067699537200554195408662240401506062430836892278988063625881934661585945738776413944248551096918268497313495231723396232949946639545384889418149136850295311318059967605520672364473395375201681308307226289502377504018351815549222762796335660704270786748866501705429826493056,
  32126742950034518578935433818366222054300484092532840846451446074401512102411485899401042529458915360939731903874013519947332871675268933145245894070773369989650318976185126998265381608386754110294132828112415797097187846720099917945762802190627092420701816411981907456378085046417505414411592751435940453839116248511274626675945416679396977864071652981,
  1513399814257066997438631466822354531864679493330223179865452586076336068710253335204275718306265871966171568806896147845847022822985729924842243251247702756385849865335482664294229436015789916822718524446691073765883141971506587470879294209828290533344025419826035916818529861890640785519940679851575848985734592825736342037071469,
  911100063812011728929725392096598764777540316860009215923064227803533388576862697575913799921790407582923926824420983461705522810381719065372517456780225641164399935044682170008765280279727934585022754821791658656359314226155090426609442365842680113369940281741424025825405831542293088893741547838051,
  1524896721722750457912449345253132751624551596563741057172284540978082811100154588217519257029569905802706948136028741398318397241420200795230309314976793552405089008113412001560670217806296129282454423419485330256162940463747003553615175849256596845215062732579117768436631659100,
  15401678113018970752583641025820686140491793161310295870774912200385093692538069057515372891388932768514496812615222218397120765994244515172352128940537729938710888903079492407519147559256701238822914210739674736198700969827178301240736067265560562797543163478,
  13358826296046090065745525822718432537316261451724917651609936438184938420121035619540933527146901710793647927006547024978145408661282553229199377888728944267951347294920322539839674295427275655287083679265175628627846614182262271120922117712,
  46277119526120113344903490433563917615746750549539189090305190952462209985670857940644099881764841005419403255137148967461250812113396475673818458690057738661332151156212484104578300749332753764695955673336976756599334897226,
  10050063900555777444752036735900846371989922069264080601798954372331783657642532870133083160839987908208918901995918198617396566096651180082051737501277119819869706170554497942694225572699147488351035071044,
  9140479870034848722527419100425364715183533980292923480918902325658367460748679941721532610947021199416151760373190498853589795452612353693033675078066878189335137369942233870538938176610764352,
  7928102506121443368643149297160378911938263929227083550094092534065284056392921642177454093838298701234229229862574304490141935460991972273733282716219767624678432698067933754,
  7210567224430127053249060764717045369288741095999463722842865993660783137532218988786320526601446698036660415887598309165108529070616708110929715440443106242070070,
  265177117464554565678707720216333423580364815793655849931542514739571917067971310553868019635920159952399692949316328076750679218299483463214,
  18094664702190555533179999740715122412217282187794115346683271903781512035654731342108815321040618118422234330350895164968,
  4487146999967348877079640543817209610833851438638736110367670075181774488324567962778456808580146273826,
  16299272730918188786668419660286762254400089029408867954733881239440764080771015649144079902,
  143132142711123251294756895401254434861228463278205443935667732,
  9766785894752216196432525251624056999909902,
  2365219787389603116551,
]
def cplH7Chunk_1 : List Nat := [
  3036275492487247448635046795028935298774861301688079466347938796627555132960567222108034824728619100508777083374270183946893069765108055371544092770529243535801041304701528671888082042186689965866321489882884168648692726682826834403620038999032546318193652623217635960096442026135619356545097203001784813049050445583727746063149336182762806267430116359799068912573230728576445362805896664430421475015013436981181655365645207905736380923579493169963365638533770334398950822098780965486938100169120353922983180982122978955566885609535966265864881271754009247095474254622296719210291159072947107985189089009384962406456046657064063404853367604156525305973972248981590402293012162060624126897997115965973660468921613368019992394366370020497214760625866578252370487588371302144,
  43728656529993275905884102827921362247001640228653789165998687355797770814862942781754841791595681325810133319747865340555154637447686121113971695944415672911082906439480835091147563816373650705376539869722355005096349274465375275769862360303086661099087549438361105501278850579788872260747111198060718826040080007515421101136111066603379382688716240540252366490369493426175524984470951167618,
  131390634845470559584940965564471593596254264455780225812880938318575855571081322550553111171193557485918200901211042831577057926360121314353863121448238363284519290079483990861346696139923435412838085758754132988975132343438112397447922396105760747622781489504315107807974151942116247718449286507635930594841231929564156440112357622872599857379841836844662,
  26574618912743215890296640195451376674384252238467903547026123525314501166619561189398248700502690866234495508312138342997575729222774655276465274915803923427275380754710415366532196931550484900030595243849759429820504640673126606492676124403718795385610518536376570302353685876339889217429114889615489039680664737529706151884397,
  21466806201763874635636565674336571874221409637793277137785775530583260358713426026091637959200346156200809661474263551372876749357687545787068220848469722307566317073923815958925251493317801183018920136174248130920206503311613731067767692630673096301915076237910099412890209690916758346815903644751460,
  17756925903532175598000967023754014644575499201627184715273499769082739366572212166394818854076433118149493597186875650476199380799019062906415803174449449283283335889191520487295852909523312406464050644095170859634544206617271581952896996283691736887894984487217977247729190492,
  15401678922725738599666846363862039945346480426324741283005683911824494926363714870566585778659889425899910623722894899940261064521555974183555538090535577552742014411105563978128052672751235646447444413235471681588791280585121513941695263631034501239610023510,
  13358826296046090065745525822718432537316261451724917651609936438184938420121035619540933527146901710793647927006549716796635514613705354356179677091137104016363140008810205358267354352110041997219178934376707620144305866230815006312498202192,
  11586934793623724008325849682991287392557520666946655145169355469191383380893582479233001084012632889074487183706347292437480252919365413572655278695775113425201376172110130044871566944880726149240790841700175448721443108426,
  446822559012070723758410014666896343229198096859924631101447339050041106472622305419424926090907961559816022833441746956887146140101282961698307654594232360611149366719630827979737297426043210203559712785988,
  397253374150697919776962629339961631764618046065224097519468158074797623959635592930563118821540636189184281541203143018420336972254295327717940669260187402446696376514787621068415642234014883392,
  33202204940967998015990185673355180218357336890494510384548256878179999264336174544657838121535484520649214800011303229072699937392805717135043373051325843261439710545856837734899260,
  7210567402244115681116149335541036521452438494050085181635654764536913093679584737173614800466216857794127776569557977887820529566110932754809170756982954922727990,
  6254170119663933968666383754538954116407467254602668121214092414078205787070304779843175780989857313339782877817946098267405664725921742939233840,
  5424627864666851554421147860989655634916435853555964045217681601209213537897995500679882097910593421111267846446136743606355498,
  17256416990461879285030364742783430056539000664046164171371312771204897072558042348172977771057172295708175346178598,
  3711681095579246736536364674922712442416854514224263989052592219578400190847514,
  3539734844253990249909428900635941939608484320998025675859280091944660504,
  3828361647574655736382991900170,
  3659283550982598748538376,
]
def cplH7Chunk_2 : List Nat := [
  622818176186404708493956091090820812304587767215351357122265952726292723672953360842361878912476701396593442227501410812941537578729369522530473446275273954230525667868927416840525430266342240363264023469340328893396918772270074354005853803795986450052737875350236334433772365578417228911796514685711339943737563246466717623071117683567732742316499025606136725469059115405650792472149975184122606697971623762361790160821971928283853398078665715170387558062300324380866995864337989933627839346675856522545513495226886779723427255283762399635520360980148978647483701667575956418508376735122276394511869940524679617426131191736203736931538455822054941843343283790237990981119232878497570735014004894040964199895621298056805962745586,
  43728656529993276208794797682053547673738501184022163676042979748598364862875187977668370316325249453971947514483693297189767520537467967636260264253410840274661065664823442566943116297853412400638298181577859854279253128307695364818859551568193490729629446095495939996420642360380992139699415319259445776322724152364327247191901195897991051777004278100144056357678335397486139280045885097602,
  32897784780835347039072676613971892689803922123157751091295013811267510488785367524937108255239109234977163113138084852398720901904414459460472345244197844163574286956257717804048501618421072051448035505849520784789602921698177148635632881696223967084556773007050448773501732243658799252598507922797340089023989861901079778048112126413794772763469823964790,
  26574618912743216454098193538337596562035758675722746869486717928270799487993905162160079075104540979536459538962309236576790809041804940245660558801108165315457032783557897146237261154481668456449773899876461006448580235600297904985026232838679121438751437702329107517673482288981833817901701232617823330280280281967093787263597,
  21466807330330394712651553560897976348145570254574187922538571838762902989232943270116016869957595261484053208211370045308730234080661077659858187808236049617114582001490200042468452992776629680420086917272788660350900906303566547566345729881483780330672051395696818307712401152603463155583515787009636,
  17756925903532175605688664256450023979080053606242351135788615649874034406363798552980251534599738206784876352867207268416935905344731819363064029502443245675979186151707646124447280301641618620426702146182247164670673725711528933817664216488880452181557993341393211367532170844,
  15401678113018970812595770922057507524932216948244920805341419905549627123047585491861735362547862064402139773202911723276077056442849458779017875176318854993434810566811238730866456909179938700445698899230151515386872039081788179709022353192169623503448835670,
  13358826998354759486564406724981267324039377700846347315875240542429754532462618235733203974711134758273428840595355594021241781474380166761964665737262203352253230058317681037030656588478930545157503604159168476829536928948278998471265649232,
  11586934793623724008325849682991287392557520401703712743991182103454600223208563681993645852572348829886606213653703124028961900622492439722859044170400691701215233684135220536278880455756543577519360488584981710455155832394,
  446822559012070723758410014666896343229198096859924631101447339050041106472622305419424926090907961559815912294979996062917938430349013068241310035556880669662080048982948873394862362804288301154006955198020,
  775824488070641713163471676416177901166171824847845267184895659074889835529118009658819924065291296971117814585723020434246175568807569457586031619912379032153326675106384937869678599767075788352,
  33202204940967998091596544386194996913998561418989655879139143354400347927073465367577876683229694290023031074576355847326229207962769609660431611242123840810701009315949009386341948,
  7210567224430127012687541820233944058826909329226677084967751024999525125244372037432708694951666779390909493794673003106462632906046119569523110624135139226027574,
  6254170119663933968666383754538625746616844035538724481549516088669067272166942132722101516524893744589409205198770415609252883597982551173084720,
  5424627864666851554421147860989655634916435729377802876359625900481879234556725989693237373092227836397434498730868511801869866,
  4933670423669562910291729381060465107235132201104637288999248625203268212985674958260453198472964032227395665659430,
  4279276847808216888807464856072506417646703409405388942237525553105637946105580224612255815173664,
  14824102191522059717197789414319015353976364194212572287809854278239767227906586,
  2792358433480559958001378936396552387692046,
  8882840024627708950386045445642,
]
def cplH7Chunk_3 : List Nat := [
  540208655747807718351286783336710772399590566746888917472902175784162038107421924990720027870830158807190087544553544149484398932273076998052876862457869241154859916179242267827054760238136705034817118082271094556785876229327842500479520997620069182713843886209228602220272131404653026639884924151826500006207089395251633882093845396052168800132570040955830933141149012744658055161636376465090532675617319773692269272593786199023480584512310709285187402134141454888690216575321891557930227503076795208685743896745192583177033848665916462053642154165598225847629596280889706227553608383422237178373361137848687522305208610340303570128939771245677043481310636730529766807243202641677319171371463561211135332976364,
  152948998478413301640263226017504690708535583321177897996312451530357377060527256647953195276545552865991032675619779669308964586954384695735142562049460596884059879568637946360081128324954772872112627821052616308986813977589268943476232912845070973159293107734007658930827780472236959324812795506180048454429351821891906991505414388608215194273773395689047052144491238138336929093998855849602,
  32897784780835347039072676613971892689803922123157751091295013811268724736330657112357563934372102462462103691245397090394396205306869458782296319980357523826493610078256523512184309822587053805062148196610609341517699365164834675089216975664295898689018160344631126258426808047598926097821717033906762778208306700804196065960339349316249301231748650114678,
  27212409766649053648996550183257698879524616883940092794354399158549298675705758886681186959411557687096602383903197285549281078945630435999649832155779036442343841721849965210375029944345220255941337022835379454618716876686782324497486014866666155034838826029018475988448815170668393587414076089474935338758434584719572696465147502,
  75084092895421066076771844552652560959336159341197453045993052966060046725057333169569829164513554983502939613157205555808016744293146366395524786475985347072783683999597076117605373466831694045339661579070202407548466202524653955781995483910128652787011203850891259613241971377156792237795778999879268,
  17756925903532175605688664256450023979080053606242351135788615649874689809268094212505501789118543136336240396474246138722768195905818288401864935628605857042438796162624709746725413287759477900491914715895119793348839801899542866190303503839700028782613707740614381552648855132,
  15401678113018970819263785354937358588918496637850493541182901298630227208675490095401897941705795319914038332404509818870555651950016759836833403163156936759753745105395233416377941549970756029707473069071468717077012628140517529708091851031476923735060679254,
  13679438127151196227323418442463674918211851726566315675248574912701376942203940474409915931798427351852695477254704153577620898469153334506700162745340891791122296345315430748691713259283593267084249736194157009010467984787372690497038777579089,
  11586934793623724008325849682989589909093915600577597958379295488978520610156755516716002183281984680574384672155068804893238932241065033474708648038182176021201755664758768540041821561787432533631970642573328021011109518922,
  10050063900555777444752036735900846371989922069264080601798954372331783657642532870133083160839987908208918901995918198617396566096651180082051737501277119819869706170554497942694225572699147488351030871620,
  9140479870034848528604911088322835205127428864920347061275742591249267762733614710022666101553899283392209050049427774266021017397969757697278177192874894823868763767670062023598411973495096896,
  8313218013458798565727048560901956551285568209711804331865866451982673612495643178445394772174541497571428522567142107686318488311347062913793719990237885882910764841435079838276156,
  7210567224430127053249060764717045369288741095999463722842868220280850664940009683466202014830930827449833799399767706794486485658992390607775202723844526018922038,
  21875107355747617274506967939432331852898036730937526303471976562038931422462615490427015956472755205506233065640818788195969356253225393749755440,
  19428998281998503893769985441713757665272524649380231655041187124383202197176659589001978065095737938879440251357425875967521992235,
  214421693640339103261677763284023663032441811369089623945642468002236613832777752231016516032804774812682317631330854,
  4279276847808216929566356326667291140697151861346822402651575504029779250321094853100480889887264,
  165020125332110164384766653771896253156277111572442863428803718700530888609898010,
  11694154673892876895454635959639782700498208949776,
  63437042956513494308508210824714,
  3400268198224389,
]
def cplH7Chunk_4 : List Nat := [
  165030306632121753002001906771517554582485312322114006966109630357658229842470906932549463395917222518046288063403468128982652378655971648575669665269926861677083194113869461200750947963519191487667976176273753273323271643151874261518267166410217469444498038881541917354654855744242367983535633076043805421669802019552895682821495305038089279921179713452293389503304682724352602854724444264928605842305250010937103193946190199205469438431992323734410661744522921045033988341307811439161381517194536071197775390151202856157813168520988483378790704593262029571770,
  43728656529993276208794797682053547673738501184022170526318269175330215350595973300671790510089525182774056171663492791343961013861262826877537806198283976505037652270739553427974599768757753515279782636505876722112851009391745599914790485179404492207530678821582629134801414486084704079206928385483608522611869592054435030785936408644132935552281580754566849630686353483812434138257642489474,
  32897784780835346711487867063758355698897757902537575327116831958970876676230845780656537536358087309093565937098877743802964033382591658131437540553027478582809837712260505725793016136270440964376198594356028642908248105800199452915589453383834146760633126362719624882422513736821543374123405410706185068751883341913321781336138575846332245162575112312438,
  27212409766649053648996550183257698879524616883940092794354399158549298675705758886681186959411557687096602383903197285549281078943759943579078226638162262317498491236586180110578007367442830708385241492726494123490173123980129188216393320322093415626711865927497789106452116918577665059797646209280617810524212361160698696147404398,
  21466806201763875100365689177044982325106993252995456620650125843253325467213308866561490366598420587949965345609616041241038623962083242200593447026624579823863065415020108379913970277686530864879268759078427388728559727960579605214251524403227995988650582799644514915458869184488804944382786568542820,
  17756925903532175528811691929123115042996574773797336758777434666380973428290096071840556250494116134888157682026963994090659818219887787283609639148217088228475981990700650159232188445763737745847367542671338396564877696111896210162694046945804217455485773797192157507505620572,
  15401678113018970819263785354937358594668186035769006480128862563063304106899198831469502234818707728186851375327487920322079088654597282631086149888223899553856867611512147892317566443266462088047665349455710802235453343201061465079545825374605005491709548118,
  15401678113018970752583641025820686140491793161310295870774912200385093331402461332008607198472170097127002185248351851388395478219955495824012178833699424817231492360318591550407527885209920898069976258938574380510712272545483328108155138226341015292236269142,
  42496090574109121141982907976551812537600863714878350123745853614263063678413243157865618795329909225194330200999497343120563987518272096189391982008767874196349805783769508934726501575843208605772747406004541532529038538177075788,
  684269707682836364118093135547326523123138298331156855199293203507146940930765095992167876745150393719965651378487399515705363615106366146780430526329012968386829591983736956487856363671105785346970259469866497206126152,
  9140479870034848726484705523995035355047762809469087712979531008086693651577326744797931384660906782341630902207637870347055921373788193040785769675282562855134266132526664113331135789473472064,
  35650596094136790650531149919350186939902494174764697902528834528950682616156054370065328326653018942679959925006015322161032293530201092456586228375314828402111574420363068543324549915763263,
  7383621019897974457462936919594021397967297017907287225994910478885799007927894770865781555677406062381186843207227369357128222275697595140924590855150545840873542199,
  7210567224430127106318786261145195484440208201243106715076659736169505386123251361549628314521351389098000237253456802726366349688599444696826823342786566215582262,
  5688134587820908656206982547530551633477918441399600415365098993503712971175828087977972349637107626553171094907095092330599536395820,
  18528936655043128865976319734492285350110496960301174115003670429472268324510444894319426888745592953264367954279316649100841,
  246547042807375313336240892139059682674206685765746563046892947258344225770195278007094205464430151468578,
  16299272730918188786668419660286762254400089029408867954733881239440764080771015649148279326,
  3219370086530025390496680397523580154805503379077292265314836,
  10891030238841545670716684274039960187405,
  3646283194573758436219400,
]
def cplH7Chunk_5 : List Nat := [
  165030306632121752358966769577536857743180432201513998078869978901211026289632131633648595771949864822427827317409803126165049011992682295050295162970812100427620682757925730835628227474358727176036362078086680364819656098470985517883428324252408798763050681260841131746390914905405134710676920420889048033816723985498013759471370908829975558313408341919651290940723395538197899652118180018953389131572190435481572708502746225365367461524032015946015387905880832231880491232754303640167477383020833959419086209385359238611760619584719951661409000025500015396538,
  43728656529993276208794797682053547673738501184022170526318269175330215350595973300671790510089525182774056171663492791343961013861485770097285990576313200003963495162493067440864645825782940415587869743389417426912057302648787120600469145333113505625469928003609140550702682829168282702837241496109340557757763427618653001396440427008823984516454220697935398271986830121702596161636636034690,
  32897784780835347039072676613971892689803922123157751091295013811273064167592747416812662206336546709673424773483124965244726570477034031870091618186889409504013721607121406478702581245105678422272559509597558929787280470402162525919825735023066765272862752692238315712977409874996064747091041000117739905984329805635502460452451354798753225477369020159606,
  27212409766649053071663759560144109356404239633468546431842159423790271528665322247437258598452399935428669555875258568403363041505887311169877502991734024013129013521466681439020714466481030912203939363116821054969716866906106992741585764046672909033799225068015883415617856086216175065510869120920389044356685384000385168780647022,
  21466806201763875100365689177044982325106993252995456620650125843250493856192999832564949033552242782893855668090801864658789469919055493673155598338713776628675800876297744353986957169575366499832386167339096815644197425840202831722470032008329354459449273817652663602628403381712050861006610979882596,
  17756925903532175605688664256450023985708994157912599166867763757006843754850176487013020594398546748742582573745056585718490641422590276588223190545192483817529000262579262509159688485108388971086222838733535140679526776832314860026607762701462949919433146425899166972587810396,
  15401678113018970812595770922057507524932216948244920805341419905549627123047585491861735362547862064402139773202911723276077056442849458779017875176318854995661430634338646521561136790724707290648020371160329204808274809544856040091539005339344423364589520470,
  53870194723622629198785933717200706680924999665511376366749770962094167998631853852123800079050068154426116127465110138493582657206189237072817459245415985611446897610482890194512740287755156535210846221670062944631833690962054943379331652083330391507016964694,
  11865021228670693590019814165542328987360553195640127245633565101265938774309407269355754206165817253286903000295114978290369801009253734007233843133994479525440071654576964674005115902010075026321101593566551935262744044565067,
  11050162986911744361442875010060078875776497857138981552362658496079576768253619289913997609080150677057307339037667236525950349481076997742203963093348314622439974944065305998607438979876116067596861267190262123208264,
  9584487820201661538222426579528618196032603432322171654110680633115578586181034816147131755073924362183902627156246264687497861617764143161657508418382968983532445354251520678538714463381233147140674,
  8512735245781809705505926296581068371461526807218161565171339750308597670059792570175593463878662773898487337749912520227437253413509086486304959963086584576431242903601147284684525117,
  7560827737924044927901421543448992953277018577602397573960721685564452502599709240207989543864224740510897866049292231479119880815548697604566514192117359445257163382328,
  7210567224430127075101300757836335137631434037783048223458024678768589668163828313225587120369728710091835745415086793235415925455934226946510032839582941018332726,
  5688134728091412646742906603663132012813587429179018653825470389843748482887242727137395621124554203098379077151210569367300731831852,
  5173328270594455294057033406247764239231525163057139278754831219179038391322964559673011053099667213686539668094883726888,
  209396185195643655528982190707054358430118956415126585884416472658434193197425177051599650979673959258028029627941,
  3891979620501130660061149207108762683589951283920713307746279601409584681486223677980,
  3219370165920317231520336852796097354889538117640583194347028,
  73567509815684077795335020157504719953421,
  3651010177250644182702600,
]
def cplH7Chunk_6 : List Nat := [
  136509870129772457325887373611734508303923793983260944722930230493825167603971119152881934723920268759389229742658949998052267270645970089326053773154654770536574572128751244685879258159202135841596183584811276715433949355856160940721258825465456321371704962696084599361848740121138747580052238278683076937809642629547473633969736079620154533640319139658875299639384026163614905066098939959869360786617713096596502819503829652358887565678292786167543510947669097512477683998413891478899914505109703706130963150279649480163663421373017778,
  2490306291409070478275153399373729404036810396631076021767169222565116455050877889256392550105067688761649711030670691068411684274024945295043103006625812820225913299150181079442897311063431285967653463253137225570785355652658758561779743611723681448057181455505260265846513861645593889035714577311946121047184649835334187158097030293565074153024466396024920925335032939231480099968435233683074,
  32897784780835347024829884230007011383603695710753634180340619531312796940634662627852880231487374483256238669151274459178829188923953003318574149988763349647095672891522119204601081679290494087665004544594969106012869153048312098830074433582186442180564113661813087185503837304250755529087128130436536161790512047510022472553256332390990997570839249946230,
  27212409766649053660777911911891366740674985851479952994101207806439901153892424787527016443510480034242345298656122754794696755667854171132730303484875597285767655312477561414073376579682171904716623042819657764851067412599732540292528612331208513340441291511748893758007253984221600821425551958008323126674685918076635456378459758,
  21466806201763874886606627036399570260683139503523341865167838177325344693156407883482913751498308798677438144967811675325531237816565462597835001461010628358203606188685392572145497165657298187083205293947670860459072611901609269386225732316654062919006289595983299853857191650555474951904331419966052,
  20472342948931138923411883769155435396107161244996101813505065394834467098258814964569398692922060655051928319847155650430947143594813884656721527606411697682527578733497339152192662416691432545758880342374112579716605604260416326200150773560893066404536858092399385456879441388190010249681313378,
  17340747952668140239930336187939476542070364849846046031043569970580751766863373254399904090936077281578359762181880994846453316314275672267446226199810407268006636877563193112036536413827615137199135464741327923192226369042522330263968265468457059358021198965636866634379867,
  1188947568462819410622916610252922843918710141169733970715189457564190753775185401518320642635870784496433769519508565128962661124058186104023920183254114043503115231408966717339647405483088778109775350477094868224137136088345403316503124804587227730,
  725529408061734447006610892992745533543257524923774260527643626947041233822383262864867574701385633367544725021603361834698056547950943931481259903538816874915541980771077544993954449820753928435676318586106247497899283603747646585076302,
  10538255804589174889908311672383965885355704523700652581111940379922172380596176546832667808460951160838075346579271921033435221691362107805717482702139157192239697017495353234758540274118581087667170240773496390,
  9584488573382899148508646926646821897155957782221490745859034887723836682258560315800578068949752937267817907843944800800771400308798902407777349406668288887868579123464641069021287770355561261637186,
  8313218218464369849518432505500088009069360989976690686879780456172671535121577480551909395559733569529927008843339216250464700767335839620430464004928901622818433412492056674180668,
  7928102506121443368643149297160378908978578199493153250993214387140842269614598353837444069899192502926983509469706825938510874292002309579979643550540606610099216825059990074,
  27464220221181070732929190916937799220198286583158723635626372133253561547173079222413611042733927957827033587714239271196098514156606788712719371134669162036,
  23821413783539870336049511238089691266927518131568398035543635894844579019615948042315590498472110325316033661950487939282793641692014259758,
  230004485478811087558182364908321834353799331494887106818042028209919247746115006381294543394675582680753792380686137558568,
  17921239891936826595915464508655378909280157307084664339958893646475782926242048609248958217848222647842,
  3985387131393157811431546068440462593638479580494409802045277789262849139348692123871773,
  157375455219373859772459653636833432346608268330042708805850833144118248984,
  3832080308118156818594033311242,
  3654556568306812517882376,
]
def cplH7Chunk_7 : List Nat := [
  130185957078716714159762081976063346823450630370457503329666227118796760761823927303800681819753392219434738075427107998208226727581686299297107690659131560912194272672953137278836217818231725287061921972150953184789155035880810727895550177049805684310322676262747000544334893161456763424932087807977505667791082675914113641217740272845802256391414180473171796520700519966701866433369250551316884548109543572448035352765366371261007060363460967432337486124110809814950373761111721967747348814204619983601436676519451587753394833072,
  43728656529993276038407532306885489975491343893689717849152201110898870401281678113520801594291035230898778261210338636109919608316004833417391249620915677243916078821671314883072296525205174827618673948792040393498071923129422561007980639131852216994587986504227736715134600190731768867096914634858836059105109958577382655878399582206179208634065187951521596762632186618537939685914651395714,
  32897784780835346896644752773643490129384003156911033044760045895955870973168259114007573370930245451246407519111789221342132208214679759222007743008812766660700172944132204415337603877116220324817964915591643983881594795049751496949248305597737871187470313191339163128433247572569203046953363696676818053439795629762051993128796705437647764298402755074678,
  27212409766649053389806108485078822933104757499361603183863938168469277321788939915684334566525895547103568002770399850313442323591706422543377282728854100997152262965667661591405247930005001034602513372583166112927559317354705645173847915151510148617637146946225604255480962605383740133043265089750942269440699254344239281361078894,
  978286244364025866930396910328917141888383094058804248162040827630917454295421317092722061994794289583792168441696314526045522213292873165508662133515040647075432270120358554725489728035426302705075015843855370513664639256580915301552560781522794641978366464888110529847194363100458514411360191760106377971302,
  20472341729892611395460726772689409504588260177157728066604459931683869069248588450892366172312077330281675476997195887876063573662343466375193597279558781011775594891248123712018660385159636054678570362082601756179180506826216357165892143450251195552118504827694770887673495643358186916814608994,
  59230905489180403469905988664367591471599111437214620188456623278266235553329259603597751852250796602130648108778630325066340677207057855600222247235075906038021920870195813530114047060911408034439011189034198390684796373277756607092215779894042785208929392014612475414106,
  51374621127722386549745496480176210992925962329018665400139617078940075829461258189246590382750958580190157221235383509337268604294849092948865611694004073676107846669421030427750639913263829756281993876038816797562662036503507428240652900968951225261652,
  11586935079359787301443606083737499102707262093292470467605554156284006979508850995291529738617854811860605682267064873635394749920074451067093386999711055066632355281048338645623352337198648170425590816049826899688704443978,
  46277119526120113344903490433563917615746750549539189090305190952462209985670857940644099881764841005419403255137148967461361350575147369643026168442327632118329770193564175053647618486014708349570890295091885806152092485194,
  9140479870034848722527419100425364715183533980292923480918902325658367460748679941510166064144857871914536101026822687906493743954935034782512718721843266230161776703020675943384254035389992512,
  35650596094136790538504908269110609475679839754454916493489616000201119820732558680043530561059370226265375489718178645893242931482015136796218572407897667064696760951673816195301398110972479,
  7383620837816450083346884039286449289661212500961423302395467409895151665106096102551596543701162728023174097690088944649787933094843187019051225385209014071115542071,
  7210567224430127075101300757836335137631434037783048223458024678768589668163828313225587120369728710091835745415088246172803442632979291150873822521131977089746486,
  22717870505847807246096103277102298021757293259196243447923669050323480326022896988276734353894045474708300572933134264193752888247852,
  5173328270594455294057033406247764239231525281613407207314226699623016375642790068478311865526467797847013195142697846312,
  19242784809909811125688664743947290326345373971118102291459865471037652891849502847015686806848779707571398911525,
  3891979620501130638156123364817637064012800155437970663331294011282478046364831447580,
  11260337488950655289993983115607785965620017624227917376521748,
  66518560755169093730793691314193964556,
  3659244305437868888688136,
  3403571032273413,
]
def cplH7Chunk_8 : List Nat := [
  118403438208330693865832373295096751744593337517999623936570111141565089452723432515078862418203786664197924834387781396459009336732575304080827283433967655447925798024119037233740281896828459713696422490196502523765756869370131248929127140584336154240535090694037660132225484832124314301577751201956127788576837227922893021657531411831294187350069981341160279561118929987141821264681807635576854420164313686624937242180349209037037143814750942807159247245997274661321087636983739281685225928616662951456301392685821612,
  45852819749594229593913213774256980805538022617537231481804705418791055891466523298664912316181792552145631897782029368124429260149654044253982100432421979792895030903712432023449495594954146202647686952498286622145115652277445018116290069700061698010799086875595712462389103130087643837217015628102656704317072151300293645915966642345243726376437642589591690992299983431831964953215188211117065860,
  32897784780835347039072676613971892702085184137683597652546254133543525623543744363362204463681032314555721963478080752300010612691542100939812519832190857764762384880766476558169071856479878660574002974098194128893182676420440817652301251376970739080204084053746852457894097667815514759015967465214872097490959809843046951243463097251602880753846030698102,
  28534279783473798079050206604959624860296404673694366741932958452074989408176841830360612297151933513305006941303678996892122956636493380058768822402578158916567136177330549120434207398921733675093943410056630847006275667688719462692275895524829332206910254157349509255750717733075699622739533794606209085193043601734963863664489324873328,
  21466806201763875100365689177044982325106993252995456620650125843250400705107461790028840094782935032740540254929774862862121126796773930615994415725533923924146082087620715091685522785434926556657771420979804926136134250222311705424876573836488273625732144878775646723451869539149678505494070261612132,
  73324309468184634840597504445949766561851718106638137740227590787168014379938801923408036293470268538577089465973833550593766354005759403737532440266600307083058687458990585074890148968832101055656786886996574528630151775651922538671928053276149150818763046399868934852819901919369835895245728595555,
  17756927397986265429506139803463482695025071287772508355692875868073690869810591121966127070049378985195396830771643775478740466089930978190199183115749568433050267175034970201535185260031632619443110501019964711927522241788080370925000946972860342670764358619037935435632056924,
  779031269977847049732509720300299407954590517713378835463203270420091605807656296695594375178322065299462735446274833140920677727051989999510419030643833286073793892381709729607250719923452796173688556992250823246189812944981291279967116477859409,
  13358826296046090025260461449622134215352833662152713768383754564970038356631506869079373060558031192167747906350302288544674385287209194827990274456171737290079921753904571951417273256075458774755122392082096374357224981742114349848991893072,
  42088795022318766618687400726626424473362912370562295189308669436847301938439515981422184532606565498397735641777538188721620639127610778638904450101834612055623453135521745773992633225955369192075147569355550278,
  588978430878106770180106883353782528360173827001067621532546320653300595729740280982886057761834200166675866144366523838878710622687906315090804416406636154971087457185238681612699111832467179072,
  757641101631486048011202809000173731607589672702973893735249667065322105008904306307441332095011032198357240806370137142818530828913642048423859003820682648587233081158579040888358007585034815,
  7383620837816450156870437131412680176066773198072941276238499569837573515390209394226819394069863822436352242947539765991799142081125831369550667103013443804756342327,
  7210567224430126950219152497672712956179906046716950596569280748834861130454288510372983250763770699152668593475842777011071411608645100367109337873475304761073206,
  22717870505847807246096103277102298021757293259196243447923669050323480326022896988276734353894045474708300572933134264193752892447276,
  5173328270594455338875904608328420893097182383589459833963933876798820797542678008879329431582233057783217703344624633384,
  4705114652637762714272897397901641925233915562364572913057780996016226907969640120352786709538891504614901284,
  3891979620501130592654694088542869043091683361538970577143625490287306615522410366492,
  157375455219373859772459653636833432346608268330042708805850833144122448408,
  2539635200701522934332703422986,
  3659283550982598752737800,
]
def cplH7Chunk_9 : List Nat := [
  115628357625322942727749621348023205367501819688116930949397122116455647869871536625543453131380832184875771958918825450184276396247131417906001376480826634498147958557143261992715836394591719750876209450203648561795134208091711585513279462988160306197247970437972125502614382946894074285698136417325118539590537820969223306841705623286343311322124394423073248000448145928044092172874156730717078827835696441662701721049135434913619691576203222812293025295240720334671809089557905900189936194871451742774995525945003,
  45852819749594229593913213774256980805538022617537231481804705418791055891466523298664912316181792552145631897782029368124429260149654044031038880684237601763671531977869540269935482704908089177460786644411179738604410853071151761074769384021401544301785668936346530435877687228819300753638391997789546078585037005406458081697996031841225361685388678416951747623751342131355327063053164832123520644,
  34495827574349204841908020686363831968573628833599197310370479635365519313201383668173155913082789512717046088536675943108909581567761199965910383228062983383313994619670830824789115684245247055826719359355703815021548383807872503357333684295515129919620943714314588767210605471367456929200179487672005322060600483224533302211948688629775734231855920613427250808,
  27865507601048630948636581797776759542451185511915471865959636793795366372240623849373732631805543646427571749470415297821168873510978520815250266954089491636409110295550036451234820656568862445130014354506454981488258573952161927708368037618746734159256372963070243495769802417759572953551743047251515461309719352722875838361183677039,
  21466806731139486462134482037010128840700697905052097867088797054732306391090431078799444241634045027697700022916647761961269043339734084799848659928980724152836640912425430360450643456908904891214003227148197568732440396196060197471912149108385689999469694066979798747266095595196630424025593876055652,
  20472342234744535886892778431902054634762475876857850901688382200939470664110594824599689714082760837266635916630409013711232226695760807800148639611225818779789582168984823570681231934460549250806809425857741636191167280112836621236517015044793760065218092387162765569513821240233299237782160994,
  17756926960879551340339348669164691755471796289104440871088144526484450725372864700124345392723679156476234153184224186960068987343684229638433806289242887571061170077274300696690853566028979933360127127483813428314272240636173821708285504966049148798994861558550062295077713500,
  14688184845942469278239421512774642652113907905456713089782861979848215714211686105354423554402473822175762232998457926149221106238669026286171278194698004002928713005274076824287793776625223181454935703145942985026158970583133951284764103715593958177364,
  11586934793623724259168289872407951401844097878536383046683600328112492596080661820560993083552003946153428143154994356243096206656077317567449433869433592579237592985443155031336574673344766986181816223049051140590336482890,
  11315366009398168172855199971716240870819619363660230627739149160882865055608949924976705203421615754946421329699530113213253764105240879488504893698845368519509572653886553037808418445200189236560934492530084256521281097,
  38279536076805713178320202437827508676168154777976134161487224409115534763155930573296972904031631559041476986374890385199260774524605956179181246239932113039392226111142219254583663437425676910593602,
  8313218013458798540533131149004949581505397272673985903487636474910739912167766181812102992069006605648634492509031010557163628687690110512782868927638642951533434580598444047468092,
  7928102701629991387858548033976777212857332136700677074619464332378004720558181914005376834165059850332974226069889847505244344427165862470803952032661556434410464342777529914,
  6557972687396729338707974200439216599653658738846432446242056065574242437916677554890489777621371357301404090124352159566559102729263375234988841203250,
  24393127714344827224114699507803843857333778566726039588396683156320848916086730795331164670435440973123618469837299649825580689092622602185263,
  230004485478811087558182364908321834353799331494887106818200794445029089507040549878135616102617505521545584263932900548136,
  4705114652637762781503049473143892082398658669100722278020433677081801093050001001853002943659843291086587428,
  3891979620501130660061149207108762683589951283920713307746279601409584681486219478556,
  3375754207853307927259409723766234771285853463337857228230413518358,
  70159444633182599826264330776610315,
  3638007511615597369624072,
  3407973377949189,
]
def cplH7Chunk_10 : List Nat := [
  100291613230644781624761198910603809057296760966317253132258914997666482292012644071627994478580786657444742052575450833536392297249485916753668019314067248128539247689925610264937424690761848039968249938182598900329676854656565873582251736712264052618458078766741278895728084072420712310659101499398177928884920723864571097084538253562533242525075218615080373731849949717375546138090360931134190329546895286758532321935061557366154776178309378820877141565949734817246391636933991305817283558491813,
  187526980426369151334094695806154938798895705139772686808661005465664045817254145191242636399193802611444332670591073918456230287725396883924501791379675100184570748268047332634186756990051295462060169144271726089790465464454325215028605898846867361304883127587527983562688404417631114117382072597964003597762416285458314923085051718693655224421671360327647867254722407568626209509033178057395122479749,
  120655485392328274385605881950876235883093220505917749817846377430872778883444751792467406897084137650965048743047340361900854229262899524281167619312825806403507332641525117270675553262747841765932331568181027008632370284738735791406070788012725267063146870325672396679470719180230999750114901465179802264188179806195113149058395874742532118477084807415331817080,
  31373772412143083884122244964178630076078793294976138029024758036190139797124301113780744315490095601058541518927933367701781422554400362633501947258692268055773562646411593040713723803915804456315793011524323583550923799756309399559052983657881629929536727752665350789695433549145080921237957226150550773611955892383756386415390875813811198462271092,
  21466806201763875100365689177044982333120890642600063300005010013221125009395547860115446149139242746706488504389897644858830209586045454166491940221730148904151859004907913586064105918605688490008811854361780608907789534195760720883370671398040075034844645493495621247662201354691603910052694588393060,
  71605770965024057461521000435497818908058318463513806386941006628093764042908986253328160442842059119704188931615071826751724955083749417712434023697851862385799499471670493237197411102375098687164830944332592313115382593410080604171804739527489405096448287499872006692206935468134605366450906722,
  1214680820605888117851384697535256644532795707223556619569867221348873796153401800613971225544758224261704570629486744386936219674539116020540748377545758579469946347598694424239378943433975629269190602700031643325082119440866738371900806435806478463263522728368078093148591196764,
  14688184845942469424499307017266615475576874387598508397276784227974184789608711362465126321234580395039662213931572540993979105266771367527573060331993705405227025029292306557515348793371151343497608396571297744392517869190675385608982839282424992223828,
  11586934793623724008325849682988834515330620338434524450251405605226368811442102874368716770084502660186891838033027314304316123346877863721848318185935772251438702480872845266175036586791705764896316623896263837890044882506,
  39577568484571875205247577257968310767412990065632581091960190353644239685223349420188015688825319193333219704225423852311514311925363071364238925916554869395032568292640296973004216017080965464382850534779263127632195145,
  426123198520727847822580351511856406430433365688252097226569499063531023476240449351715971079738580283943092627506250417536582197531539516938782351841171459796171335954997902502617791788524581964219970,
  8313218013458798518938197340255598379023030972929980928203384680384693060394189358548168031019500493611643824948705010804848943688001140685599340489132662472007847642473697648844348,
  27729992969570423146077531151882315004757220178529250077512958434594669288450263655646824234038257084775597749644048049195233448671171038480890623572060750053485057244259157562,
  448604881763543846374715084417177316037379899770297819765025299856527500473688830970072655228949517606203992748275009366328729456064265421862736732247602,
  5964441560643181107468745616522466462447821717233766263286509891359861182245994352390068898153751973928790633788059383966389852446031611438,
  5424627998439228674641295234798659714622610151521954561109405305032724920461982358019730689333075109906340579789738861987998250,
  4487146999967348844054269288200275499724062604046556737919265960831082893250423371933592977171852302882,
  3985387131393157773471870325573260353549107359168481959251245067553257519477587402437149,
  3375754207853307933111125265227121855593534589655724317632727352854,
  9096028185218773965195310536421899,
  3639190412461421761660424,
  3304449388036,
]
def cplH7Chunk_11 : List Nat := [
  93403843446303887307219352788184566581336247644501347139358217123741147037193939703025861264027549434641525818880541620614763670389749449981939958910634165051396220069810990731077265435019079569107747536403523578250467906848419096073056294751348346612263267425279105257716165756598865185541487212625052692802594779058748648876104986707374497395802912431711152367565695493691429103284734544406290392032519852158484056296021508466345711443952519940802246285947995731216308680078821284644514,
  2673946019656250865487715584923348667972917758420815022694943984353730101218743637611428940409826771774398061971145267771136870655303660582599799580954284343071956237895373082171305462625944088693573834633340538306674508890974525867700998591904533502031879272333192999444760697844623623976461771386318045002928835978993029768692481676395818183763745664694504943825006079270490600759809990240591069316741,
  39770981429677045732866387022087884196880167245849741272873717676586187509530230288244579025000401014895538375735090003595725501397818206124645554853108231392835910647006048503538159547840493869276390287318360334909366556183895092789645105636267314268376999612249062281263322814800849443757734841568408233607153390082039654144724440647184381461297422173814164368670349900455616126,
  1240125144863077692673496964525488670489818817733617309719799985141963590411623385273724869591842943576379404024262951102480444667567144712212217206332426812362489845016018931660251658308736693221915012929484541666582888167842577023022008481491046931359201485754304556565394855972224041889576212459290466375899281060228892234796694285321840,
  86566065353029124933804532681889129158216186828108771316987607268571364663963774824680454833143527398175314504229544482846479426417051647322430992648775929078934604026477372500835027122753418576139876868250691994540596237729303478549275263541928875559591506080313850627849520770665514215748947735920956643214323787372138,
  19523946504490481948201421962080514572432542311612866452060303202645923617831894140691920589777892553638562590649249651724893395987313162732419593363942640120388264876119308789529205139647498877986608565391745211677907741205604904844263053511305911984751031760348281613630042672454864739936,
  56486993302517322034746159234028856573087942206794305635973342682521781094452477309176191651729410436092962341192254560292313415989795598456554696969261796664517946478983374402642989979055333392992777317364998025186477394827936938151752048028493862577939018430809688,
  14688185208155961246885034207837264192515712788011701950101042414332435808077952379721669703216568805698314281654415121455016337473238198084148023539021274172030168383095229646178598085132912960936977853854240104752611391654516100462883980795441661871700,
  44560380669837045810575869714417934595277923725593441188607219774955241755350474575468776291003110568726475558920689231301161089665975161129619918227651934116661242247220609004809896349904992926100119849558784527294530115624621367312974,
  10538255804589174789534430779724853706380265090542464839771483517886996294050474215219273310468408040270010885358747165302482745485608878751220830489962269316949545314569839130620546113612289129094592276650264134,
  426123198520727847822580351511856406430433365688252097226569499063531023476240449351715971079738580283943198045198199231040140285588534318634636432522103666629722970547974692952137874448588319483758146,
  8313218013458798601718358917419241474861121614111732663313460769210353917780741856112452699063216100222614614834133057822856398619093978210115519885456390013520867182505210046062140,
  7928102701629991387861664300441825875348435392357531248931675392315551314469888191749486346778615541009833344310130325556244564788184966679029907231263066885775170895580497466,
  6557972687396729301798078672268887325512676246007813409728963636077379586339077360891069630683022651359526350933059556478913196366176641493182533600818,
  23821413783539870336049511238089691266927518131568398035543635894844579019615948042315590498472110325316033661950487939282173803508755602990,
  235759145404976034523871468389199665155702212314429675555705057735253174085507299893216596575574822946358378416674659783158013482,
  246547042807375313336240892139059682674206685765746563046892947258344225770195278007094205464430155668002,
  3985387131393157813156982655138102709843163252613195011491305019985431180206852242292253,
  3375754207853307903865447144513685584405335511134035745099554496022,
  70159444633182599826264330780809739,
  3633280525557713371929096,
  3308748556804,
]
def cplH7Chunk_12 : List Nat := [
  5194591751877006440436860208503705785273493554256699876169767092991350843722826842270731121188967792427079292281762620017381197420457370747719157634958862219377202830500030311923484104938323804775373416385341190911189806006120863096011814194658782584427666442402052305873415760306129351701030428667406221671183069626849149817504624526128372963374119648100553899424085662075530155417534592391888214513471066462916140618821855973040447751581737348030996488485616722458134554541561821011617,
  46953289892042429112308621945084548817142666056260374941226001782611319212803162537337540327196632423674399724311915395392282297585913970385003800344294429474489957120316603877115327873783100915362068616667335278976552166988443842292216301658807264623768392692243880487794636019875150432511995922802838519911374771371901024769516347070141732994743590463319495016012188428190365300520890125050825109125,
  145863531568921376838935113923554125507865508385827920910179568796498658237960106513932414318604996553412468600864200276669468481497839842000310031017016878944038991688494385852081208397476565518057380885039415175308751300617081945016515425153985160817218666865945455829924393558278364659384737339989259757256323120616228980715858234062500433342793055401834693332088616727248212819183232,
  27865507601048630671161455088720714683499271679346281660276672684512539977511874473660758596122517040234053634836889446720964939357907376684418337514346599421083917276843685469598973880325121059432973693525162099637820740971218580658020265115146392184460438472935018757612505707912949896236303451904964883907276036448501024113744920175,
  24749542505241200515052795240152429808499398404239039504194750560121857431319541479462191699793878991393189360554855606005837296811248776515271270711807845790295034108318573795007030996836706199355536366985100786617683664992120110531882431337075030731186226952377619332239764311146034336838952694412236546134782534229610,
  19523946504490481948201421962080514572432542311612866452060303202642627659497290000225242233687357470679288635573545184018607258186572451388428790420977581021330989674369661925125609329911770595271560516571149481393891680049707392239625417085778999107425902548528943466911698590452238255712,
  16149830029036980275861143972290951790452322505914104802993674335430999625068667293672257301745154231765043443398975790921438176969968053989159394432726611482975637821518743186910981001034491103211792646516592675165760502242006768437501018685057957272875934385440344,
  51374621127722386549745496480179506951260566392432571760892649614423912047035077907680320815134113459039798858132467401975233705040124882791864118852980187695015075992115677070660234393962400679743664325704408426862949392337466316365587850341684455939668,
  44560380669837045810575869714420793383427363270155260223038943684942019655583562521716480948211458661974613651627963438180935394644558396636665031096210552007220575776742213678735268947815857927914729208580157135167925312936630101745230,
  10538255804589174894470752290006158907561723334352187244047861255157985065557979765113575653964372635819151655684503120862361655916200061294990035851968000372678914670916273063617814978998753219544343307427513926,
  38279536076805713298607463483220522619591882477361221496670284999709686758316493687957116636619280374619731618122862102989134436578021520101127537668991100422730287369632383959946325250530625265343042,
  369602958066116017556302808098764664550302046990223282472695331489975785312085787056973584346962108001302862587339748892355975650124371783715841225998605268706652114840302098485085756,
  31664090100257871643057046578746013849599205866331587204502350691013335480056929154069746133361324806832518386851599911758266457611067573013548198428043193153221197897404515898,
  6557972687396729367100111868371819113636054863712258079500915970284697911335017006467799161629429907786150996234114908785036919283360160385330736793138,
  23821413783539870330882467589890819250462175536554960169650009198111993706339785232379265003321740015204908026628138579240162010325084800558,
  21665449624870116468521216656782434484250348338314288566516560602496605230353257168080076556472467941789462226213926059463266858,
  17921239891936826595915464508655378909280157307084664339958893646475782926242048609248958217848226847266,
  3891979620501130592654694088542045136825813993948903005053794554472135083615278073372,
  3624688480516085953130101867525716352361890824082280115358182685717294565913,
  3837036908700943281079973846538,
  65341074609367735522114056,
]
def cplH7Chunk_13 : List Nat := [
  86989107957392826068827589044461889001815705816836634551538804081989995860407830862444924706232776288242027374399104217724198267531250504026672280565771127922983543360618457506824850081701767390756560704316125948670739227221987388282960557762085006788254662653710920526722299259018916265948867215244547015001444393618305005406629154526505024643155137259835495963287668848646441548254282721343358963252737398314997460270401625347264583731339202009312080980169169454767530571459231,
  50415708480995872096300189138608757570428298963668665670843604181151121641256151821092311120554757387923065580057039569917565203443439602170358394805083816928699499396201820466904575557920748362624205710117060338796995081803460319284917061921661002326519097437861031547629977711950661398096935101844452738476145550593809856743736076119311615909837781099136804827196670669440732323766079448527879239502623934088,
  3296558890975492079159035058775684461712386897184497262509432616850232065608107109428174042680861259316489558574193890884794970139842270419044416792101570804563644143566532476173186059899380167625392315407119517356872780309967357441995088840134048874290416511108105631655806210316717292532289624008446882787076158436850419661042138519221930866087904518255974501035249215257270909,
  28534279783473798091403859760923401771470013964201443190742668076846578984205133743300816044605966502521486326299744980950625667266420132010728005749926955980031598596056051635343466853385203424680941795668108249618091930605053951800987601925253723645687295739351649214605659329520760418756016233143467020733341066311170771165345435186800,
  25951776281975797138685953133371169989431750303178545901538552307706007633256588440406210178313612295470363207821397676959382925954567354075662502151769993798699736968989087205180808626352455991809659184142544700424698557322800857960238647299515627959132553200669214836386746819076927641160155145406325765769649185794790786668,
  65125069309055158975316772226053592752119702366394207069462637336102804511156614843811210543779285799800465653406755796575534180777326505360553929804092365529568927519289606917412705785518127568937499725350809330648451181549910821629833868874032859860816981921660058606946263169506910,
  16934324172527480629741374901888957064625334523961388357903895059948895862856002876129680872434726843727262193705524438944492166728866374286279334209649170139766673605447832522098373171353417858127083551247971368105709705992654876941630330052029677103404508140077626426970,
  14688184845942469418140192911202914738590447376484795384732646852063777087256989948480498589859719035226750542019259069245301209313838129018202495553293101109787370717899179925372397929106486381151566634893413912841695542730501588581119136088567362618964,
  11586934793623724008325849682989509709942433960427320520522463262903556260948983653958948356968792166033068624777747178085033945064906975571364887150684846562792962369124046690550371071460791701252960616814418968334250810954,
  11050162776541785974456186707571735006701320090623040925206247915554981070058896891029942437641846895948296411799344366199731956817951592272865383447172364964782871937589539528868214886303055725809490212568620681141832,
  10050063900555777444752036735900846371989922069264080601798954372331783657642532870365483136771826595868432922873774578625047977899084691680554101116670320628620641624254958301240915368635404163186356657732,
  394500051479401975307377258730072014916082439947305480910395030104090655171416267403983665818806363587366971152803068040472206861229990562438309722514081895237011797021910999138048572,
  7560827737924044927901421543448992953277018577602397573960721685564452502599709240207989543864224740510897866049292231479119880815548697604566514192118016474442597283384,
  7210567224430127075101300757836335137631434037783048223458024678768589668163828313225587120369728710091835745415086793235415925455934226946510033496612126452286006,
  5688134728091412646740670792319095021726287407924378883290464794007404036980539954108400309291602007276332559111718771966025882666540,
  20661782860632053826542487600945254058490001037071482864769206891749994524726207654262760767739744096230970813897552476712,
  204488462105120757352521670612357771904413043374147056527750461580502141794360524464452784159837850837917997604,
  3891979620501130638156123364817637064012800155437970663331294011281821017179397561884,
  3375754207853307943331645922539795363914727623284489178265370064406,
  3809770760347606313151311650314,
  63437042956513494308508215024138,
]
def cplH7Chunk_14 : List Nat := [
  86989107957392826031166457373820772935949496593793259720744032253139226990823408435981989972993052139797341508458046317879232558020718167976194872172705193265055326752641456048192459745405878836511965334777523074538253967363513494712954879032741301977033379105655067518656096225052587419809104794481562323586221998621373319536686002921393911430265615132106444449112536098960085626777788415845914665053575043986490205012393632860219160410083746690462032073296173108067893527577247,
  48080166321750518703324362541602973455787817869948579566995498265017732489432884219282129475375272095409679697473062353709401441000030820583839573698155917345656797483142341148187927446968825508820006164422671325706544829038806125202242349108799877700536325022653242496383577832525682926998072691954731991453598046073684092926697185105055977986888643307926346623618010225528177783298071102106000582254214,
  41702896623605037725837261492619981742373794454278676842834664450549003054259173624170493722418384691916663546252770708498927243031741119036796371610632684205125576837579083373581614936109641454015954451246420359851527808443699248205031178318250417676340447836808191774702670800710724013145873324835574671719309269272194113155728938006689844529417138004862550254241470186429586182506112,
  28534279783473798079050206604959624860296404673694366741932958452074989408176841829700779086086982822050224739867588986934010879366983328872915693954045921198004417454164661188356305107460814085030770143669700697156077991341822152120709319138975870462865070084737452066975348775151353478312344433443010567818718646258279704271337732179568,
  24749542505241200761500214786693838269161447762126002084279396336973600272658801308974792414566990375307221263181696832418134648008671026621695820828186057347419578221717281428808555752704704846378370336604027618366640311920047512257462198871261055830777983701499722433828183511110091915490100583451560620219296898883178,
  1228564739055347560311797675929481969064852538486535160187628308904464225293354089896266284069117738946037934899057231677469696732478595426307517743075941701011923877868840989368186223714641981920446048597422303404470416509580244514573239026570703852253413313769066011346736442566540009055,
  16934324172527480695725409530405058521819590760829148021005153435785998694011890570065846796899709614810679531247743004024528936903845986583689315189842967903674845790038871353731000475712636981161921215790584279068156333265902855840167290365552483276873226390655954067034,
  816873492948290948020316112473606751995392706701823925774663832484017975651369008963879567546984237943449437283313079435574040568321267465726637145476388131778114504498043661432652530894454439200621652336706399236196729298596702485000638656609068785235,
  12739969535871591630692983458250458276096593333935659076318680227456033808599307301756906826224156663994949222847949295079222071770193145231738095921225108851576676941076167997449818533955703225138867634765456140359748709656352337692238,
  10538255804589174666330881957936830545195898901906290776584100577301465678249359095346748796736027614603681482206964106796980507959776522276744587780509296781130760539116401017167299289930552816391771931575060038,
  9584487820201661467680661721055778640538432270297805792124620469457448573476171272276661739126840079445300488308255752516476989683292147825381305201209179628400856442758498409722194971583237251407426,
  514787312524794989250800986429457102251265500537899632905555593218750798904003916219561920450554335305156844814856483604394153152659049549821647783772572059942374458835022544554165820,
  7928102506121443289697835293059919718764334652833920410350212746033375797647656782673042326945782178508418869923310290150498336494446888623809185494549429389961267799549543994,
  291565324072399948492168627679198745423201820565200936892175308545758152209195285167614574871517832736294741811134899253233064918362809629151925429601842,
  20861728053805939936167686404639175841403702074110490406826463058060534402157274117322074267223888389118410691591540936006164828656892905006,
  18973631134764163958759751407923591469992699852910382475626159301155470895680331629884744204195056580936953370466236206999533098,
  4381979492155614105521747351758081542699279886764215564374284518027492885524407962200234591644111393,
  4178981296687711816331622459180909674357681166424003185629161038278679264011255811838054076959,
  3219370165920317231520336852796097354889538117640583198546452,
  10635771717618696944059261986367148556,
  3642737956439094703687176,
  3309824398852,
]
def cplH7Chunk_15 : List Nat := [
  84950300739641430861933607902070238918907780354090751529080670358992991100269489527314190059049017922173697973096710281284359673886826938105677255243559891840194981877642242349395727268835758192775661773644828248372330360492048388202143637739266530751939015798247308914681168469370261673159812470643318457986567695470878409878157632003662914827652378501229208551263369807621153961159660180136503340832211927239960200199870404669110455926428965174012468770260027707640632051358,
  52864701936168727579250067126205816578169424014127834774470503097854718526101810650731235768628782683015817031150130592048352270942847094037581776881807994052772135013824013176471301936342231120505280959987791015101992545879615778473271791570533381370909351319120894514955142358846433512558479386664417432570812038331580604146700731706051266426967775792227033026937959710714007363632219706410253406348128708286482058,
  37928563527752919895998370191657909581070105787133923790811269451700389394312124527210930550597778433686649898232047811973743973009444108429201360603610060009695132209720535613012416100904650259317767942348787068744301323345773961536728997318900947355492954952662020003467564002606832439965985164737889897698639577531524236080543491588878422184938948240084289201452575891068,
  28534279783473798079050206604959624860296404673694366741932958452074989408176841829700779086086982822050224739867588986934010879366983330743408114525651438810653342466607424597440750904049022937562864759856707481167629477103798822706237075267176767722655111242019289208926653747860815979151409150310354111029996995650010109177680793437808,
  103648935141761322206423576491510803278954431968780895821578585080335839312629149442060743556417185218528199878823032055749873687894992066894013715645962439370875841520134399662793136662600049002599898722720856574081620114147420317458172620201764333734134738949046927175095313329515621854244751446835410283901028288822771713644,
  18619487315097572454346581926567010281102473047572059344204896956835335553413198683456884130087839788230593206414123894518126140357768235535656186324864795626344590383132414394194408147738808365443611174815792420499539853217709068118565608995661712502897633561991396547896996827544158,
  16934324172527480534430801674070591768554352744592588482337844504665368842041633964123657042959403832419321460431125059996969708613937181118611399108999059219208092737726014166455770659095387779692828005504632763467329490645745075604681764762326278059097788557758138243674,
  14343930513615692735261880816724790391038910636036001025489449687660758692214695114650397746332148180461490699321359257575492819976020134821545499222073168323590878732799171982712603998565972687741719427461339515178196386010836184125538112806473872979,
  708524812560287545904893450188228060100837426683373301296526979440469954904671155141472240919321907585492895528909533041697320847608343683087167874549625854409708965596755415033158642403080008237965154869244382322167269144284811118157,
  10791174586466587865679869831613022467481757900999063403521726480034161201229391495146428161759616109324508214647797232616925739080030851828970101022629262660920773376552284696160366099905327857235830495339940069959,
  426123198520727847822580351511856406430433365688252097226863641048550407809600434620614194681674770760708568678608744781112822354053108458462175396108430423061053403719537340287899044204782188203345474,
  8313218013458798518938197340255598379023030972929980928203384680386096466216497814044722892625178669296723505781553751331125585837174464644394286523001810945619927848563930241697340,
  7928102506121443368643149297160378908978578199493153250993214387140611570149175506699040125907150364134420981248982484648567579859823206148257751355606451047440574827246650938,
  284731761789453074699383425467967524827345527895704039933764734910014835211740246973780697659140728465661399484438853435893416737239647162467364865585,
  6107588007484310648497298237282614329490861728519441633951771976691389373815634293917379492548694748232281763324621048555743805396706015230511,
  241177183365429814947408631466108475779369487821582742918835237772244285124630288924135377218645208045243829402385637995641308714,
  4279276847808216899923581398201251506542265514418179262084262224636223521019929650586166593402400,
  4279276847808216931419029754464349375566340864790664778106374812299513328861778223937343079843360,
  11260337488950655289993983115607785965620017624227917380721172,
  70159444633182527113310785159300619,
  3633271289782085840012808,
  207968773603394039318023,
]
def cplH7Chunk_16 : List Nat := [
  84950300739641431707839442426232313478335650211754525929237113361318355332429522326603961179975359518311510868162726509759084341095065084026600108679483580547883695533891498260372914454921503701917445232093953838933096287856354008093318480240538582018766491800663337758266346672094605180093448966649247956445184538163624605238885652677618606852949547755119786695326781452216036610570382088477088888041677029637316324516756274950078672950147387648915209504306900273807602222750,
  176338189453842612469551658874574329934998553960324328763272356463786219678620383128392205488509097915382774285042589941181687436936255346846531975702435755356593946082237084941862264756014094033871592316301409500045710567195237665853287776467456559729913160166955839965275185097754607819282094035949575581623032586869984499795530887650609584405470642934165925193185228454993056290819189734750452735942227658376,
  41702896623605037888331220323613689111460210021993793178599338291738858092189014413517351452183961347553203119739239976110236664330928771625767006162081566118870797763069763914692497547136472219547034992378529538762444660870775177386369476862981468616766861597449665663396188783498935680260729234304147500938923970721991566529116946903318041938300083196279753087986270246348733808641664,
  27865507601048630948636581797776759542451185511915471865959636793794458781585842982427664838154731555064161585823869700909769477803882671239915830768512611620626079039977022888011137617594544030429821995847329551207493030502126121259549299027157517660611882508030867208199428079842919241139765205000522881714878380110474707331542931055,
  24749542505241200761500214786693838269161447762126002084279396336969422149097613134952454002596303251284483858525425789414762943128162398961100615193915618869845843938997248447495446206040885337164137325987918260396915178065227467636221824434300025342964410328661668684824845364927960212548842504022301677036251218183786,
  19066355524316231964408254654245778682017414480101836662211790866277407361756983478500268451221112519492769582118804920862071562167092728370074977740400264555549905032341666275074216041481211000019125360519789698427976400054789323505028941534189636703694468498121948405495077686954636895,
  16934324172527480703056968933534645060615590673677779327190986299397499144560227721151915948065689929180751587206284248143887089649393571804905986106315682431292892657777050390948081115357604597987775603738413152946580420494950241857476527267912949531059263403620317092442,
  14007744642202824936779180485082803116248936168003907251454540710606209660365913197900779049152488457481924511056014899978759025497938115334466653564355238581146094107771675477472795090452705043780720210596515744892373440734432047956459062271411794,
  13358826296046089834379688134900551007374422725233795904409530518574998181595640047194715842115908233906240850186438813782913953567651359074313460990849727838677305635104191069054050054009538345177620528538884548450668299450675143982773706320,
  663130760457975271343979782154219095904259695141125407786085081890437310216025344939221674565683077890753323105655936653770997218696849847229317444743690485228374184208996853738556417273677075383244754528509509,
  426123198520727847822580351511856406430433365688252097226863641048550407809600434620614194681674770760708568678608745119667531200164469836825251325051493736565624587050110229315496641657299177295578690,
  8313218013458798601718358917419241474861121614111732663313460769211757323603050313796258285451906200280196522784603163702302471661479738594681072329278537686506509428867184839362108,
  7928102701629991387861664300441825875348435392357531248931675392315551314469888191749486346778615541009833344310130325556244564788184966679029907231263066885775170895584696890,
  6254170273892984272945147403590661793327687104970113693291915395842557799034775774051768884950468629814355567614948156601941068721917443860078128,
  24978562779489103077493452295991136109909789252327464538518203552072549289883903195045505877367403467168074425636741692849166329793999292476687920,
  5424627864666851554421147860988756631855043442465497319518334244387054401255199804879047431317566005941581480232426585269581354,
  4279276953336015347403230162129326329880824380886870124940497744477290087358053628470124011855392,
  190255251188306914253104454111500445428013989528493851634154680444889439826386855412799746076097056,
  12262209931331897283528240356015244697336702046711062034,
  9766785894752216196432525251624056995710478,
  3646283194573758432019976,
  3313050871300,
]
def cplH7Chunk_17 : List Nat := [
  84950305205702397864814878940527722370993259748408692495905214825665541768776557453924613442815616039722657400565616878644098843657675246626171081407827908850429549324998741931338670920155914649482673136403316657294407769823821740460957996974013453235455004477400746260590171269799195245246564045399382419402579724018740715219670613983689119507685691205072044860471503591598694516878927188377583616236383078831291021579928594693006123733374852926939453163626374026779026910878,
  50415708480995871899857046776423879494376166910799201768041871588739233862839576003117978196771101312716300298457513830603189325398048317724520164830117539186639422077683463511802304210632783176736446783865667008024065950654195171540066473459108940923776793091923432518214498931564828643617785328863815327679464121674538397724347640910777396535147759454806770611917136100963803899811843328754708676162183235208,
  40725484983989294530715889137165026969277896199984279615803330536743412553205101547534430205445439858185251541200899836192982864983087518358576759644239836289624596423917296427439492024829285800501166291197359984930885578455373438837704045343925281483644803436105161974369700645823336748442195351363034888671229522581392888426407613656553673441548218309275541674861152058911893357183,
  28534279783473797807269330010850011835903254199650592420123312828940840936972159461028616802429457449199670922072974793442268097902497153724844377614690917807189929082736670889160916896439556584590953103760482990946989361502150390940924558263619995828078273253370779560912982659863022624781337645139050052172864363519298369911633154672240,
  24749542505241200225704014483330046361927995876682635111936897098721683746540709703900232312278161322155197843968323782758438864653747063019318186444965758068895714070515486512551139344308534368658544518738153196592564073111186097319889032488917418064162221111859920655684097932298923342954274711713810610924732129746538,
  1732514469536784614887514765524366135126566628571497264672285621171942399489754292777138258174834487082044631606677228083763443674588614697121931771030060243194371300905159490211460829868754065361119388881700246521126693020712664990263700112506954768658716823490622438537935161020112707167,
  16934324172527480629741374901888957064625334523961388357903895059948896259928802774276625813954669121820800591892130045191104715266759043867630387444641534579515099289161460663937821361767335723916152738907906334486982620189048511579181024976354438994528140092136010810970,
  14007744642202824936779180485082803116248936168003907251454540710606209660365913197900779049152488457481924511056014899976067207007832162911665526584056036172986345695978961587589976662772648361014378278501260633360381924275179999403723870695327314,
  13358826296046090065745525822718432537316261451724917651609936438184938420121035619540933527146901710793647927006547024978145408661282553229199377680996964639767867524722100340519251229769134049886962633002106454111785141393918643063514431056,
  873500718844961959646468126023294273670775635768281818366609677588632032614909400110659978346792088817991645975982155046434122624166188426875493394401347588234849950678736077832129477615462085254624961147969093,
  38279536076805713178320202437827508676168154777976134161487224409115534763155930573296972904031631559041476986374890385199260774524605956179181246239932113039392226111142219254583663437425676914793026,
  394500051479401975307377258730072014916082439947305480910395030104090655171416267403983665818806363587366971152803068040472206861229990562438309722514081895237011797021910999133849148,
  7928102506121443289697835293059919718764334652833920410350212746033375797647656782673042326945782178508418869923310290150498336494446888623809185494549429389961267799553743418,
  24978562779489103072075414335537355686372626175418653914850928044919481912618946639827320180123096858183501638929627038865331969107045465412607536,
  278058361122512768261116626433562035964204617085648476497625187334654068145621001319760694931139524035326227636749413792227582883499909930440197680,
  21665449624870116473220615478648770719635211327448267216408235885723642258595455357827243532902087444459714522369295187045254698,
  4279276847808216929566356326667291140697151861346822402651575504029779250321094853100480885687840,
  4279276847808216888807464856072506417646703409405388942237525553105637946105580224612255819373088,
  2998272037627199097067751360613461728026627915983377,
  2792358433480559962841804581337938731730446,
  3637993656264955485226504,
  209152827367424503318023,
]
def cplH7Chunk_18 : List Nat := [
  81014919986382896109639161614534233637107067363144127739164720578471680226604074040995755581786056382724505782189553683264908864871669267103005510509620081201379911883297775819394852116049516769630742544023030755071721533939008062849080038819161604147590291709057131999783545880758754334368714531869086356448715952099500149265435756320345488253737016768634195520832697277255011586440916534918814269097645233506810619688575973912033079432620472883379371798893753664538268,
  52864701936168727373264502680635445864694983594658183793126273543033830886960871247045437105657454330082807301755386022438569850068583912806306456356900734874731807277136034638707479756993714775955478079045528988582854618917519899472613024689059103306793529184026083335286240001969175475579177975196092171553015516365002533597885157092144167577358440257475299332555092841008902946664689204467443963819476262502254218,
  3334823896258342070691361227952926226651089491258628598677514877468301349631054021195842359637454469677786443155637605966361784085559097928298227401769154491014441450427148496270540067267918596707286411354848990752463064520013573298963459116435011732514387395789810896811319566953123772974232605056790613275415421007357969835656692089686221377578929377197398602710221929603135605285503,
  28534279783473798091403859760923401771470013964201443190742668076845525792343903214005928794270445112385701463883642573731603945271175855349673810706956914299521102728185208405614972563403445706891725765338382461354333785981799712516890288989519388315657351945308933674855185503872299983854984709064448924379539790286033786345258968155760,
  24749542505241200225704014483328328164652224852208040822428398153861815753134252057075071019630923449390519058269427668847835666565289576314303477407071069987928010031962329788543640547676520901462786095366335751051453453017870345675556551685269804975653338480986853703362044370251111121974184891861759790821167726303850,
  1637345387394206498975748592279704502443484994476463454991857085276809381613727434234648035798055212592106742629052900905454706386759094752316842823947372826630879858454045801419244886329809684539882423799306495650494782934747113470193240710461527340613867130753926136991958505959937017439,
  16934324172527480629741374901888957064625334521434107696428900279946366910871283214166396808835315800199301548420040135430813702166160860947851315044854809456826479316930567275347555718183317955499951754724209257984008003782646404473553436200154105731394811916534002222682,
  14007744642202824936779180485082803116248936168003907251454540710606209660365913197900779049152488457481924511056014899976067207007832162911665526584055828441006717512499191389367777342349582702872772878380214370291207408213707211060095813287572050,
  13358826296046089834379688134901416780237105371447241924062543431874130782550267112814090183017228406708104888037469783741573662929646936480875135429912623976836543263899236447666017631196517438877686427187147035166275527643400745833610616400,
  10050063900555777449103119173055800353523083176650653464380761055549800931583367455194628455356046724570045837717629454973190533546335108823090289710779631832952795198207418091087693882675187347032192408132,
  9814515527886501202667953407333074645321722051041471563823614807148897720733060590314444896519209830652625749080408463996816899589986095462687860969928369653532989825230465286567154610464864239461507651,
  8313218013458798565727048560901956551285568209711804331865866451982673612495643178445394772174541497571428522567142107686318488311347062913793719990237885882910764841435079834076732,
  7928102506121443368643149297160378908978578199493153250993214387140611570149175506699040125907150364134420981248982484648567579859823206148257751355606451047440574827250850362,
  21875107355747617274506967939430928447075728306062481588828465327568882921276465864845111346828555991508226609346291628513600131118767443487497776,
  278058361122512768261116626433562035964204617085648476497817123935561362511465084935332712557754617642247460434022317808489664782460592932097035824,
  21157665649287223113790250641389096176025730799135047428238828713375591045266852703203199760889676841635536936049474649311785,
  4705114652637762781503049473143892082398658669100722278020433677081801093050001001853002943659843291090786852,
  3891979620501130676911115874158303427581214113880073253409477558578865607735320256028,
  3375754207853307976946243581169076533929711033087181203644793584150,
  3814727364472167637789486095882,
  3639174247885672896529928,
  57695654465090678278,
]
def cplH7Chunk_19 : List Nat := [
  4505590130048266230379568939460899362475695228161861359003770900910060655706844102179618670099704544711078587732185959256557895008224258078417081454860161470064516499398786432351273708566480849491986939215957048032031901854434967950878953945689413422930463157952244839203455109831923448578316929000385768083165888436133155746048240393282980896720603346272991136947938689382564893764697325185230720461000125197917074548747720227977908166399079673917560196863098457026203,
  56763041482158140901527755942758393121810848888578354922558643616420089401241862519152889823147926335219408543486214413785716293418609292448331792131204517233915020780358640959079963668690172411889372967534158586360955385614007701105521585999534224034934273516529147695423449379163203490664565484372587187106341374789722808118554845389803651360583265873950718605052349461144007269396448262562516200107481507583092532020162189,
  36171496894600791816308544699224641470279061427820117585333946119006031566416570744479114059172654807677553836025673696996648545791637396555329393549500762684957710496010387199623271996699820789737166285558738708441312107039558466436880876641361709824931262651812716227285128865314189519544859003964326717545108973767798286187059703077137879711269282917309106983274106,
  30638449621233480713784570865108031499104348851868487267863780221871165728694664541930499994784434110897102044331520111901599027184360118859682316928510627952679563540902014770120736106110578846634138146971293773564065276414137203992396271200929443292614043223832454643130016456760957262120304185036695405224942002522182398389235028340583076376179,
  96530593132377902238092922132006663157562196225655168128738724701419323042621043922436184768022210540741868204272382013266788504919961157156167287049780077646370829567438363714882299921102867464162314983756147859694082396242227700965639781394753915941468196873596801585606591151576137034450426182556348185894105852521,
  19992521220598253514958256089170446922170923327091575246909750479506788641394115828503807106569635479612141538495944686847542850225284224071684850695276424874249660294780269594850910054124301764957966438810431226756607578918526723722433701165327201093965465032390297443602932583283503725770337,
  16149830029036980338788423090367373010463324318722866078381684718881605810176745004716727063083371748743705302474730495476273476508947359641732516469805686858820768156088706353884697414124142628824158874312004355495601971879866462555091181150009616162341935778896472,
  51374621127722386549745496480176210992925962329018665400139617078940075829461258189246590382750958580190157221235383509337268604294849092948865611694004073676107846669421030427749793622061174541761630690457093745315220779964996123594236392173641062680148,
  12441376499874601164143962273022284931831762504796731922400373660886994411446163354409667083282404721754040455067735967637028011752911392710573106568603663507367333525491374819451577503021179662148676033300763108340240934904665866829,
  10538255804589174889908311672383965885355704523700652581111940379922172380596176546832667808460951160838075346579271921033435221691362106959426280046924636829054115294443105793502001762881706533145657926483969606,
  632410774667716285079936773447245689300784773961186797891697961702763853279137940348836588445361211672547648530631958631297108858773088309506719059699717030743002113541600087870174805902173291208725497411,
  514787312524794989250800986429457102251265500537899632905555593218750798904003916219561920450554335305156844814856483604394153152659049549821647783772572059942374458835022544558365244,
  352480848375431077534010704134716667700101897230361254189200983400773546900871334435910284424632603115997683454867775429504054128119781974164655323661807793129378712812320196154,
  6254170119663934076984380913199631309178980578276092954866462770056002227484482769112583630853719534891384719383396536790585486811853826785113648,
  6107588007484310587680040553462586668797467133037572176874581385475936891826873049969849764074219997375762416918817494510592144323677422006831,
  5424627864666851601417140550582582268425370212369846866636252941714877234752534367383660677338190690096723339706188970466477610,
  209187860926987093587906533601491750554304718657374093543732695443322197885314175808931740766390008144115795492,
  3891979620501130592654694088542869043091683361538970577143625490287306615522414565916,
  3375754291100062561358668735757520580000652321122036532061017218582,
  3815967725904867109474968542730,
  3642716022747825130440200,
  3383756173362693,
]
def cplH7Chunk_20 : List Nat := [
  4505590130048266230379568939460899362475695228161861359003770900910060655706844102179618670099704544711078587732185959256557895008224258078417081454860161470064516499398786432351273708566480849491986939215957048032031901854434967950878953945689413422930463157952244839203455110507118060391938921796456039140823565623582662626827830624869865186226449523059735856811719407204282922876546841754195469535311479457805325750172095562462577252335436317910478351993542662954651,
  55432657697420059306154794239537686395247259991364838203305041510227514274243147207101880119576368866092204817001465078151980714350715550758549944310401810574213620238831662972424415708821921805218769579245104414276602145956708140228117722001924702083088965565150230306161563889260709549296405017876919766552348936357707735866912866990587536703619487355648344885025031730078320948376838469644119666239862728035405020530316,
  37928563527752919879577548566534177654339337115737907617159127885682868555786822084962931503711025687615298691164456822501957745552011974730401074170561311733142216241064587768232172057211511284419438875046039999942557283951112058502518802105092496241387123666387170730741731285075693614745367390086329629863593103954461004160113860222752216775203198232353518059944434206332,
  29920360958235821294538149441002143597510162827123744300789093841842984093668440098420324130972744099614136456831396989563317391843113913017599907096849483106645224770256394206200625788903902662901067541469605832105072026340514613509058151007901206422438644575681295428246380479669342926807267909271673855549161012035090215706720981570849605234,
  24169475102774610118652553502630701434727976330201173910429097985322488526885850593032532683366398999793057044442614546467571681665433801929803471273275245302319522065380115158380828919098463930812208071927846780066697641609215214699893403016035404797711196175800804887357118454354794467822452892119818454025535972969,
  68288584675811822377701759753706372073646669028544172072068854407341334343090558566464183907153908386811573072986642366149987329506825133229917983612582548699779645885224473120857635656764472230640986738309093458036088565506447303110879272663168137472136396987998902738630091858853308139104,
  1538781963660782117109273384091819756426537172241617370247266923730171583430740771782597294303615675554337222414138278100426976346594023234645771021993408072598416059500045607510064398110175845389874805918939634460264447764566022583089211039914583140005814264386627633386074,
  14007744642202824991359894667818941820707747818455498775260555264673702857603222774664217507083806254759118382029770409416784694205142621889811356533258438582732699190191410994334686359319219336200529550170455905506854413623781891550439425613760082,
  13358826296046089834379688134900551007374422725233871648052596512050257415183326081578933225280215986741487470256938067313324523720962726202038646046500189411640623559313131183024638881443090026054500977640732165991129145264000910538238008912,
  10050064148392305695415080149990229212420054805559857583415571885106932162591608470671453288475482103787703934995195123622449160788525818884854501645284495926719490549485295390171051195299065238120120190532,
  632410774667716285079936773447245689300784773961186797891697961702763853279137940348836588445361211672547648530631958631297108858773088309506719059699717030743002113541600087870174805902173291208729696835,
  8313218013458798540533131149004949581505397272673985903487636474910739912167766181812102992069006615135241540771398945534606692786629967271782187463951742750421135648047995395199548,
  479433045279975039186702097234741879861117806786577806720096239092527701430026363785901964130396335669939261688717160005489506900924304080960944093552019502913928086715771449,
  320579464073881424641522884607835901715681663727410754462835682206449197412320174669653885825075952804595491090007624625395979368043199824494993021395941154271272502,
  22717870505847807251023780096139613406112211352890394244712482352108553905120987021630369782961396756237342690765524257307694913822252,
  224837441830612215541717022313308396487905704798154521518425996527913259587771701710907551360678503939016703175792223323688,
  199695763774531989602071943957380636625403362670065484890381310137209122844764732039548937261854088690767395,
  3891979620501130638156123364817637065465737542955147708395498375071502566215468975644,
  3624688480516086015907255194251204546159087944701978292079902814151332417049,
  63437042956451170045497658312202,
  59080350172252854619655,
  3316275246596,
]
def cplH7Chunk_21 : List Nat := [
  77261848436720749039377044415443664102030140885760624406204535490590349885903661112207562195111647571389150405760155945236236506379720818849282047061660282308206586629542844062550580143031323441069211552331034371088058999282112743247370774598481190889300653242489563717858874363284490000494977347730019322498660416152719276483588551898219897466951956917549773006523154359648929305403410088626680234309283825929859120414650159264414694474053503132142673625241093786,
  56763041482158140729502509301286590868725246314438863290469866200574372233637774135783935304376344894039074604365667441166749132151092232022234382282815934786301223625291494842079288453029959250573700973483539633528891359357904551693945410780604449526753863678758829767153977255316070079171636535392201331169089884361274142490727622730226674123161210155771658532280434832588342775009533100979715171327724519010298307422199437,
  37928563527752919731790153939637076966731724000309147270704365337723176777597123872296654140723183605987312590557910607037411458982577334827875807661649411686338669882048527083190116123422536851598350541368670991230204431514469794122260233634320125196125653887152625940340636579011008062070384697519395538710026465828647006530575264635212473680501566009236031940697331342972,
  29920360958235821294538149441002143597510162827123744300789093841842984093668440098420324130972744099614136456831396989563317391843113913017599907096849483102319639230265346854686032819964108275777918478431506903772828246583592954318015247435355146391552831024808933346971252567329819653072816424427374881266677548790003628294299711510658680434,
  24169475102774610014013041081597550238400607377345699073438548328890588733506228648911909311048963477501185422237372618083363464590234704617477592457448838643635601541873380290689996266693843723475657290181444755310538269786647330953994931128123874195269684356700145512461005494783190172909096098763970933877329548905,
  19523946504490481939748709463909874700072149215708894294182592820140522879364968160521998643738233990856545033953031300918784810728252729360287381302229342076912193454421668223294230485541088466234339033419027846614121290014325378123764898580627645431346328469753020388020771154314485827168,
  16934324172527480534430801674070591768554352744592588482337844504662510053892194357187229540805101117749275125004745189714489376632862835630898297394219720922534623613721270833331433624332400762165659733114929460685989285934558071497639765972945360996614558436021124186714,
  14007744987636529204258951385342849915042603290569021177388231672604022796705200557443303778854912572573007852224745866255776080784938390320512154298690013461911093009380218636017808608892703552883237790520216505743151013133316235150198822368446034,
  13358826296046089834379688134900551007374422725233876103561012158725275619452472273269680191323680096663294676499631328324230000944972985882518448167007785742021066522601520527462843349644260194669071018865525380829678325209584196659632414288,
  10050063900555777444752036735900846371989922069264080601798954372331783657642532870365483136771826595868432922873774578625047977898238400477898886596307135046897589376813701762729601031922872519364215572036,
  833035200924837073942630888007444642706657062309533899656877210224754364600095176802310922953407372301093717552168040319856760620275677134395116228486392582163667631796585157234315374007665932063136024131,
  8313218013458798565727048560901956551285568209711804331865866451982673807422391901191889678563825010331977115384534174341364040094656985121422782247391759315085479778565697300340284,
  367406803629735461722479442814432098452078588257828243924672743402505903664432715069487379695108498993671472326668974049829139244956886919623529280083330250565904934910974521,
  396185822786721241337164109136331047210272550203631103144391129173567772726781169884981325418840421057742233377928472277989289660822398888015435299660230574611629622,
  252892606224588933638293953148206161098828140062003946239035143603870312755557356408947009693069610550307934712711647107102060992005676,
  5173328398169735598222060427650917537654356608913420935360104334911196962803423915928215418981928457720944206004531926568,
  4594838641276176004010931943599567848476704397336242058313683257627550710910628510881637407907251298639395,
  3891979620501130675226119207461389251600077715326572072309841591077001112645207152156,
  161152466144638832406998685324117434722926866769963733817079892102764168850969,
  2539635263329420421802932912650,
  63809643173210679220743,
  3320574412292,
]
def cplH7Chunk_22 : List Nat := [
  75451023863985106483766644936956703196471752025824143154541724031255542646227472775018247851785918817558102115436507781396998498014462642518204398512192882215650232239620316793587950754931113546705984465974850718750373697786907933872789742207119618377984833514252770518806946822415300041189637189043120298547447337321945997441089575270099601929516755709072034996937433466571502697769908760481841297644616301941417052737990110413699711437093911916110827730199193,
  59520362985195454753960368215433824826095932684189937091276852288731310268374480280021077588659054294157032510694198177491630076737930202325923086363930438521004897416650367797169750309365437779861278044842005259888893157990900287772468374515090852204581777077407312544689646994164322404420754298334105013824158337588064599028475331528774379974794399703457892085311938421230981515689363135698648705566590638071064834762653297192591,
  35323727436133585513424502520430012042216679109249664547494464963229611262009439247590318442525321828562417046751337994065063140070440121069541666523337260398867952944659909315971702155420296719186958709304952587465190216393304507816024898141071904333386090304377738471811566901134860074991280579614635554980523090668498904308566308926046557522042910510991698166393,
  31373772412143084563324619878742115678600237010152579394621862231509695519242637181221056850303046127887265875302289920903809952400454182449068969281043094168964580906477129536753187304590257893861782793818139061484398805294661540060094678177249009124735834579530424521257219954790738154714412959818312958571991279649933422762170054111273291968683636,
  82555833199528813298992664987453055838974768701616119375625151061100466856026406320199280294372536935127793960543510827249903303896569016404452834983050435631590727558116122052148304442478296393059657444253220277975283808584685684816930737248274024912587039037395465372753212767370234848599680035267901584274628200,
  1138555476604596137527275606357669592739087970863397776516211498455016587611031753233195467672111524651379992586716285165473050234697527433012647022271559188683713586303816689074267231825161843514072978257750054638076703177847852484590537877143319151410116109734838412929608577867840125910654561,
  16934324172527480703056968933534645060615590673677779327190986299394640356410788109759980030264712196306436105588213630895363293558397419110950191130525438657400223089301348066153954140526461699729384339864435884792247577524846631792644453355907138837321799270385880652378,
  14007744987636529204258951385822706293992036290208962136030393158811196742175834068567140077321705803923230823646897822028661225644684536059619735899062141984281038572820072204912290315644524051612430721331467937996695711092616049802927726814824018,
  13358826625477341846713019738527291475157032227106244985655134228555486532212860815698026462417511078610851247955784900821056838565238334415052210297150872921992814475165987357805147428964937401176844201029275082369085823152763179742500226640,
  10050063900555777231531984289109599971256104207290951788005703929102916824607222043159351449584283752399289875134605640320734003411059220624671176808624137779967378491994115250219429895309284061285785923140,
  9584488390916046421423741669454641172160476526364070973615240305351435879925318324220764908858086625297996809756104526038567693895258915962793811813672972964291550625184154817901896894399030075493954,
  8926249873080906955593182715259145229671419902629808086834865552400749473387382755587434190377950390054835703489443846536708784621691751653353198318426038885161092672375600810533416201878079,
  7383620837816450124903731976024407180934588454689841380821017271059035820199760192743001211258602199134039803305048876273065907666876648393226274300530817487141042743,
  28798322182645162359273896598775549000128381400219575156827295987580633190934766726199264029565369798241186599605816492776436937175348876609314281274214967773496886,
  5554819070401770162832686320433827547773552795158481470576031032353510318553069934612204225877068912544092753704692594675710287403,
  5297488279725809252579389877914539558558061167527343037808746838949065689910706089910492589037494740706246866948640692947497,
  16071290700195244778907266205906337179745548091871816824536130550508291528148616057050393681095142192866851,
  3891979620501130676911115874158303429034151501397250298473681943619196329684795131420,
  3539734844253990188603615105005582375353409007892851675154475279020795416,
  3823405046991869273897051364874,
  3638007511615597373823496,
  3323799836164,
]
def cplH7Chunk_23 : List Nat := [
  75451023863985106451100820316499316726910944434948396338604132080624144015091645343996573276791142142157690135254420533520603382397691293016930562537110041263859721045183112694998816190159848557833672571234739106748690418367028479722515836020723476444802116924174649405168610952570355278515999371404449117855787626212688371635424298033398595459093019733338314248337758660837998519006078903131171895804037242038746802228108835944024867891153664794696196117103257,
  4564726277508682050361359076818192782667212519804545531485077669203122034182434956926306801309979658956355018011052542862306775801145739599705027337841438741955622299198545260051084750991671610127848358492318483181676886410994280932598615450663053933758983550524784902688327118469695654053514451847764940483896476290305516041434242003233024132914579991147587904333739315676921843243609605761146253874764489205506912608003530381,
  139106303757592560614523996280244946964135654817417069349460190578936250913581949724132932966809269479191273308624458576840847474572982637405691176430718306488074294746870408870774467847324910657937413106002249884899855900399286217705264496950135384385317484727807479696201699789312710437187898004497681293431451500738660781668835941232754899785789600481429685624561847232200967806,
  99803878314708984658189919167626249183438448071945072633262252594232096580117722358907599231534168837567224629445178311138903540682674428644057019994275432770270521054992677880856178160802957650265618209911107693896786850253979447464467097496665566943215668156159002718015687157021106793282214119427644666939128689241663229382263648034416,
  25343531525366989568803971803987118303333052325937983388411252907057570922845750010275456085253094962888026967554536914033145717292724749503299726035083988932724084545941305343992378605362765102678176701669643651510789166610176190414643284370410175090309465024978977250667632198376442652101085808715190733279236278540960363,
  1228564739055347560311797675929481969064852538486535160187628308904464225293354089896266284069117738946037934899057231677469696732478595426307517743075941701011923877868840989368186223714641981920446048597422303404470416509580244514573239026570703852253413313769066011347393471751974023775,
  1065610047298315745105225998212614455886622139782599731790507365060807960522241003266616970389655520480945024175288240728701972339918960438257254082803448473799130013600668956890044611093353364300982372666322300397137593395268735404502294927274033558642884091252159641177,
  14688184845942469360908165956326185360423844489108798503179762855128775044375666348836492754895244848729279157576628595866322873694579578946482856104164071862234405248361929978556969961046260345332400763383216538482407835335814827100047676560638308517460,
  12149781738158790283521512819701669069680702842859830090840654648916363941849058996854027111977040883117952270132409311861180261475166835698308971035725930437078239206131482960975183765129927082437067030675837640789217048224859724,
  11050162118552898414922570879927909271771927262977326148978407004789925090430648614736451932939645700249579301418536979722093887594132514183116158729581096067009470084352815807423194848400541842910012206059720543942216,
  9359851386915685091868077158835573468347938795819953644460955981474168279806648260106410049684334460840484967451466432416249593809853475617293023971167504619685659343893172166025476132239352435265,
  8717040891680573138438068527699014012376603450591397442735454596134494120093650392986787940224059653452567519974810759404230399503036837947290406726403274502631262577350303204996003399230,
  7560827737924044957361937014670444206144123837581433838216690547997175506233244734547782271169368693750659130368349043902139234095253167312391962510775839437672153089592,
  28798322182645162359273896598775549000128381400219575156827295987580633191152564135399867276065674383819458295739968809138272594170404013471378940276888330815907382,
  22185420415866999263765725856545212911872356698433831492112958056956523755881735340113998393827807172392409319643060284890385354283,
  235524593130302553659578741666121558378290515450764397381837613511709787655209523075210870889080325654063313000566928747205161,
  4487146999967348875136971651591481475147656710163605647682778435713529807184692356580928036225490624034,
  229614826671197370939181085805464240418939558570968511558038133437134535769182516268542227767839,
  2998272111565170093924120862778366873869242256172561,
  2792358502340661449288296778668674673280526,
  3646257797609977364350472,
  3388158522188293,
]
def cplH7Chunk_24 : List Nat := [
  73682640492172955550553364196246780492811337362061142355160270205107068906692181694228708453284881183041716008911281533466564661388130968903810545980129511173445307378332943022299366133719752732342921783762964602554377555162537329909678244207841101540852215998162807195528864253315439224715211246233004877566013733055800701602543403528423211543037371129374684602721013698969147723731524760998472846057146826256672850128081395419356868473956313002052834821784,
  60948851696840145931927846927883935626576701649453121364495427163278480819554109567475437109754137138718061475896511100639918877700214072994685207640026474114490332565895867513160593209266500959566112205737957754319233103564979035357950253385534408622366117852956779071546465196257622487663359466230596106512190406082922491763507951602266853213628844858037017476121129112293640726573646833864220458971129367992191609876387480184293008,
  35323727436133585421665384134909421143375273359781110360275823808720919068002619573115826466124183192716148451338718406311586402917199660197335313759799053906854444968138589668018715675452193949602291949855431919985824638413808904356700424179478799036670112174441768751440454382446447704821241790100682213982239725849833986453068138970380272745713527998376575676025,
  31373772412143083884122244964176198655868239108686760501069828298841631617260088868665148223919191987073930685846337652832112736678020030097325917523858768722355013886461815843619529245263347504650838313035873477242182787153507384958727158006648207121584510340330751587171518459661200779964614021988153318420299349632351862874330676659666347552758388,
  23049807646536454768575741428257852041018990146524015204760853608221747600386491669426254819838578057603278958340903085224388246777706896076296048348571592319391560322205239370096527651783051786214200225704685766854346849704501089039078577177642645457830518074650177914911929988182036665511818617003064115802727,
  20472341729892611599317254235310537648303025486941773052835584491017652003491696230470171324346943462324109407052627602807081817590792886925309607531189517806876244940776928307745124763544448102442455350038416621548488135514046648749931633278908281990911966821542822971262741948760303685154200162,
  1502716761387482536239524789152167730885290207267204463132096605205245686944082784943942670218374683158532443763806912207448219088470725815083760763665437570896890683105513288584047263779468599013549615155214486777601999770084006428798057656166585097661927992565066048089,
  14688184845942469418140192911202914738590447376484795384732646852063777087256989948480498589859719035226750542019259069245301209313838129018202495553295327729854898125689874605253942697696688702623496812582835315612158610590884105233266310888428503303764,
  12149781738158790283521512819701669069680702842859830090840654648916363941849058996854027111977040883117952270132409311861180259248546768170901180341046016345219838391252275232404464158033203664203834460594882577362541934173750860,
  11050162118552898414922570879927909271771927516211977471547244444991760376763406808658733164431362728629151149856531697318947566588930282989537523538318653043973238985613262644052676173150685567301943396621435721594440,
  406787455130314669851609732444120710926968879170789475859935393868592766934666847160896633673257611457724704298192018450862425059588398415583171245322431900105417089551142523974057617647631240781377,
  8717040891680573164855805671796329992720815971066764939090582780754183965896231541481558268627692025357458234479363602709289095199559057841894163732483681427559038154195081486836453875262,
  7560827737924044957361937014670444206144123837581433838216690547997175506233244734547782271169368693750659130368349043902139234095253167312391962510775839437672157289016,
  7041569555107545999215857139481645269453640875948065741189467299726955132776167927820032715023838629713895852089253295121844144626756354526050353898458033276469,
  20861728053805939936167686404639175841403702074110490406826463058060534402157274117322074267223888389118410691591540936006164828656897104430,
  20661782860632053873592440138290456474867637101710474473850695573666588588773359920447816508598544415381900477453284940328,
  17091026203095270725169624813704852017669827754101433124503034254527838636758407850019789788421664,
  4279276847808216931419029754464349375566340864790664778106374812299513328861778223937343084042784,
  10487006501248716646799801956496933443117903195533841,
  2792358502340661449287199287563939013985806,
  3650980164092847009564168,
  3389260184449541,
]
def cplH7Chunk_25 : List Nat := [
  73682640492172955518653144840331363991123969174754293299418097734984515639737934906257220401846681156773049880604252844290001619573911701128761265220993511397103768740047807417395085803109671542652571993827220794126976184065145385187532029176156004253751880149447772282436022894533316284006860110788159741161317041344911429595439364512404302993587691510007919818635525491480690443004518442680799254261777052326833610375704300348212285429900667855106050360984,
  60948851696840145931927846927883935603823533855327705458766747891771211125114697690684013845588801303249638830537442175771233793641933264883887539698761935554005428880762519254836902285683562095071714153292576780814214017467674424467106496052616348930346461414079944546044462090895593503436396126318165588485931738378229165411991812088785674653060292096671787835020421652625920313021595508454810888422224101131310621345799775635200656,
  34495827574349204841908020686363831968573628833599202714284845465665847364822931999663461741612105186154893718743966767307899995605122944407777207898617518119552992297900697667083783822943709128467419805353214325306550285026786907342844129267874730795927196047049319708628896804239355375099842153513538019303796383961414333119290731072514404322044233202427496056,
  1829588110855352275253669587798550998069524439016632765825992065586322816765711471242143507460096727350504585675995174062135616443043244643942451954849492691859167013209793959404896235258928259292359443715350179609778310087761216560296008460414549550118274099680970005560687261781676256572918395306300579617201648212590302512068252776457670504985581848181,
  23049807646536454768575741428257541825117873284183954140113135732114655844497151484988652402518948848588332205553299537192903435096165893698789506351560210141824679237430549809159146524864610818221157919582679051086636385071844589916712192123162627820348139070683183084808354382205838167304912841620697610191463,
  20472343452880869404848938344872524990991327306710191898467169879491779365736989160969601573794034760768676455853852358050943549888560826766740798420825725636646120915944762188511163259966038699833780520726141661280216183055693274121567368926169540921549674188733694192046513302337626216201199202,
  16149830029036980275861143972290951790452322505914104802993674335430999625068667293672257301745154231765043443398975790921438176969968053989159394432725208077153329333213636235631675502330336480358382105638820164168112925605209904883720691898791301946558129117333080,
  15401678113018970752583641025820686140491793161310295870774912200385093692538069057515372891388932768514496812615222218397120765994244515172352128940537729938710888694297420855976579100791957480142968165145125023904992412648548917431058178620249370825188187734,
  11586934793623724008325849682988834515330620338434570824701681812326461580289021744776274741631214968406961416917127807255545997714540715454423913108365651268582593357738102396707226605950030054439986270499504918874817133130,
  38649969223214721880124587165984678483801748110969317472617373392230702817600927168152359071118475774739472367407640480772963195239612374379139576090385614643586492473281540012699429704180630336311377475370374148078152,
  9584487820201661534072911010647627231588289326919632531928018925029548318522007818348963890876758487900656606670301626794239584061289959032108056546475524729172486098325081727628728112133165553813058,
  8717040891680573198821467495370259013350995998661921959799673391016356907604865972253353701540967177787925491688910006383504672482120851223977732732837928598790129562866797666536539259454,
  7560827924375525844439075502632490442836954440183560069445459779433591498565708040964558019301337136505828428849054275235242711001400750270422380890834683725069041010232,
  7041570000435837164335806012879073061252971166343350442082535089175231707338653687540290721949716780443336220121768785028099958957909506441655717990760253661749,
  20861728053805939936167686404855239473371413068067885058449082263678659328136728027204711786643548326696980789523929695832521715992619916846,
  4933670302004294746377341604351329784193255912610958963397554263379726662945997850519014414650966994514471613898278,
  17256416990461879285030364742783430056539000664046164171371312771204897072558042348172977771057172295708175341979174,
  3891979620501130676911115874158303427581214113880073253409477558579522636920754142748,
  2928000036745311618230225938098463880592876379664,
  10241217286375699850390431598140879536359393467920,
  3651010177250644178503176,
  3328099001860,
]
def cplH7Chunk_26 : List Nat := [
  73682644365863357118636294465260675570593123160861072098921585962817642497642773314757263239060614025170232837193982285351692397953947451435192836199778503069477514808744164225127556040874985754283541958614790632910169854346960887897658926277642000113531597635906736938433771238499827309756435127191466633566031426375668657601452659157750509604626709556749555312948965334629478689349802194784462200136030114658745887341667798461888776902995625228302505602712,
  60948851696840145931927846927883935603823533855327705458766747891763171576123671127853242460232166305517720757500259855838023718493405734208654882120678668312021367011578837373514738186497800148116680506724168652738706898861086090373212955339068014034573713149104702934163278091645159761362166822486854402481548161595753420154815792902184799359710434405417711079483268763524355773690547990186573086914483041549342610389315273342584464,
  34495827574349204856842670953172191349103837444212262008305760402164764621099440008261570732094683948786207781306800840141781704332673158720214973714789499056477416003836211717274177305931081116210589159164443116188571090070685118760494398353971268257843227218233931348815622267608197430274350253541505447418688407060029712841050411112480302176269616487895932536,
  31373772412143084549741634588248263724902816496614107303944224864304348889002478244645689101744445942467958510464467364978164980726505863679491202569693493689635764735198491075934820799053148571884083802143115747376646374406032391254372496578998598752240724295153843027813654436377203998749641470800237449386574462570997528009065001582311419185989236,
  24749542505241200761500214786693838269161447762126002084279396336970228251531111007265313467767192575788090413509237295582793402025404213176118754583833851189575190594949237922181968813156827065151701065654115102788298385007836379852690844688420254512856264884020024204653689297259309535050191761530693900281469546274410,
  19523946504490481753788687489213380341137180497319915835003337794956082410095776034252515957176282243997264363286205184818328450834601847052758786468085080158019633465969920861781035833479121909827996325596236955367151411966875149839342580575956365133789859662333400399879922218236842614368,
  56486993302517322034746159233447448208657612449263256985141007836348854303333394784844565791690004265095519144472855328581046928362637085455558458479349460179921110806766251709973123392748953645519891499840071387522017720612006152084470134697755769352280356763032152,
  15401678113018970485836991324158152738338313979067336182769612144170991384986159014121988307033742369946065617586712068069044158296831454347501101870477769701206578149382460016205596223760049681941916151517958429945992194173653171464038488874509145907002351190,
  11586934793623724008325849682989585453585499953902579754110149297287773644113291406794194977039291419563479194931058545212759130120557437144328205074893786676763551196557598371427251520562639318793421462627744734889715112522,
  11050162118552898654144563553245498086780641439949400946315384224045269580917986600023075395722088805693707259622407415905772898197106892936075218123935398766199016817693597315955300532633334030565496176471787138195016,
  38279536076805713153423109024541550925093704146668783795706831452033336347152088854878062062303011621666941041698876494022861825983460268968948103510051704299633616227121241422167559917061405574956610,
  387556791357135669225117773304970256895497519224820368642088979912432849059405666249053133180200139359575194865655016457015174050005142324573330731208269984401815933604887180573951154718270,
  7560828216091656591800916096778943400219028985568916513952907585195015949060440196163837833276565732116635361638813517342335941185790892673603160215428529913412683040312,
  481685824000091906310362362222413948253400745760296762017721516874094776664779509374233502238055392638405588889615581410618894149756972215291024416515286645081653,
  327717231577545346275431521974148466684654121288362817645907656801082866138157679727552751330690614381400823144661275601613957137892930225710,
  4933670302004294675881417661903156508666539347703112868075209826640165588648510329635161484639805293819550328948262,
  4933670423669562910291729381060465107235132201104637288999248625203268212985674958260453198472964032227395669858854,
  173036142940242747729921078745519885549596428544185847962601845700145194103857135748636,
  11694154673892876895454635959569377843960642274832,
  2928000108950361419847774280056998900262931890704,
  3639190412461421765859848,
  193686013671940,
]
def cplH7Chunk_27 : List Nat := [
  70269241802380519438317646213766842332176633203238382148129608511231718632825409385865740214483778924922304494821739829485059498642590592550065182257097528013583132667982649617606796161856477599366020107836870296928873089878577662110752539800450118050570312337936987633954365641965099826551866527899957774971724232613625470840776434258346600024802192439612814875383173425017295347174801324813614629628661057155464558097842597577207047586264839664699030,
  62411624137564309407273578435053436360894705710340867632323640795668552124547855536459395197914496028910275963384502768357532689629420870747905667236478275650481346076021230071314906042615617570659142386549914643096093191904641068842196680966850706814984297733975296108607428082264548120480361112118295904733420638783327240208378253851171455237935380435733429628144362402067755552032660109216233664118334873275316658289641258423530693265,
  37928563527752919731790153939637076966731724000309147270704365337723176777597123872296654140723183605987312590557910607037411458982577334827875807661646115728004065669665928198117911996152854341520886974341332861706383609842419769536472752504894257195420781130909364481906847970175626962966748470655731791320911841411493382099954415921933528504197982569329880527179968677500,
  29920360958235821307491893652670016935920941362526492495176183921347348571277910418924452933763204848226751974167234755920005092055703360964988788655770975008910662898961075222415363384097127943439001530153943591597088995779033237000939236776053734930203044388991327891272003932164773856607715857935160398190899486720759862420438583631848979058,
  22509577779820756873098430551319715785666083688046491719610231084623300655728920275533519700436516129875447590595233668588460850625368509734996295260000972470398327170738013001464517407436227627818001373924561533065611092976728181118212459277767158289613971312788483500593942504316974067165598506617753568870,
  20472341729892611510684139630069859317168604350597466666960963025743417806259116300345103812462197432156174508801367684166149183118550962594681246896163354443768368028812367421355617419786777126949439230041917706173226916396990223356178905981011871113958381218902992217496299093559908724459439714,
  62108105954222830748860141969731896164054586759943205899679791771033100615650763362704477828769002723503556874663120075774702244546247964246225809676470716677297871757440488575491908551248523160149860013890132351627892122132476814609815318531580754875846132613330602299190419036,
  779031269977847049732509720300299407954590517713378835463203270420091605807656296695594375178322065299462735446274833140920677727051989999510419030643833286073793892381709729607250719923452796173688556992250823246189812944981291279967116482058833,
  827231317197935669443985970157531204851044282063995381773319771608893498350697520649711108276042818986652669270866958491426445632685969972635636790413475060099472873658177281365908158953565935004808032153275547641067840956406539876049247798864,
  10050063900555777231531984289109646345706380414391044556852622799510474796153934351379421028468384245350519749502268492053309598333489099641815067685489394910499568511152439539763099541912525142270558173764,
  38279536076805713298607463483220522619591882477361221496670284999709686758316493687957116636619280374619731618122862102989134436578021520101127537668991100422730287369632383959946325250530625261143618,
  8512735245781809583869679913225430254943136931322838236834614156977522897285981765038022866057138222634987020911115942770634794047074166775940151133458032108721103302827162690086673981,
  7742287603634222006171055660491768784155667023464855115735779006017999362662102261972981292916966134283159414834475245034618757955121866347076110532728848869829219618286137,
  481685824000091906310362362222413948253400745760296762017721516874094776664779509374233502238055392638405588889615581410618894149756972215291024416515286649281077,
  23821413783539870336049511238089691266927518131568398035543635894844579019435790247960573079459575151734356252295377190265107657221516297774,
  4933670302004294761329250952210417630305033183496872998537385791761387754324892511450181334717508385246045978756646,
  219349370459376418646032681377717813829230624670874697511864631645940748222582923441332452310278637538005991938858534,
  173036142940242747729921078745519885549596428544185847962601845700145194103857139948060,
  2928000036745311618230225938099083718776003824144,
  11694154673892876895454635959639782700498213149200,
  3654556568306812513682952,
  194788749671940,
]
def cplH7Chunk_28 : List Nat := [
  68622306447637225984272681959282014510709763667317380476201044148751083425933434540645424650839232985650235675838080089809374529471538682588153765742660976384863042030528008395242584685897148719665195787164588267101884059668654003355216262094821784881643839319653596992079189880316440280533265425626337287166451142490758960689827207953114344732451896658174618909727340090536224137064552346878498098125473644888804862625621538933564243307244654610069,
  223535211704322819442657402627460023357620117304170165776759213273033140972285149445442928723791865957703772330761534334160334412210051419797962578587219283359847407578397470243569635520417224836113141939597406937148642314977684130057793187252000862875464343977395863200936366747274349676566764932931260237030507724017099559351365980353365867977016699005877310492895179274745333250249908334786130950609683920000672605829729493260226583856786,
  37928563527752919518318798678678303933271931533829977678987860199485029702760220351666209203764199801532862253590615315082500144845895245405739597716346114378502999664098217099917941780453362791606738322625858297809262989462571285217997675840507796813298591285559168028400671196669411982004204695952737815876851178859685686118893393535940379245826186668288805563422801403516,
  29920360958235821294538149441002143597510162827123744300789093841842984093668440098424615003342100088565786848511187901476063709951883186034671022958463185968051686034391871524748631285718105861553272058623424289108892797857315436605808731631277655365521286294637549425950809002014798728938634517433616916372458979130868471447197794616186242674,
  22509577779820757097241052894509119386531390557252963921454826356211399023866409274843734731658875209261859565888294590499661364612931451954892608964850095512805503813847858801322573261842991886713406426133081421581717482588457997352844431247181621886888228011974249652809794553205455551601894066930084480614,
  20472341729892611599317254235310537648303025486941773052835584491014195940685030359276841589318279642863893150380760213454359103465687709000992845053710890877323888220815796493202391860777180331332342655687700286255255453305591794847272672065095315365048362778272117933097693017674527962608705122,
  987539456983977639795906430760707294477698777998042071083795426975606389720228680776863371536352796546832232503079327152224276549061169679967354102678340339770580990408196151818821822824698497817330083163719611978323325416011118919697284420109693144950339339350023360021576283,
  14007744642202824991359894667818941820707747818455498775260555264673702857603222774664217507083806254759118382029770409416784694205142621889811356533258438582732699199678018042597052609299995703384482240241012285247390309614696691634778172044338770,
  45629829805913134910029690587563965025564593895007683777133793049554167557478885965280026921987185222375910972334785772852388955817958564996730796265115580535461112061153903620925333862302712756326522725948195355949598838399612280128648783,
  458001957835969377128074700076563457876322203847443453658897840429723773967150423005326604150540544506331789140166010778336021348662122228206256066822783103438659348610851919600936136269168280846290256149631475270,
  9140479870034848659210836144500521317041809339807325164913772038596323306471319554476514151208204154346446358071328307212095743347237647340594472805541165713733254087608794909035344572455061056,
  9140479870034848528604911088322835205127428864920347061275742591249267762733614710022666101553899283392209050049427774266021017397969757697278177192874894823868763767670062023598411973499296320,
  29489481915028646255896470117146162176131462553824844960591151091282568387740225674649464090691250569031125294837728060557591136430493709794692034843533650755489375799,
  6876532768659712803542653866037315424754056290842701992957829283122572756216736853740927000455338188028462853955602107508129518726919697375417091542879307316,
  5964441560643181107468745616522466462447821717233766263286509891359861182245994352390068898153751973928790633788059383966389852446035810862,
  20661782860632053873592440138290456474867637101710474473850695573666588588773359920447816508598544415381900477453280740904,
  199497090270030110919863256074420691065125197083829968971135227673506769205253241308610168225545684826658,
  16690455276460225317548461732133644548505691166114680785647494389187342418583155245752034911775,
  2928000108950361419847774280056341871077498035728,
  10241217286375699850390431598141536565544827339280,
  3642737956439094707886600,
  250902535212548,
]
def cplH7Chunk_29 : List Nat := [
  3907976485862061358216344146791851462612462527747519066247612347471101931518613298108618765453352778611073755261362850565094290672591094830416286061824383711291623372425021343572951276554364911836730640828892417743017832303139912033112171896387214960660232801082027177117183330862186642501517635663734847364710659587941748758795871176287331748785532815874433938317822944166938216772820484685218293892114194659814186354032914170573134507557803143065237,
  63909503116865852584026876991351540020068729559303319014832861865480931733474343970921862608492294671923204630460087857317338623329845145430125697236120003360359608531256675851431259218404728297094102851068784351624950694804078750303975781096364529072975343208135850207325067108197503856131634197970825388691775927833180463209524685834517554409609521684648910143502499882878200509016064854760474498205672878599620153920534479346132508612242,
  37928563527752919895998370191657909581070105787133923790811269451706792350038832111641385366598065381107757647723091524901617257892011492723688940747275014426699834955856095887808609524256901237533522158719273862238303413529096180963334302555667475456529251971454024412553428272858540101251482518453811897101738225846426018437113162827545882488945892136471349304371372367484,
  28534279783473798079050206604959624860296404673694366741932958452074989408176841829700779086086982822050224739867588986934010879366983330743408114525651438814778542299515146452141404904273893988514964620084386665444442774143709767827089453704739767477451915241798382075132944862991739511384124265709046217546342461543838107732312284202608,
  25951776281975797071271999821738074238877065181123355087150514763330336777903319526368547123803066457279104926933168271923176849341151997083277087957904623707404406049223472380643078648865638461941809044305623300253114541711793433935858178621348000766042548474384327978477236877034521511505611013008290473392632740236765431404,
  19066355214100330847545914593181130964141307388345947322027353263860087732547968531747480847673081034681088041116427414320074550784915161488990203050839327177195656285494488092346508218908526992990929779396483907213401500651773148931650597579333939232228070397014952461123267149423183455,
  16149830029036980275861143972290951790452322505914104802993674335430999625068667293672257301745154231765043443398975790921438176969968053989159394432725208077153329333213427453560123959761878015614623425692774569618400631896652726254336882220823556996778090205027928,
  15040701282245088684175557541071784692316618113520430473966230376513307737351157706898382923643450950033688268135050773132847134497898965740327273001713386605326801683836343096461796587448699985467045450873677018560098457969600765551525336829954400809800277,
  12149781738158790236180289705515344883057206470522255350489299016214436975155415323169150602632216741743307460824078835704525597645227069901351431593124332688090388126844668147889152183904495236010105289153767044470844182067414604,
  44133300329322923035529604371608655563112974690951527681641760780775270448370798054355716592564431195659068350922726600133181392777819109511107676219822169240591772998371142453888327156764756187838121901981952343279176,
  9140479870034848726484705523995035358460048134157344488249474175563686896260319099806000444070439723410239842371227070401334753016933531959533527547081893342841628027332583150417700781926915648,
  8926249873080906955593182715259145229671419902629808086834865552400749473387382755381021547016462765541539161159006531158685296830991244904797576876800064676601892428775394081723623082165823,
  26445382089205191751554042007607949097861929266028783485814382903504147718244020912321277212446444494615037824901185705603034529382417101698796634549068702106183574488632,
  305728401254540848390124210937343503680879272200976137602649385649155805027313398999837766480518296055407168542548014207104706703239791167430483265828585211444,
  5964441560643181107468745616726787381501663545051713511925182411841107695480906662919169962715750866381787689503129622827828654572012838446,
  224837441830612215541717022313308396487905704798154521518425996527913259587771701710907551360678503939016703175792227523112,
  4487146999967348844054269288200275499724062604046556737919265960831082893250423371933592977171848103458,
  4081036422546593512323488508587927449728904972509087611898954242103502727139590043791793694,
  11807319642813922321360730839431549776685975600199451550881526324758,
  3819687595374187806315184659978,
  3654521938954999243474440,
  3392564092240389,
]
def cplH7Chunk_30 : List Nat := [
  67013971140270728500266290975861342295615003581364618873273747426261962457651089579006409501745551962122876445267833215829266634302320249820524475318433223033322627013642278239497317292586714941205996428409818415922308111149671335323929832388092361471210470380237701214596241928999558016201106334455138855864124283910248149287296806166166885473255620340162415599097444469173437572655586192380395161246411223796146624093015133845484426918470092436,
  67013971140270728529279371465460626918961175158728010318879707823983180619949821652586128214224664438092640589048320063597704376643101723364045368409109556452892916525336334400562458311865841758407456233616184397765446582806538034588774339373809926683839240910576747078789758742418549026537291376836099747187734079003855045503489417704958140883395426499044188501306165583475918552980794811823715100124711630578288340962169293884951358406823773844,
  34495827574349204856842670953172191349103837444212262008305760402163641078288605537828323392181632304084470237496339379067623096516476659017946082262929603263371730817980459919291011002540498870252627563423551983632300979042049117453306016110407926946923063912319817777826192971638756410363824517179364073655266171860127011106829063864079640851654907721992944248,
  31373772412143084250915400565870624255082853224313330962292510947194407460616556069789413295756956951382059003971991363396325566606169976827210543243410427169306825870701496158398184174689874817189280302424102842149931195349564412708450519947622070009108255905435113671122554206578133753979605303653494443582472132490904439826950590204309511210016372,
  24749542505241200761500214786693838269161447762126002084279396336969422149097613134952360851510765208748374919756118039261447529967135397164432272071634055812684661325817395742965727417363856074862702941847478317222300431705935578128158648816408899045370952156820587851107714998803250627412427603173959872028574117167722,
  19523946504490481753788687489213380341137180497319915835003337794952786451761171898922689067441580664203019590710626367063546026728366857875057927928178765489699803270209509201240755096725662983317616137995428898752915351735505006583821085438747619780628129215865918390147674577823583962720,
  16149830029036980275861143972290951790452322505914104802993674335431000003746798300053239644961041566677857009784822507086853709475287479274397265858308348252360253053128166484106619554048053570876421731316208142711202314433221592423629625157925923067339361163937368,
  15040702072974354101237154652209023384127422291332755159185238195141108326527065303287681424472548267480381468479389550722911195821832006038628455166538649953849623448345277322390676438233628560983832434800265314051553984946407728458686780889890655777242709,
  12149781738158790236180289705515344883057206470522255350489299016214436975155415323169150602632216741743307460824078835704525597645227069901351431593124332688090388126844668147889152183904495236010105289153767044470844182071614028,
  44133300329322923035529604371608655563112974690951527681641760780775270448370798054355716592564431195659068350922726600133286810469767923014665764276816970936445853679303349287439961749741546637358204562045689862817352,
  9140479870034848726484705523995035355047762809469087712979531008086393298292162347679290296504504218802063094986798510232063374482568057077077827722211563243680004032013812132592894286168152640,
  575174248904401142754010628275178250351732252930730099152877266262988863017324493147349665783041211100269400531607933436404990842468658510830863687897105620088952594907459650012401476398893631,
  7560828216091656591800916096778943400219028985568916513952907585195015949060440196163837833276565732116635361638813517342335941185790892673603160215428529913412687239736,
  27464220221181070670389076803947018623474484825343680531337066638546593848373951087379328990998911269969423576106995400560638994379429115390010178254147690036,
  23821413783539870330882467589890819250462175536554960169650009198111993706339785232379265003321740015204908026628138579240162010325088999982,
  230004485478811087558182364908321834353799331494887106818200794445029089507040549878135616102617505521546204102116141354536,
  4487146999967348832398176268921084489390309674220665115495655594373297414975604889441612869455675661858,
  4081036422546593583004279590993277939708016757488445877383362879327656571282735642676567582,
  146567314136190209325831060890884541297897946396882374590123848213,
  2600586509649326511926203302632971,
  3633280525557713367729672,
  3395865852547589,
]
def cplH7Chunk_31 : List Nat := [
  67013971140270727861977329110994712718833457636694180385877802367382137727287093026840618681573159178561812609388057165026058616985692789340305371939421479370150983846430089662761666857456104389919619504894078631194873965833634814056551142272820892517614548890906336709879318293134817200932132845632748504926385757900025774275174423482678903364651127303795887650717113481658178646305177525786605033963799412329195168436818660647322129842403542676,
  261374463021143624895766073576391606977536013569276044877031095585837615269433050534920068848273561547806867229737773031898164003803350076553449196187728588952289721648247816957281581407677862479837567889396689667069538342356142133249490066423524879857010600678109264228303789994261113051394479219692947304707028127081332760038788042031050993583179583795213674083167361078856672277960345869332938636132269987331331062442369079775700902549920403,
  37928563527752919616844401822579118394551702029988430082614841439522255727280957202924816129217978226387624977627474932187922070694401864079990499856767888547843443329945302169935165266830507436773068521061193060449506458140423105648926182588164837301187171657659812770426483631646425185408511477267423110556550813596815524667969346600101362036455340006039111193882511017596,
  28534279783473798091403859760923401771470013964201443190742668076845525792343903214006738501038232183461143268416062987995082025091653519613680085574760230428660724162034935096499681209295197615937790019949680135545769786094178269206867700981906784248856961963726285118070486354410657010738875922757771385099876752426247825564052496588400,
  25951776281975797329690849220172278156924234248619034761525352293438429879503475241359551930896996499778144843262010937749677956670340230410871317020736023269127832017474635636464146271274681011242424196832759121781108506720891837127659708943274646220872074399351786360328415128056033151097317061905588753699876474667745150572,
  1618311570965690875664623565666453772108485845084055770216802342376478157019835236888869331621529679356748089619590407753488531527730765938763595982401396335934239140358794573296068335902053607263484906967707456343645874322494041225403617558779128235575563090496984029493031782413127124575,
  16149830029036980338788423090367373010463324318722866078381684718881605810176745004716727063083371748743705302474730495476273476508947359641732516469805686858820768156088706353884697414124142628824158874312004355495601971879866462555091181150009616162341935774697048,
  14688184845942469418140192911202914738590447376484795384732646852063777087256989948142952073870557568392273699350635520637546029783104458730788352540735729106764454769371428805138473229930371079557661573118825213437596150360938247608911461748002344540756,
  44560380669837045810575869714420793383427363270152750871708072234765520044093183988226648125445279613326790954981315892916739298583734114121888248992018503711674928950599573477345692693488008644339209847124241828001648034914442734557774,
  10538255804589174894470752290006158907561723334352187244047861255157985065557979765113877338399193973902666916930366634409720407630904445816167204951319397472112012119958299830120701377830176545075672087925890630,
  9584487820201661534072911010647627231588289326919632531928018925029548318522007818348963890876758487900656606670301626794239584061289959032108056546475524729172486098325081727628728112133165558012482,
  8512735245781809764474089350947518567725582029943283163866868545914411042582876926028665724161100759558520987977451178108891281720821143773415754621910749179623217666467869533727819325,
  7560827737924044927901421543448992953277018577602397573960721685564452502599709240207989543864224740510897866049292231480572818203065874649630718555907040994293234796088,
  7210567224430127034518441444615673134434777832970139943745573642475734047955171975148043499708166726585130954775477485009558528412932799823292212290243177803823670,
  20861728053805939936167686404640514233491932612612139336721319884408561646427617794513846543702569919845532176944073982518808000828771665454,
  214421693640339103261677763284023663032441811369089623945642468002236613832777752231016516032804774812682317627131430,
  19704611645347646547834861374802831705560685193129999985474783794164652371145608612144879848647284443575093934209574,
  15179880644118589150410536360262671722471796934873674022717290780917521641376442907,
  3219370086530025390496680397523580154805503379077292261115412,
  2792358502340661449287199287563939018185230,
  2365219786286867114503,
  2100738,
]
def cplH7Chunk : Fin 32 → List Nat
  | ⟨0, _⟩ => cplH7Chunk_0
  | ⟨1, _⟩ => cplH7Chunk_1
  | ⟨2, _⟩ => cplH7Chunk_2
  | ⟨3, _⟩ => cplH7Chunk_3
  | ⟨4, _⟩ => cplH7Chunk_4
  | ⟨5, _⟩ => cplH7Chunk_5
  | ⟨6, _⟩ => cplH7Chunk_6
  | ⟨7, _⟩ => cplH7Chunk_7
  | ⟨8, _⟩ => cplH7Chunk_8
  | ⟨9, _⟩ => cplH7Chunk_9
  | ⟨10, _⟩ => cplH7Chunk_10
  | ⟨11, _⟩ => cplH7Chunk_11
  | ⟨12, _⟩ => cplH7Chunk_12
  | ⟨13, _⟩ => cplH7Chunk_13
  | ⟨14, _⟩ => cplH7Chunk_14
  | ⟨15, _⟩ => cplH7Chunk_15
  | ⟨16, _⟩ => cplH7Chunk_16
  | ⟨17, _⟩ => cplH7Chunk_17
  | ⟨18, _⟩ => cplH7Chunk_18
  | ⟨19, _⟩ => cplH7Chunk_19
  | ⟨20, _⟩ => cplH7Chunk_20
  | ⟨21, _⟩ => cplH7Chunk_21
  | ⟨22, _⟩ => cplH7Chunk_22
  | ⟨23, _⟩ => cplH7Chunk_23
  | ⟨24, _⟩ => cplH7Chunk_24
  | ⟨25, _⟩ => cplH7Chunk_25
  | ⟨26, _⟩ => cplH7Chunk_26
  | ⟨27, _⟩ => cplH7Chunk_27
  | ⟨28, _⟩ => cplH7Chunk_28
  | ⟨29, _⟩ => cplH7Chunk_29
  | ⟨30, _⟩ => cplH7Chunk_30
  | ⟨_, _⟩ => cplH7Chunk_31

def W_CplH7jK1 (w : Word) : Prop :=
  ∃ (c : Fin 32) (v : Nat), v ∈ cplH7Chunk c ∧ w = decWord (unpack55Word v)

def B_CplH7jK1 (w : Word) : Prop :=
  ∃ (c : Fin 32) (v : Nat), v ∈ cplH7Chunk c ∧ w = invWord (decWord (unpack55Word v))

theorem CplH7jK1_inv_iff (w : Word) : B_CplH7jK1 w ↔ W_CplH7jK1 (invWord w) := by
  constructor
  · rintro ⟨c, v, hm, rfl⟩; exact ⟨c, v, hm, invWord_invWord _⟩
  · rintro ⟨c, v, hm, heq⟩; exact ⟨c, v, hm, by rw [← invWord_invWord w, heq]⟩

def checkCplH7Packed (v : Nat) : Bool := checkJointPair m4_7 cplH7PairOpNat v

section
set_option maxRecDepth 8192

private theorem cplH7Chunk_0_ok : cplH7Chunk_0.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_1_ok : cplH7Chunk_1.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_2_ok : cplH7Chunk_2.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_3_ok : cplH7Chunk_3.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_4_ok : cplH7Chunk_4.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_5_ok : cplH7Chunk_5.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_6_ok : cplH7Chunk_6.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_7_ok : cplH7Chunk_7.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_8_ok : cplH7Chunk_8.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_9_ok : cplH7Chunk_9.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_10_ok : cplH7Chunk_10.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_11_ok : cplH7Chunk_11.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_12_ok : cplH7Chunk_12.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_13_ok : cplH7Chunk_13.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_14_ok : cplH7Chunk_14.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_15_ok : cplH7Chunk_15.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_16_ok : cplH7Chunk_16.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_17_ok : cplH7Chunk_17.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_18_ok : cplH7Chunk_18.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_19_ok : cplH7Chunk_19.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_20_ok : cplH7Chunk_20.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_21_ok : cplH7Chunk_21.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_22_ok : cplH7Chunk_22.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_23_ok : cplH7Chunk_23.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_24_ok : cplH7Chunk_24.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_25_ok : cplH7Chunk_25.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_26_ok : cplH7Chunk_26.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_27_ok : cplH7Chunk_27.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_28_ok : cplH7Chunk_28.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_29_ok : cplH7Chunk_29.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_30_ok : cplH7Chunk_30.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_31_ok : cplH7Chunk_31.all checkCplH7Packed = true := Eq.refl true
private theorem cplH7Chunk_all_ok (c : Fin 32) : (cplH7Chunk c).all checkCplH7Packed = true := by
  rcases c with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact cplH7Chunk_0_ok
  | 1, _ => exact cplH7Chunk_1_ok
  | 2, _ => exact cplH7Chunk_2_ok
  | 3, _ => exact cplH7Chunk_3_ok
  | 4, _ => exact cplH7Chunk_4_ok
  | 5, _ => exact cplH7Chunk_5_ok
  | 6, _ => exact cplH7Chunk_6_ok
  | 7, _ => exact cplH7Chunk_7_ok
  | 8, _ => exact cplH7Chunk_8_ok
  | 9, _ => exact cplH7Chunk_9_ok
  | 10, _ => exact cplH7Chunk_10_ok
  | 11, _ => exact cplH7Chunk_11_ok
  | 12, _ => exact cplH7Chunk_12_ok
  | 13, _ => exact cplH7Chunk_13_ok
  | 14, _ => exact cplH7Chunk_14_ok
  | 15, _ => exact cplH7Chunk_15_ok
  | 16, _ => exact cplH7Chunk_16_ok
  | 17, _ => exact cplH7Chunk_17_ok
  | 18, _ => exact cplH7Chunk_18_ok
  | 19, _ => exact cplH7Chunk_19_ok
  | 20, _ => exact cplH7Chunk_20_ok
  | 21, _ => exact cplH7Chunk_21_ok
  | 22, _ => exact cplH7Chunk_22_ok
  | 23, _ => exact cplH7Chunk_23_ok
  | 24, _ => exact cplH7Chunk_24_ok
  | 25, _ => exact cplH7Chunk_25_ok
  | 26, _ => exact cplH7Chunk_26_ok
  | 27, _ => exact cplH7Chunk_27_ok
  | 28, _ => exact cplH7Chunk_28_ok
  | 29, _ => exact cplH7Chunk_29_ok
  | 30, _ => exact cplH7Chunk_30_ok
  | 31, _ => exact cplH7Chunk_31_ok
  | _ + 32, h => omega

private theorem h7_W_in_CplH7jK1 : ∀ i : Fin 7, W_CplH7jK1 (cplH7H7U i ++ cplH7H7V i)
  | ⟨0, _⟩ => ⟨⟨31, by decide⟩, cplH7Chunk_31[21]'(by decide), List.getElem_mem (l := cplH7Chunk_31) (n := 21) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨29, by decide⟩, cplH7Chunk_29[16]'(by decide), List.getElem_mem (l := cplH7Chunk_29) (n := 16) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨25, by decide⟩, cplH7Chunk_25[2]'(by decide), List.getElem_mem (l := cplH7Chunk_25) (n := 2) (by decide), by rfl⟩
  | ⟨3, _⟩ => ⟨⟨20, by decide⟩, cplH7Chunk_20[17]'(by decide), List.getElem_mem (l := cplH7Chunk_20) (n := 17) (by decide), by rfl⟩
  | ⟨4, _⟩ => ⟨⟨17, by decide⟩, cplH7Chunk_17[7]'(by decide), List.getElem_mem (l := cplH7Chunk_17) (n := 7) (by decide), by rfl⟩
  | ⟨5, _⟩ => ⟨⟨18, by decide⟩, cplH7Chunk_18[5]'(by decide), List.getElem_mem (l := cplH7Chunk_18) (n := 5) (by decide), by rfl⟩
  | ⟨6, _⟩ => ⟨⟨9, by decide⟩, cplH7Chunk_9[11]'(by decide), List.getElem_mem (l := cplH7Chunk_9) (n := 11) (by decide), by rfl⟩
private theorem h7_B_in_CplH7jK1 : ∀ i j : Fin 7, H7Edge i j → B_CplH7jK1 (cplH7H7U i ++ cplH7H7V j) := by
  intro i j h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨31, by decide⟩, cplH7Chunk_31[21]'(by decide), List.getElem_mem (l := cplH7Chunk_31) (n := 21) (by decide), by rfl⟩
  · exact ⟨⟨5, by decide⟩, cplH7Chunk_5[12]'(by decide), List.getElem_mem (l := cplH7Chunk_5) (n := 12) (by decide), by rfl⟩
  · exact ⟨⟨31, by decide⟩, cplH7Chunk_31[21]'(by decide), List.getElem_mem (l := cplH7Chunk_31) (n := 21) (by decide), by rfl⟩
  · exact ⟨⟨13, by decide⟩, cplH7Chunk_13[17]'(by decide), List.getElem_mem (l := cplH7Chunk_13) (n := 17) (by decide), by rfl⟩
  · exact ⟨⟨25, by decide⟩, cplH7Chunk_25[6]'(by decide), List.getElem_mem (l := cplH7Chunk_25) (n := 6) (by decide), by rfl⟩
  · exact ⟨⟨17, by decide⟩, cplH7Chunk_17[19]'(by decide), List.getElem_mem (l := cplH7Chunk_17) (n := 19) (by decide), by rfl⟩
  · exact ⟨⟨0, by decide⟩, cplH7Chunk_0[12]'(by decide), List.getElem_mem (l := cplH7Chunk_0) (n := 12) (by decide), by rfl⟩
  · exact ⟨⟨17, by decide⟩, cplH7Chunk_17[19]'(by decide), List.getElem_mem (l := cplH7Chunk_17) (n := 19) (by decide), by rfl⟩
  · exact ⟨⟨19, by decide⟩, cplH7Chunk_19[15]'(by decide), List.getElem_mem (l := cplH7Chunk_19) (n := 15) (by decide), by rfl⟩
  · exact ⟨⟨19, by decide⟩, cplH7Chunk_19[15]'(by decide), List.getElem_mem (l := cplH7Chunk_19) (n := 15) (by decide), by rfl⟩
  · exact ⟨⟨24, by decide⟩, cplH7Chunk_24[2]'(by decide), List.getElem_mem (l := cplH7Chunk_24) (n := 2) (by decide), by rfl⟩
  · exact ⟨⟨25, by decide⟩, cplH7Chunk_25[6]'(by decide), List.getElem_mem (l := cplH7Chunk_25) (n := 6) (by decide), by rfl⟩

private theorem cpl_W541_mem : W_CplH7jK1 (cplP0 ++ cplX64 ++ cplT2) := ⟨⟨18, by decide⟩, cplH7Chunk_18[2]'(by decide), List.getElem_mem (l := cplH7Chunk_18) (n := 2) (by decide), by rfl⟩
private theorem cpl_W399_mem : W_CplH7jK1 (cplP1 ++ cplX64 ++ cplT0) := ⟨⟨8, by decide⟩, cplH7Chunk_8[8]'(by decide), List.getElem_mem (l := cplH7Chunk_8) (n := 8) (by decide), by rfl⟩
private theorem cpl_W623_mem : W_CplH7jK1 (cplP2 ++ cplX64 ++ cplT1) := ⟨⟨15, by decide⟩, cplH7Chunk_15[1]'(by decide), List.getElem_mem (l := cplH7Chunk_15) (n := 1) (by decide), by rfl⟩
private theorem cpl_B264_mem : B_CplH7jK1 (cplP0 ++ cplX64 ++ cplT0) := ⟨⟨22, by decide⟩, cplH7Chunk_22[10]'(by decide), List.getElem_mem (l := cplH7Chunk_22) (n := 10) (by decide), by rfl⟩
private theorem cpl_B323_mem : B_CplH7jK1 (cplP0 ++ cplX64 ++ cplT1) := ⟨⟨2, by decide⟩, cplH7Chunk_2[5]'(by decide), List.getElem_mem (l := cplH7Chunk_2) (n := 5) (by decide), by rfl⟩
private theorem cpl_B495_mem : B_CplH7jK1 (cplP1 ++ cplX64 ++ cplT1) := ⟨⟨16, by decide⟩, cplH7Chunk_16[4]'(by decide), List.getElem_mem (l := cplH7Chunk_16) (n := 4) (by decide), by rfl⟩
end

/-- `[机证]` PILLAR 1 CROWN JEWEL (`Cpl_H7jK1_n4e1(1959)`, `1,382` UNFILTERED WORDS):
    Over EVERY `[OrderedFieldK K]`, `W_CplH7jK1` / `B_CplH7jK1` are `P_d`-sound and satisfy
    EXACT `r_K = 3 < 4 = r_+ = r_NFA` (decisively refuting gap-2 `r_NFA >= 5` on `Cpl_H7jK1_n4e1`)! -/
theorem theorem_CplH7jK1_exact_rK_3_vs_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utCplH7jK1N4E1.isClosed 0 = true ∧
    utCplH7jK1N4E1.astSize = 47 ∧
    (∀ w, B_CplH7jK1 w ↔ W_CplH7jK1 (invWord w)) ∧
    (∀ w, W_CplH7jK1 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_CplH7jK1 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_CplH7jK1 B_CplH7jK1) ∧
    SignedPromiseCertifies (cplH7Rep3 K) W_CplH7jK1 B_CplH7jK1 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_CplH7jK1 B_CplH7jK1) ∧
    NonNegPromiseCertifies (nfaToNonNeg K cplH7NFA4) W_CplH7jK1 B_CplH7jK1 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_CplH7jK1 B_CplH7jK1) ∧
    NFAPromiseCertifies cplH7NFA4 W_CplH7jK1 B_CplH7jK1 := by
  have hlb := theorem_H7_universal_lower_bounds K W_CplH7jK1 B_CplH7jK1 cplH7H7U cplH7H7V h7_W_in_CplH7jK1 h7_B_in_CplH7jK1
  have hnfa : NFAPromiseCertifies cplH7NFA4 W_CplH7jK1 B_CplH7jK1 := by
    constructor
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointPair_sound m4_7 cplH7PairOpNat (List.all_eq_true.mp (cplH7Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      exact (evalNfa4Nat_iff m4_7 (fun k => (cplH7PairOpNat k).2) (unpack55Word v) hpd.1).mp hc.2.2.2.1
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointPair_sound m4_7 cplH7PairOpNat (List.all_eq_true.mp (cplH7Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff m4_7 (fun k => (cplH7PairOpNat k).2) (invWordNat (unpack55Word v)) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2.2.2.2] at ht; cases ht
  refine ⟨utCplH7jK1N4E1_isClosed, utCplH7jK1N4E1_astSize, CplH7jK1_inv_iff, ?_, ?_, hlb.1, ?_, hlb.2.1,
    theorem_nfa_compiles_to_nonneg K cplH7NFA4 W_CplH7jK1 B_CplH7jK1 hnfa, hlb.2.2, hnfa⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointPair_sound m4_7 cplH7PairOpNat (List.all_eq_true.mp (cplH7Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointPair_sound m4_7 cplH7PairOpNat (List.all_eq_true.mp (cplH7Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩
  · constructor
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointPair_sound m4_7 cplH7PairOpNat (List.all_eq_true.mp (cplH7Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      unfold cplH7Rep3 cplH7MatOp
      rw [intMat3Rep_eval_decWord K (fun k => (cplH7PairOpNat k).1) (unpack55Word v) hpd.1]
      exact OrderedFieldK.intCast_ne_zero_of_ne_zero (intNeZero_true hc.2.1)
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointPair_sound m4_7 cplH7PairOpNat (List.all_eq_true.mp (cplH7Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      unfold cplH7Rep3 cplH7MatOp
      rw [← decWord_invWordNat hpd.1,
          intMat3Rep_eval_decWord K (fun k => (cplH7PairOpNat k).1) (invWordNat (unpack55Word v)) (invWordNat_ge_one hpd.1),
          intEqZero_true hc.2.2.1]
      rfl

/-- `[机证]` CONSTRUCTIVE RESOLUTION OF THE `X64` RANK-3 OBSTRUCTION INSIDE 4 STATES:
    Our 4-state `cplH7NFA4` certifies ALL `1,382` unfiltered words of `Cpl_H7jK1_n4e1(1959)` while
    simultaneously embedding `HasBoolTri3` (forbidding `HasBoolRankLe2`) on ALL 64 positions of `cplX64`,
    including `.pos 164` and `.pos 52`! -/
theorem theorem_CplH7jK1_X64_rank3_in_4_states :
    NFAPromiseCertifies cplH7NFA4 W_CplH7jK1 B_CplH7jK1 ∧
    (∀ L R a, cplX64 = L ++ a :: R →
      HasBoolTri3 (fun u v => cplH7NFA4.trans u a v) ∧
      ¬ HasBoolRankLe2 (fun u v => cplH7NFA4.trans u a v)) ∧
    ¬ HasBoolRankLe2 (fun u v => cplH7NFA4.trans u (.pos 164) v) ∧
    ¬ HasBoolRankLe2 (fun u v => cplH7NFA4.trans u (.pos 52) v) := by
  have hnfa : NFAPromiseCertifies cplH7NFA4 W_CplH7jK1 B_CplH7jK1 := by
    constructor
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointPair_sound m4_7 cplH7PairOpNat (List.all_eq_true.mp (cplH7Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      exact (evalNfa4Nat_iff m4_7 (fun k => (cplH7PairOpNat k).2) (unpack55Word v) hpd.1).mp hc.2.2.2.1
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointPair_sound m4_7 cplH7PairOpNat (List.all_eq_true.mp (cplH7Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff m4_7 (fun k => (cplH7PairOpNat k).2) (invWordNat (unpack55Word v)) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2.2.2.2] at ht; cases ht
  have hall := (theorem_hankel_block_cut_rank3 cplH7NFA4 W_CplH7jK1 B_CplH7jK1
    cplP0 cplP1 cplP2 cplX64 cplT0 cplT1 cplT2 hnfa
    cpl_W541_mem cpl_W399_mem cpl_W623_mem cpl_B264_mem cpl_B323_mem cpl_B495_mem).2
  exact ⟨hnfa, hall,
    (hall [] cplX64.tail (.pos 164) cplX64_split_164).2,
    (hall [.pos 164] cplX64.tail.tail (.pos 52) cplX64_split_52).2⟩



-- ============================================================================
-- SECTION 6 (PILLAR 2 — CROWN JEWEL #2): 8TH FAMILY `Cpl_n4e1_n5e1(1998)`
--   (`624` pos + `624` neg = `1,248` UNFILTERED WORDS)
--   EXACT `r_K = 3 < 4 = r_+ = r_NFA` (SIDE A CLOSED VIA RANK-2 `M[123]`!)
-- ============================================================================

def utB5End1 : UTerm :=
  .lam (.lam (.lam (.lam (.lam
    (.app (.app utChurch2
      (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.app (.var 5) (.var 0))))))
                  (.app (.var 1) (.var 0)))))
      (.var 1))))))

def utCplN4E1N5E1 : UTerm :=
  .app
    (.lam (.app
      (.lam (.app
        (.app (.app (.app (.app (.var 1) (.var 1)) (.var 1)) (.var 1)) (.var 1))
        (.app (.app (.app (.app (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 0))))
      utB5End1))
    utB4End1

theorem utCplN4E1N5E1_isClosed : utCplN4E1N5E1.isClosed 0 = true := rfl
theorem utCplN4E1N5E1_astSize : utCplN4E1N5E1.astSize = 82 := rfl

def fam8H7U : Fin 7 → Word
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.pos 4, .neg 9, .pos 1, .pos 1, .pos 1, .pos 1, .pos 50, .neg 42, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨2, _⟩ => [.pos 4, .neg 9, .pos 1, .pos 1, .pos 1, .pos 1, .pos 69, .neg 42, .neg 51, .neg 58, .pos 1, .pos 51, .pos 42, .neg 57, .neg 76, .pos 1, .pos 57, .neg 42, .neg 51, .pos 1, .pos 42, .neg 50, .neg 63, .neg 97, .pos 1, .pos 63, .pos 50, .neg 42, .neg 1, .pos 51, .pos 42, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨3, _⟩ => [.pos 4, .neg 9, .pos 1, .pos 1, .pos 1, .pos 1, .pos 69, .neg 42, .neg 51, .neg 58, .pos 1, .pos 51, .pos 42, .neg 57, .neg 76, .pos 1, .pos 57, .neg 42, .neg 51, .pos 1, .pos 42, .neg 50, .neg 63, .neg 97, .pos 1, .pos 63, .pos 50, .neg 42, .neg 1, .pos 51, .pos 42, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨4, _⟩ => [.pos 4, .neg 9, .pos 1, .pos 1, .pos 1, .pos 1, .pos 69, .neg 42, .neg 51, .neg 58, .pos 1, .pos 51, .pos 42, .neg 57, .neg 76, .pos 1, .pos 57, .neg 42, .neg 51, .pos 1, .pos 42, .neg 50, .neg 63, .neg 97, .neg 1, .neg 4, .neg 10, .pos 1, .pos 4, .neg 17, .pos 1, .pos 1, .pos 1, .pos 1, .pos 50, .neg 42, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨5, _⟩ => [.pos 194, .pos 170, .neg 171, .neg 226, .neg 1]
  | ⟨6, _⟩ => [.pos 4, .neg 9, .pos 1, .pos 1, .pos 1, .pos 1, .pos 42, .neg 50, .neg 1, .pos 63, .pos 50, .neg 42, .neg 1, .pos 51, .pos 42, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1]

def fam8H7V : Fin 7 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 6]
  | ⟨1, _⟩ => [.pos 17, .neg 4, .neg 1, .pos 10, .pos 4, .pos 1, .pos 58, .pos 51, .pos 42, .neg 78, .neg 1, .neg 1, .neg 1, .neg 1, .pos 9, .neg 4]
  | ⟨2, _⟩ => [.pos 9, .neg 4]
  | ⟨3, _⟩ => [.pos 17, .neg 4, .neg 1, .pos 10, .pos 4, .pos 1, .pos 171, .pos 76, .pos 57, .neg 42, .neg 51, .neg 1, .pos 58, .pos 51, .pos 42, .neg 69, .neg 1, .pos 91, .pos 69, .neg 42, .neg 51, .neg 58, .neg 1, .pos 65, .pos 58, .pos 51, .pos 42, .neg 80, .neg 1, .neg 1, .neg 1, .neg 1, .pos 17, .neg 4, .neg 1, .pos 10, .pos 4, .pos 1, .pos 114, .pos 92, .pos 80, .neg 42, .neg 51, .neg 58, .neg 65, .neg 1, .pos 16, .neg 4, .neg 1, .pos 10, .pos 4, .pos 65, .pos 58, .pos 51, .pos 42, .neg 5, .neg 1, .pos 3, .neg 38, .neg 47, .neg 55, .neg 62, .neg 138, .neg 1, .pos 6, .neg 2]
  | ⟨4, _⟩ => [.pos 16, .neg 17, .pos 1, .pos 65, .pos 58, .pos 51, .pos 42, .neg 80, .neg 92, .neg 122, .neg 1, .pos 130, .pos 122, .pos 92, .pos 80, .neg 42, .neg 51, .neg 58, .neg 65, .neg 1, .pos 17, .neg 16, .pos 1, .pos 1, .pos 1, .pos 1, .pos 42, .neg 50, .neg 1, .pos 63, .pos 50, .neg 42, .neg 1, .pos 51, .pos 42, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 9, .neg 4]
  | ⟨5, _⟩ => [.pos 9, .neg 4]
  | ⟨6, _⟩ => [.pos 17, .neg 4, .neg 1, .pos 10, .pos 4, .pos 1, .pos 111, .pos 76, .pos 57, .neg 42, .neg 51, .neg 1, .pos 58, .pos 51, .pos 42, .neg 69, .neg 1, .pos 91, .pos 69, .neg 42, .neg 51, .neg 58, .neg 1, .pos 65, .pos 58, .pos 51, .pos 42, .neg 80, .neg 1, .neg 1, .neg 1, .neg 1, .pos 9, .neg 4]


private def fam8PairOpNat_d8 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.id, .id)) ((.id, .id)) ((.id, .id)) ((.id, .id)) ((.id, .id)) ((.id, .id)) ((.id, .id)) ((.id, .id))
private def fam8PairOpNat_d64 : T64 (Mat3Op × Nfa4Op) := T64.mk fam8PairOpNat_d8 fam8PairOpNat_d8 fam8PairOpNat_d8 fam8PairOpNat_d8 fam8PairOpNat_d8 fam8PairOpNat_d8 fam8PairOpNat_d8 fam8PairOpNat_d8
private def fam8PairOpNat_lo_8_0_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.id, .id)) ((.id, .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .mat m4_5 m4_2 m4_1 m4_8)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .mat m4_5 m4_2 m4_4 m4_8)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .mat m4_1 m4_2 m4_6 m4_8))
private def fam8PairOpNat_lo_8_0_1 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0), .id)) ((.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .mat m4_0 m4_0 m4_2 m4_4)) ((.mat (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0), .id)) ((.mat (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0), .id)) ((.id, .full))
private def fam8PairOpNat_lo_8_0_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 3) (Int.negSucc 2) (Int.negSucc 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0), .mat m4_0 m4_0 m4_2 m4_4)) ((.mat (Int.ofNat 1) (Int.negSucc 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0), .id)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), .id))
private def fam8PairOpNat_lo_8_0_3 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1), .mat m4_1 m4_2 m4_1 m4_8)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), .mat m4_1 m4_2 m4_4 m4_0))
private def fam8PairOpNat_lo_8_0_4 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1), .mat m4_1 m4_2 m4_4 m4_1)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full))
private def fam8PairOpNat_lo_8_0_5 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), .full))
private def fam8PairOpNat_lo_8_0_6 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1), .full))
private def fam8PairOpNat_lo_8_0_7 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0), .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_lo_64_0 : T64 (Mat3Op × Nfa4Op) := T64.mk fam8PairOpNat_lo_8_0_0 fam8PairOpNat_lo_8_0_1 fam8PairOpNat_lo_8_0_2 fam8PairOpNat_lo_8_0_3 fam8PairOpNat_lo_8_0_4 fam8PairOpNat_lo_8_0_5 fam8PairOpNat_lo_8_0_6 fam8PairOpNat_lo_8_0_7
private def fam8PairOpNat_lo_8_1_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_lo_8_1_1 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_lo_8_1_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 2), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1), .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_lo_8_1_3 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .mat m4_8 m4_2 m4_4 m4_4)) ((.mat (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0), .mat m4_1 m4_2 m4_0 m4_8)) ((.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2), .id)) ((.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1), .id)) ((.id, .full))
private def fam8PairOpNat_lo_8_1_4 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1), .mat m4_4 m4_2 m4_8 m4_8)) ((.mat (Int.ofNat 6) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0), .mat m4_1 m4_2 m4_2 m4_8)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2), .id)) ((.mat (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1), .id)) ((.id, .full))
private def fam8PairOpNat_lo_8_1_5 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .mat m4_2 m4_4 m4_4 m4_8)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.id, .full))
private def fam8PairOpNat_lo_8_1_6 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .mat m4_1 m4_10 m4_4 m4_8)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 2), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 1), .id)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 4) (Int.negSucc 4) (Int.ofNat 1), .mat m4_0 m4_2 m4_4 m4_1))
private def fam8PairOpNat_lo_8_1_7 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0), .mat m4_3 m4_2 m4_0 m4_8)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 2), .mat m4_9 m4_2 m4_4 m4_8)) ((.mat (Int.ofNat 30) (Int.ofNat 23) (Int.ofNat 7) (Int.ofNat 35) (Int.negSucc 34) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 69) (Int.ofNat 0), .mat m4_14 m4_4 m4_2 m4_2)) ((.mat (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1), .mat m4_8 m4_0 m4_4 m4_0)) ((.id, .full))
private def fam8PairOpNat_lo_64_1 : T64 (Mat3Op × Nfa4Op) := T64.mk fam8PairOpNat_lo_8_1_0 fam8PairOpNat_lo_8_1_1 fam8PairOpNat_lo_8_1_2 fam8PairOpNat_lo_8_1_3 fam8PairOpNat_lo_8_1_4 fam8PairOpNat_lo_8_1_5 fam8PairOpNat_lo_8_1_6 fam8PairOpNat_lo_8_1_7
private def fam8PairOpNat_lo_8_2_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 2), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_lo_8_2_1 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2), .id)) ((.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 1), .mat m4_2 m4_4 m4_5 m4_8)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_lo_8_2_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 26) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 17) (Int.ofNat 0) (Int.ofNat 36) (Int.ofNat 0), .mat m4_10 m4_8 m4_0 m4_0))
private def fam8PairOpNat_lo_8_2_3 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .mat m4_8 m4_12 m4_0 m4_1)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .mat m4_9 m4_11 m4_0 m4_5)) ((.mat (Int.ofNat 3) (Int.ofNat 10) (Int.ofNat 4) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0), .mat m4_0 m4_8 m4_9 m4_10)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2), .mat m4_9 m4_2 m4_4 m4_10))
private def fam8PairOpNat_lo_8_2_4 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1), .mat m4_1 m4_2 m4_4 m4_0)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2), .mat m4_9 m4_2 m4_12 m4_4)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 0), .id)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), .id))
private def fam8PairOpNat_lo_8_2_5 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 67) (Int.ofNat 60) (Int.ofNat 52) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0), .mat m4_0 m4_2 m4_0 m4_8)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_lo_8_2_6 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.mat (Int.ofNat 46) (Int.negSucc 2) (Int.negSucc 2) (Int.ofNat 29) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 29) (Int.ofNat 29) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 309) (Int.ofNat 0) (Int.ofNat 413) (Int.negSucc 3) (Int.ofNat 236) (Int.negSucc 412) (Int.ofNat 0) (Int.ofNat 236) (Int.ofNat 413), .mat m4_1 m4_15 m4_1 m4_1)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.negSucc 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 10) (Int.negSucc 10) (Int.ofNat 0) (Int.ofNat 11) (Int.ofNat 0), .mat m4_1 m4_4 m4_0 m4_15)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1), .mat m4_1 m4_0 m4_4 m4_8)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0), .id))
private def fam8PairOpNat_lo_8_2_7 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 1) (Int.negSucc 23) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 42) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0), .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 218) (Int.ofNat 257) (Int.ofNat 771) (Int.negSucc 3) (Int.negSucc 256) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 256) (Int.ofNat 0), .id))
private def fam8PairOpNat_lo_64_2 : T64 (Mat3Op × Nfa4Op) := T64.mk fam8PairOpNat_lo_8_2_0 fam8PairOpNat_lo_8_2_1 fam8PairOpNat_lo_8_2_2 fam8PairOpNat_lo_8_2_3 fam8PairOpNat_lo_8_2_4 fam8PairOpNat_lo_8_2_5 fam8PairOpNat_lo_8_2_6 fam8PairOpNat_lo_8_2_7
private def fam8PairOpNat_lo_8_3_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 85) (Int.ofNat 0) (Int.ofNat 316) (Int.negSucc 1) (Int.negSucc 315) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 64353) (Int.ofNat 115876) (Int.negSucc 26) (Int.negSucc 36244) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 108734) (Int.negSucc 108734) (Int.ofNat 0), .mat m4_9 m4_3 m4_13 m4_6)) ((.mat (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 213) (Int.ofNat 42) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 213) (Int.negSucc 212), .id)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 28) (Int.negSucc 86) (Int.ofNat 261) (Int.negSucc 28) (Int.ofNat 87) (Int.ofNat 0) (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 0), .id)) ((.id, .full))
private def fam8PairOpNat_lo_8_3_1 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.mat (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .mat m4_4 m4_1 m4_10 m4_8)) ((.mat (Int.ofNat 2) (Int.negSucc 4) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 4) (Int.ofNat 0), .mat m4_0 m4_0 m4_4 m4_1)) ((.mat (Int.ofNat 4) (Int.ofNat 0) (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 337) (Int.ofNat 0) (Int.negSucc 337) (Int.ofNat 0) (Int.ofNat 0), .id))
private def fam8PairOpNat_lo_8_3_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 207) (Int.negSucc 382) (Int.negSucc 382) (Int.negSucc 6) (Int.ofNat 0) (Int.negSucc 382) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 0), .id)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 1), .id))
private def fam8PairOpNat_lo_8_3_3 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 11) (Int.ofNat 0) (Int.negSucc 7) (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 0), .mat m4_11 m4_2 m4_4 m4_8)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 7) (Int.negSucc 7) (Int.negSucc 1) (Int.negSucc 7) (Int.ofNat 0) (Int.negSucc 5), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0), .id)) ((.mat (Int.ofNat 131728) (Int.ofNat 396861) (Int.ofNat 174) (Int.ofNat 0) (Int.negSucc 3216) (Int.ofNat 0) (Int.ofNat 3217) (Int.ofNat 3217) (Int.ofNat 0), .mat m4_13 m4_10 m4_7 m4_13)) ((.mat (Int.ofNat 319) (Int.ofNat 854) (Int.ofNat 427) (Int.ofNat 268) (Int.negSucc 853) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 853), .mat m4_0 m4_9 m4_12 m4_4)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1), .mat m4_6 m4_8 m4_3 m4_7))
private def fam8PairOpNat_lo_8_3_4 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 1) (Int.ofNat 12) (Int.negSucc 11) (Int.ofNat 25) (Int.negSucc 11) (Int.ofNat 12) (Int.negSucc 0) (Int.ofNat 24) (Int.ofNat 0), .mat m4_1 m4_4 m4_4 m4_8)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 106) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 127) (Int.negSucc 127) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 128), .id))
private def fam8PairOpNat_lo_8_3_5 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 7) (Int.ofNat 0) (Int.negSucc 309) (Int.negSucc 14) (Int.ofNat 31) (Int.ofNat 0) (Int.negSucc 40) (Int.ofNat 0) (Int.ofNat 0), .mat m4_0 m4_8 m4_4 m4_8)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 0) (Int.ofNat 3533) (Int.ofNat 96) (Int.ofNat 0) (Int.negSucc 2665) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2666) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 91) (Int.negSucc 82) (Int.negSucc 82) (Int.negSucc 53) (Int.negSucc 82) (Int.ofNat 0) (Int.negSucc 12) (Int.ofNat 0) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 302) (Int.ofNat 0) (Int.ofNat 11) (Int.negSucc 399) (Int.ofNat 200) (Int.ofNat 0) (Int.ofNat 200) (Int.ofNat 0) (Int.ofNat 0), .full)) ((.mat (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.id, .full))
private def fam8PairOpNat_lo_8_3_6 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 5) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 12) (Int.negSucc 19) (Int.negSucc 30) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0), .mat m4_8 m4_4 m4_9 m4_10)) ((.mat (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .mat m4_0 m4_2 m4_12 m4_7)) ((.mat (Int.ofNat 7) (Int.negSucc 9) (Int.negSucc 13) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0), .mat m4_2 m4_5 m4_2 m4_8)) ((.mat (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 0) (Int.negSucc 90) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 90) (Int.ofNat 0) (Int.ofNat 273), .id))
private def fam8PairOpNat_lo_8_3_7 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0), .id)) ((.mat (Int.ofNat 79531) (Int.ofNat 449) (Int.ofNat 449) (Int.negSucc 2312) (Int.ofNat 0) (Int.negSucc 2312) (Int.ofNat 0) (Int.negSucc 115392) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 7) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 2) (Int.ofNat 0) (Int.ofNat 1), .id))
private def fam8PairOpNat_lo_64_3 : T64 (Mat3Op × Nfa4Op) := T64.mk fam8PairOpNat_lo_8_3_0 fam8PairOpNat_lo_8_3_1 fam8PairOpNat_lo_8_3_2 fam8PairOpNat_lo_8_3_3 fam8PairOpNat_lo_8_3_4 fam8PairOpNat_lo_8_3_5 fam8PairOpNat_lo_8_3_6 fam8PairOpNat_lo_8_3_7
private def fam8PairOpNat_lo_8_4_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1), .id)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 27) (Int.negSucc 52) (Int.ofNat 24) (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (Int.ofNat 0), .mat m4_0 m4_10 m4_9 m4_9)) ((.mat (Int.ofNat 30) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 23) (Int.ofNat 1) (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 0), .mat m4_10 m4_13 m4_1 m4_1)) ((.mat (Int.ofNat 6) (Int.ofNat 3) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 6) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7), .mat m4_4 m4_9 m4_4 m4_15)) ((.mat (Int.ofNat 206) (Int.ofNat 0) (Int.ofNat 533) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0), .mat m4_0 m4_1 m4_4 m4_8)) ((.mat (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0), .id))
private def fam8PairOpNat_lo_8_4_1 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 515) (Int.ofNat 0) (Int.ofNat 23) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0), .id)) ((.id, .full)) ((.mat (Int.ofNat 39283) (Int.ofNat 14445) (Int.ofNat 11052) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 11052) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 11052), .mat m4_0 m4_7 m4_2 m4_11)) ((.mat (Int.ofNat 10) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1), .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_lo_8_4_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.negSucc 17) (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 118) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 122) (Int.negSucc 106) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0), .mat m4_0 m4_0 m4_4 m4_8)) ((.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1), .full))
private def fam8PairOpNat_lo_8_4_3 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 0) (Int.ofNat 18447) (Int.ofNat 18447) (Int.ofNat 14258) (Int.ofNat 0) (Int.ofNat 18447) (Int.ofNat 0) (Int.ofNat 36894) (Int.ofNat 0), .mat m4_12 m4_1 m4_4 m4_12)) ((.mat (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7), .mat m4_1 m4_9 m4_10 m4_8)) ((.mat (Int.ofNat 26) (Int.negSucc 33) (Int.ofNat 34) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0), .mat m4_0 m4_1 m4_4 m4_8)) ((.mat (Int.ofNat 39) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 53) (Int.ofNat 53) (Int.negSucc 52) (Int.ofNat 53) (Int.ofNat 0) (Int.ofNat 0), .mat m4_11 m4_15 m4_15 m4_15)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0), .mat m4_3 m4_15 m4_15 m4_15)) ((.mat (Int.ofNat 307) (Int.ofNat 0) (Int.ofNat 502) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .id))
private def fam8PairOpNat_lo_8_4_4 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1), .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_lo_8_4_5 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1), .mat m4_4 m4_11 m4_11 m4_15)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 40) (Int.ofNat 5) (Int.ofNat 1) (Int.negSucc 117) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0), .mat m4_2 m4_8 m4_9 m4_2)) ((.mat (Int.ofNat 213) (Int.negSucc 186) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 720681) (Int.negSucc 840173) (Int.negSucc 123) (Int.negSucc 8732) (Int.ofNat 8733) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 2910) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 166552) (Int.ofNat 0) (Int.ofNat 242281) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0), .mat m4_0 m4_0 m4_4 m4_8)) ((.id, .full))
private def fam8PairOpNat_lo_8_4_6 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 107871) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 293141) (Int.ofNat 293141) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 293141) (Int.negSucc 293140), .mat m4_2 m4_8 m4_9 m4_11))
private def fam8PairOpNat_lo_8_4_7 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1), .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 11) (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 19) (Int.negSucc 18) (Int.negSucc 18) (Int.ofNat 0) (Int.ofNat 19), .mat m4_8 m4_2 m4_4 m4_8)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0), .id)) ((.id, .full))
private def fam8PairOpNat_lo_64_4 : T64 (Mat3Op × Nfa4Op) := T64.mk fam8PairOpNat_lo_8_4_0 fam8PairOpNat_lo_8_4_1 fam8PairOpNat_lo_8_4_2 fam8PairOpNat_lo_8_4_3 fam8PairOpNat_lo_8_4_4 fam8PairOpNat_lo_8_4_5 fam8PairOpNat_lo_8_4_6 fam8PairOpNat_lo_8_4_7
private def fam8PairOpNat_lo_8_5_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.mat (Int.ofNat 167056283) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 352393850) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 117464616), .mat m4_1 m4_3 m4_4 m4_8)) ((.mat (Int.ofNat 37631) (Int.negSucc 68980) (Int.ofNat 206943) (Int.ofNat 22040) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 137962) (Int.ofNat 0), .id)) ((.id, .full)) ((.mat (Int.ofNat 19) (Int.negSucc 464) (Int.ofNat 0) (Int.ofNat 5379) (Int.ofNat 465) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 650) (Int.ofNat 2170), .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_lo_8_5_1 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0), .id)) ((.id, .full))
private def fam8PairOpNat_lo_8_5_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .mat m4_4 m4_11 m4_11 m4_15)) ((.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1442512) (Int.ofNat 238411) (Int.ofNat 248) (Int.negSucc 17465) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 5822) (Int.ofNat 0), .mat m4_1 m4_8 m4_9 m4_0)) ((.mat (Int.ofNat 25787) (Int.ofNat 0) (Int.ofNat 37512) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .mat m4_1 m4_0 m4_4 m4_2)) ((.id, .full))
private def fam8PairOpNat_lo_8_5_3 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_lo_8_5_4 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 1255945) (Int.ofNat 3779270) (Int.negSucc 0) (Int.ofNat 3541375) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3541375) (Int.negSucc 3541374) (Int.ofNat 0), .mat m4_15 m4_8 m4_8 m4_15)) ((.mat (Int.ofNat 7222) (Int.negSucc 22610) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1), .mat m4_0 m4_3 m4_4 m4_8)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_lo_8_5_5 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_lo_8_5_6 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.mat (Int.ofNat 5498416) (Int.negSucc 789) (Int.negSucc 394) (Int.ofNat 60284) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 6803479) (Int.ofNat 0), .id)) ((.mat (Int.ofNat 444539) (Int.negSucc 2998) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0), .id)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.id, .full)) ((.id, .full))
private def fam8PairOpNat_lo_8_5_7 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.mat (Int.ofNat 214295) (Int.negSucc 1441) (Int.negSucc 18056) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0), .mat m4_9 m4_9 m4_15 m4_9)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 199) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0), .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_lo_64_5 : T64 (Mat3Op × Nfa4Op) := T64.mk fam8PairOpNat_lo_8_5_0 fam8PairOpNat_lo_8_5_1 fam8PairOpNat_lo_8_5_2 fam8PairOpNat_lo_8_5_3 fam8PairOpNat_lo_8_5_4 fam8PairOpNat_lo_8_5_5 fam8PairOpNat_lo_8_5_6 fam8PairOpNat_lo_8_5_7
private def fam8PairOpNat_lo_8_6_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1), .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_lo_8_6_1 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_lo_8_6_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.mat (Int.ofNat 75986295) (Int.negSucc 8) (Int.ofNat 9) (Int.ofNat 45802975) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 45802975) (Int.ofNat 0), .mat m4_4 m4_11 m4_11 m4_15)) ((.mat (Int.ofNat 585089) (Int.negSucc 771664) (Int.ofNat 771665) (Int.ofNat 491800) (Int.negSucc 771664) (Int.ofNat 771665) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 771665), .id)) ((.mat (Int.ofNat 3779272) (Int.ofNat 1267384) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3541375) (Int.negSucc 3541374) (Int.negSucc 3541374) (Int.ofNat 3541375), .id)) ((.mat (Int.ofNat 45469) (Int.negSucc 197386) (Int.negSucc 233552) (Int.ofNat 56963) (Int.negSucc 356598) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 356598) (Int.ofNat 0), .mat m4_0 m4_3 m4_4 m4_8)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_lo_8_6_3 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_lo_8_6_4 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.mat (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.id, .full))
private def fam8PairOpNat_lo_8_6_5 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.zero, .zero)) ((.id, .full)) ((.mat (Int.ofNat 214290) (Int.negSucc 1515) (Int.negSucc 18056) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 0), .mat m4_0 m4_8 m4_15 m4_15)) ((.mat (Int.ofNat 3) (Int.ofNat 587) (Int.ofNat 587) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0), .mat m4_0 m4_0 m4_4 m4_8)) ((.id, .full))
private def fam8PairOpNat_lo_8_6_6 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1), .id)) ((.mat (Int.ofNat 7410583) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 6934936) (Int.negSucc 3467467) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 10402403), .id)) ((.mat (Int.ofNat 76330) (Int.negSucc 1120) (Int.ofNat 1121) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0), .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_lo_8_6_7 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_lo_64_6 : T64 (Mat3Op × Nfa4Op) := T64.mk fam8PairOpNat_lo_8_6_0 fam8PairOpNat_lo_8_6_1 fam8PairOpNat_lo_8_6_2 fam8PairOpNat_lo_8_6_3 fam8PairOpNat_lo_8_6_4 fam8PairOpNat_lo_8_6_5 fam8PairOpNat_lo_8_6_6 fam8PairOpNat_lo_8_6_7
private def fam8PairOpNat_lo_8_7_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 58618460536) (Int.negSucc 53862763245) (Int.negSucc 56190311378) (Int.ofNat 1529842) (Int.ofNat 1529842) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 764921) (Int.ofNat 0), .mat m4_5 m4_0 m4_15 m4_9)) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 114872) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0), .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_lo_8_7_1 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.zero, .zero)) ((.id, .full)) ((.id, .full))
private def fam8PairOpNat_lo_8_7_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_lo_8_7_3 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 219107654) (Int.ofNat 14) (Int.ofNat 0) (Int.negSucc 63690562) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 63690562), .id))
private def fam8PairOpNat_lo_8_7_4 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.id, .full)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_lo_8_7_5 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.mat (Int.ofNat 33274854) (Int.negSucc 1579) (Int.negSucc 789) (Int.ofNat 0) (Int.negSucc 131180719) (Int.ofNat 0) (Int.ofNat 1639759) (Int.ofNat 0) (Int.ofNat 0), .id))
private def fam8PairOpNat_lo_8_7_6 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 3532598) (Int.negSucc 75426) (Int.ofNat 75427) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1), .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_lo_8_7_7 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_lo_64_7 : T64 (Mat3Op × Nfa4Op) := T64.mk fam8PairOpNat_lo_8_7_0 fam8PairOpNat_lo_8_7_1 fam8PairOpNat_lo_8_7_2 fam8PairOpNat_lo_8_7_3 fam8PairOpNat_lo_8_7_4 fam8PairOpNat_lo_8_7_5 fam8PairOpNat_lo_8_7_6 fam8PairOpNat_lo_8_7_7
private def fam8PairOpNat_lo_512 : T512 (Mat3Op × Nfa4Op) := T512.mk fam8PairOpNat_lo_64_0 fam8PairOpNat_lo_64_1 fam8PairOpNat_lo_64_2 fam8PairOpNat_lo_64_3 fam8PairOpNat_lo_64_4 fam8PairOpNat_lo_64_5 fam8PairOpNat_lo_64_6 fam8PairOpNat_lo_64_7
private def fam8PairOpNat_hi_8_0_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .id)) ((.id, .id)) ((.id, .full))
private def fam8PairOpNat_hi_8_0_1 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .id)) ((.id, .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_hi_8_0_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_hi_8_0_3 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_hi_8_0_4 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_hi_8_0_5 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.zero, .zero)) ((.id, .full)) ((.id, .full))
private def fam8PairOpNat_hi_8_0_6 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .id))
private def fam8PairOpNat_hi_8_0_7 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.id, .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .id)) ((.id, .id)) ((.id, .id))
private def fam8PairOpNat_hi_64_0 : T64 (Mat3Op × Nfa4Op) := T64.mk fam8PairOpNat_hi_8_0_0 fam8PairOpNat_hi_8_0_1 fam8PairOpNat_hi_8_0_2 fam8PairOpNat_hi_8_0_3 fam8PairOpNat_hi_8_0_4 fam8PairOpNat_hi_8_0_5 fam8PairOpNat_hi_8_0_6 fam8PairOpNat_hi_8_0_7
private def fam8PairOpNat_hi_8_1_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.id, .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .id)) ((.id, .id)) ((.id, .id)) ((.id, .id)) ((.id, .id))
private def fam8PairOpNat_hi_8_1_1 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.id, .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .id)) ((.id, .id)) ((.zero, .zero))
private def fam8PairOpNat_hi_8_1_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.id, .full)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_hi_8_1_3 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_hi_8_1_4 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .id)) ((.id, .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .id))
private def fam8PairOpNat_hi_8_1_5 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.id, .id)) ((.id, .id)) ((.id, .id)) ((.id, .id)) ((.id, .id)) ((.id, .id)) ((.id, .id)) ((.id, .full))
private def fam8PairOpNat_hi_8_1_6 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_hi_8_1_7 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .id)) ((.id, .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_hi_64_1 : T64 (Mat3Op × Nfa4Op) := T64.mk fam8PairOpNat_hi_8_1_0 fam8PairOpNat_hi_8_1_1 fam8PairOpNat_hi_8_1_2 fam8PairOpNat_hi_8_1_3 fam8PairOpNat_hi_8_1_4 fam8PairOpNat_hi_8_1_5 fam8PairOpNat_hi_8_1_6 fam8PairOpNat_hi_8_1_7
private def fam8PairOpNat_hi_8_2_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .id)) ((.id, .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_hi_8_2_1 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .id)) ((.id, .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_hi_8_2_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .id)) ((.id, .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_hi_8_2_3 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .id)) ((.id, .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_hi_8_2_4 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .id)) ((.id, .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .id)) ((.id, .id)) ((.id, .id))
private def fam8PairOpNat_hi_8_2_5 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.id, .id)) ((.id, .id)) ((.id, .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .id)) ((.id, .id)) ((.id, .id))
private def fam8PairOpNat_hi_8_2_7 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.id, .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .id)) ((.id, .id)) ((.id, .id)) ((.id, .id)) ((.id, .id))
private def fam8PairOpNat_hi_64_2 : T64 (Mat3Op × Nfa4Op) := T64.mk fam8PairOpNat_hi_8_2_0 fam8PairOpNat_hi_8_2_1 fam8PairOpNat_hi_8_2_2 fam8PairOpNat_hi_8_2_3 fam8PairOpNat_hi_8_2_4 fam8PairOpNat_hi_8_2_5 fam8PairOpNat_d8 fam8PairOpNat_hi_8_2_7
private def fam8PairOpNat_hi_8_3_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.id, .id)) ((.id, .id)) ((.id, .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .id))
private def fam8PairOpNat_hi_8_3_1 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.id, .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .id)) ((.id, .id)) ((.id, .id))
private def fam8PairOpNat_hi_8_3_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.id, .id)) ((.id, .id)) ((.id, .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .id)) ((.id, .id)) ((.id, .full))
private def fam8PairOpNat_hi_8_3_3 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full)) ((.zero, .zero)) ((.id, .full))
private def fam8PairOpNat_hi_8_3_4 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.zero, .zero)) ((.id, .id)) ((.id, .id)) ((.id, .full)) ((.zero, .zero)) ((.id, .id)) ((.id, .id)) ((.id, .id))
private def fam8PairOpNat_hi_64_3 : T64 (Mat3Op × Nfa4Op) := T64.mk fam8PairOpNat_hi_8_3_0 fam8PairOpNat_hi_8_3_1 fam8PairOpNat_hi_8_3_2 fam8PairOpNat_hi_8_3_3 fam8PairOpNat_hi_8_3_4 fam8PairOpNat_d8 fam8PairOpNat_d8 fam8PairOpNat_d8
private def fam8PairOpNat_hi_512 : T512 (Mat3Op × Nfa4Op) := T512.mk fam8PairOpNat_hi_64_0 fam8PairOpNat_hi_64_1 fam8PairOpNat_hi_64_2 fam8PairOpNat_hi_64_3 fam8PairOpNat_d64 fam8PairOpNat_d64 fam8PairOpNat_d64 fam8PairOpNat_d64
private def fam8PairOpNat_t1024 : T1024 (Mat3Op × Nfa4Op) := T1024.mk fam8PairOpNat_lo_512 fam8PairOpNat_hi_512
def fam8PairOpNat (k : Nat) : Mat3Op × Nfa4Op := getT1024 fam8PairOpNat_t1024 ((.id, .id)) k

def fam8MatOp (l : SignedLetter) : Mat3Op := (fam8PairOpNat (encLetter l)).1
def fam8Rep3 (K : Type) [OrderedFieldK K] : LinearRep K 3 := intMat3Rep K fam8MatOp
def fam8Nfa4Op (l : SignedLetter) : Nfa4Op := (fam8PairOpNat (encLetter l)).2
def fam8NFA4 : PromiseSafeNFA 4 := nfa4OfOp m4_11 fam8Nfa4Op

/-- `[机证]` EXPLICIT RANK-2 LEFT-KERNEL COLLAPSE ON `M[123]` IN `fam8Rep3 K`:
    In `fam8Rep3 K`, `w_m1 = [1, -1, -1]` satisfies `w_m1 * M[1] = e_0` (`M[-1] = I_3`), and
    `(w_m1 - e_0) = [0, -1, -1]` lies in the exact left kernel of `M[123]`, collapsing the
    coupled `P_123` twin prefixes (`w_m1 * M[123] = e_0 * M[123]`) without collapsing `M[-1] = M[1]`! -/
theorem theorem_fam8_M123_left_kernel (K : Type) [OrderedFieldK K] :
    (∀ j : Fin 3,
      FieldK.vecMat (vec3 (OrderedFieldK.intCast K (Int.ofNat 1)) (OrderedFieldK.intCast K (Int.negSucc 0)) (OrderedFieldK.intCast K (Int.negSucc 0)))
        ((fam8Rep3 K).mat (.pos 1)) j =
      (fam8Rep3 K).alpha j) ∧
    (∀ j : Fin 3,
      FieldK.vecMat (vec3 (OrderedFieldK.intCast K (Int.ofNat 0)) (OrderedFieldK.intCast K (Int.negSucc 0)) (OrderedFieldK.intCast K (Int.negSucc 0)))
        ((fam8Rep3 K).mat (.pos 123)) j =
      FieldK.zero) := by
  have hm1 : fam8MatOp (.pos 1) = .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) := rfl
  have hm123 : fam8MatOp (.pos 123) = .mat (Int.ofNat 7) (Int.negSucc 9) (Int.negSucc 13) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) := rfl
  have h1 : OrderedFieldK.intCast K (Int.ofNat 1) = FieldK.one := by
    change OrderedFieldK.natCast K 1 = FieldK.one
    simp [OrderedFieldK.natCast, FieldK.zero_add]
  have h0 : OrderedFieldK.intCast K (Int.ofNat 0) = FieldK.zero := rfl
  have hn1 : OrderedFieldK.intCast K (Int.negSucc 0) = FieldK.neg FieldK.one := by
    change FieldK.neg (OrderedFieldK.natCast K 1) = FieldK.neg FieldK.one
    simp [OrderedFieldK.natCast, FieldK.zero_add]
  constructor
  · intro ⟨j, hj⟩
    have hc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hc with rfl | rfl | rfl
    · rw [FieldK.vecMat3_eq]
      change FieldK.add (FieldK.mul (OrderedFieldK.intCast K (Int.ofNat 1)) (mat3OpEntry K (fam8MatOp (.pos 1)) 0 0))
        (FieldK.add (FieldK.mul (OrderedFieldK.intCast K (Int.negSucc 0)) (mat3OpEntry K (fam8MatOp (.pos 1)) 1 0))
          (FieldK.mul (OrderedFieldK.intCast K (Int.negSucc 0)) (mat3OpEntry K (fam8MatOp (.pos 1)) 2 0))) = FieldK.one
      rw [hm1]; dsimp only [mat3OpEntry]
      simp only [h1, h0, FieldK.mul_one, FieldK.mul_zero, FieldK.add_zero]
    · rw [FieldK.vecMat3_eq]
      change FieldK.add (FieldK.mul (OrderedFieldK.intCast K (Int.ofNat 1)) (mat3OpEntry K (fam8MatOp (.pos 1)) 0 1))
        (FieldK.add (FieldK.mul (OrderedFieldK.intCast K (Int.negSucc 0)) (mat3OpEntry K (fam8MatOp (.pos 1)) 1 1))
          (FieldK.mul (OrderedFieldK.intCast K (Int.negSucc 0)) (mat3OpEntry K (fam8MatOp (.pos 1)) 2 1))) = FieldK.zero
      rw [hm1]; dsimp only [mat3OpEntry]
      simp only [h1, h0, hn1, FieldK.mul_zero, FieldK.zero_add, FieldK.mul_one, FieldK.mul_neg, FieldK.neg_neg, FieldK.neg_add]
    · rw [FieldK.vecMat3_eq]
      change FieldK.add (FieldK.mul (OrderedFieldK.intCast K (Int.ofNat 1)) (mat3OpEntry K (fam8MatOp (.pos 1)) 0 2))
        (FieldK.add (FieldK.mul (OrderedFieldK.intCast K (Int.negSucc 0)) (mat3OpEntry K (fam8MatOp (.pos 1)) 1 2))
          (FieldK.mul (OrderedFieldK.intCast K (Int.negSucc 0)) (mat3OpEntry K (fam8MatOp (.pos 1)) 2 2))) = FieldK.zero
      rw [hm1]; dsimp only [mat3OpEntry]
      simp only [h1, h0, hn1, FieldK.mul_one, FieldK.mul_zero, FieldK.zero_add, FieldK.add_neg]
  · intro ⟨j, hj⟩
    have hc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hc with rfl | rfl | rfl
    · rw [FieldK.vecMat3_eq]
      change FieldK.add (FieldK.mul (OrderedFieldK.intCast K (Int.ofNat 0)) (mat3OpEntry K (fam8MatOp (.pos 123)) 0 0))
        (FieldK.add (FieldK.mul (OrderedFieldK.intCast K (Int.negSucc 0)) (mat3OpEntry K (fam8MatOp (.pos 123)) 1 0))
          (FieldK.mul (OrderedFieldK.intCast K (Int.negSucc 0)) (mat3OpEntry K (fam8MatOp (.pos 123)) 2 0))) = FieldK.zero
      rw [hm123]; dsimp only [mat3OpEntry]
      simp only [h0, FieldK.zero_mul, FieldK.mul_zero, FieldK.add_zero]
    · rw [FieldK.vecMat3_eq]
      change FieldK.add (FieldK.mul (OrderedFieldK.intCast K (Int.ofNat 0)) (mat3OpEntry K (fam8MatOp (.pos 123)) 0 1))
        (FieldK.add (FieldK.mul (OrderedFieldK.intCast K (Int.negSucc 0)) (mat3OpEntry K (fam8MatOp (.pos 123)) 1 1))
          (FieldK.mul (OrderedFieldK.intCast K (Int.negSucc 0)) (mat3OpEntry K (fam8MatOp (.pos 123)) 2 1))) = FieldK.zero
      rw [hm123]; dsimp only [mat3OpEntry]
      simp only [h0, FieldK.zero_mul, FieldK.mul_zero, FieldK.add_zero]
    · rw [FieldK.vecMat3_eq]
      change FieldK.add (FieldK.mul (OrderedFieldK.intCast K (Int.ofNat 0)) (mat3OpEntry K (fam8MatOp (.pos 123)) 0 2))
        (FieldK.add (FieldK.mul (OrderedFieldK.intCast K (Int.negSucc 0)) (mat3OpEntry K (fam8MatOp (.pos 123)) 1 2))
          (FieldK.mul (OrderedFieldK.intCast K (Int.negSucc 0)) (mat3OpEntry K (fam8MatOp (.pos 123)) 2 2))) = FieldK.zero
      rw [hm123]; dsimp only [mat3OpEntry]
      simp only [h0, h1, hn1, FieldK.zero_mul, FieldK.zero_add, FieldK.mul_one, FieldK.mul_neg, FieldK.neg_neg, FieldK.neg_add]

def fam8Chunk_0 : List Nat := [
  1080812039516364252591581182495056295150850013514989153942775518191407485205269820364487828988748064265644993923788540381124233453958922374875206752652813436425108231599207702128028951420658551707431435872606697052748243867576585963622301724138518721549685657910215083906066624863111654110548884381408596485061124273613386332105251696066094897902081189982168314216493460766458162048338354045879781020971044170920911208569366957279661019140584136216754215235968689507339270944766065231255661803076162753193985877164630910710335675213774272836502968451676847355938859663921151677809759055577514955870171124077276619014258127552359414460024618853250914750490832905983652109200720279976175395674128502289296868249324,
  55751376402432522603268977160714451511989164973955052254347170469033155381889999031491540880389422145804836650527465495581708668575430761925608339190208285469832874799118476122634834810408269621252858685623988657603817351015075519420217368340559434881002606172759573963761588229048044412947567738438708415933471317156688891436070469231,
  42949298101699488617827228443016837705477504966793608196952780612869044158888921653752988944191431191817056395985358586207874967744845097768759944235244292019475831650486508007250473494319759450034091673355111086803467008972322305590203314482017975232471033288688963482120470344015342897077184086675044,
  35526826712486371701523236255189831826603128022253515717853618026141072219915362287852556530870909671979630970991456299737354141668237512269068629831937174345714522805048912918468985284584294705049340610609841182014461990708442855778260697779256489911788339466612875058378457692,
  30814610162555020491453903557629363651667533946782795009723841951217515992208774074715582192077291921113155775846785039437310888904280496730965759817050285373506007045579194839477525712968140757466323916368963177517793280388796610499241060457120848444463415894,
  101848298340925765468504332668045317770369375358741662230818752976040564881950874364655348192513401792256623320870185637316097044201707581598920139588677897698550713733147967570192573077267275001043027888663837071629647063700494619360846,
  93784943481261470200577451771101870311518382147162684816113467322690260481151197952188045411445161182168611667921360520742522235982540994500413403264260221967333244214009989353148779225014843536048674439596028150502984,
  19175978982291509183023198957470475308893219049144551786694157129900985541930027757701612395276178497092730886291752693425914627020586372642025564395235169536076222667599380491330418874371099616886338,
  16632510457709461209802344213209052676184081409467430312413317631639717663034768212735079666090327917123989104332927903563639400054311774698193309999990833638940006957497181667331644,
  7568198758285024320826532666033203094899523963876412570844038513480460025219771213903667609268399634881901800717883567912961901897234365603635019082677958455452757919288,
  58362513611723381835559497337227038590557846119165299378707832507223525504878200818800678091595405975682279297138196921654606185648376948437854910504943759924,
  308919593572075129699455178668863984241435584481746786376886243800249916917411929672949908756252627104484167726129453311323014698,
  276033052111526188197141977184933151070349250380953135925568888511484120627195131351105643919723808084221637742824998,
  293706807420004701339678403854029393960506641565837722446243940065845131821712014238501205755673322340748835,
  221638938661066501158644617418134984151565482608653590325616269508764808689922288387612,
  23407577266571246815784689522696557847629533299216,
  6368620659900906115223710089738,
  6066497171094055146229256,
]
def fam8Chunk_1 : List Nat := [
  330181200162671284415586289227490434554880670085548775036760448674303884177869063914548377696282532459198317605797456766986413847549082381146169974360859302139598597597030873840472231582404674725141856067834532008713866994033322435222256236467342315619427582721010388237730579206793577821209509713848662652236662652714911250849819333846802262618611793827097666966965810999106025187519286267437844839938225528440924594101385080723965487567589585379146893798544255641331063219092956835405073572200715994456108608925886458385741087190636239070454791195988302237370,
  57089409436090903009857247896257075883686437198808940707282235394526060983213087072237320887530466824876947310601144643106397006628684844635962372316693502803400426325581094595756754645892787948511485589587906524654201658638284735828650658432734654002156802881703725309989512980662288250280789023956882732901698396632802317691099837105776,
  42949298101699488617827228443016837705477504966793608196952780612871826010467812964385567430543410112006583023910729593431995983408097950149021181114767319862976580494566872460421580099333395061951235670871114900870386400371495588115389274852754531919925257833540350938787005396464585755697055319834212,
  35526826712486371701523236255189831833186486406714636316916990567534797252079681186320831501033717399278384671872311417622319124255672836832366700077740836760971026314872912758883896076045643045058733602022063336029415420118969131323948521641292983931783786371994074906131186268,
  32311460665811293159854848474873344899076595435181594461041741641481414491489546788452645766257664412028065433197488063316148647849632317167067135792083614096320891180705443723426994531086418508541584638098364992387663079564360448674050270903758844909412453926846040,
  1107478230481732264628656330159950711355923745715386050495459051066708809734167854796275180506333155386451480315045063827788054664779535413145376429689037884211621667717144567947519317714428348457772844208955117431663064989999648374904435279,
  678921196268862579686777127021485219141423770653021412680756742130554595881115295355626084159154407354381466812338525912888335050113262160790623321551399744477296268538855072187057630817446782443933479559633886009897544,
  813646502243712230972587514477257598602953133437952462026180161032524851701532882413065401989007870809282357451761279551582189673541572081600966976794508277066573560791956962412924419072933877957525058,
  8321323065726320601543863531115754362955298281604385002104589034157213883741474535420828828446936684352912263391615293297817956259884343803551546056805742913613633573570790282668604,
  15127180138469576643349099160570994505723657489146666295162810475046003567556280569027336281409890943054654136696457691076901693198706001994207199727399967788918299967032,
  58362513611723381942762397405720769750230233889608627554763250454711016733401099146794825340510182672768552612858919765865885150092863406696040199413900872244,
  443886453834111597569996642611889613805384555014687610902717049815345423085439619739547307543486638493523554988882834156614802983410422788654,
  44960845037810283302201358130143905556293214616586232321917891194123037853746462250758880584195653652027292749946081738633769,
  4709701649869742826785334600615043598356123690717209082780485670203940217511483670032885770955671969315018276,
  8561680543848869635338772213281678958274171966821463213369645827590963767776825987081819034500640,
  7973686367132579568157691707165612800302144109105191392236990693575668863744312885293597,
  5858139637058764118292005226998550761836026395152,
  6378535071172890275542177169930,
  6057045511582193363729928,
]
def fam8Chunk_2 : List Nat := [
  314885330355330738463960923411837038569336576543377637700827378250397172656617800441564073559725332060974943020148916814221765802513226672391751275972440795016146885147485327602413594638381327410118069592947903098663065029104720398908809117862265692555718165359469368146774967059736785026110550390977490446450560820663039008725379684012117739211702980352204601993916250943765381448282921394130568446043841827246516566180896272221348398101199256434786219603242139161924491306589235141416392483919557785002131990326733336254412513450506202835531492099098296,
  57089409436090903145747432612571598348276904933329977866820388171291413483337473055035323884839650544630605684819820571907944837243059703909905455577407314233770079593514994788621855882341570321445766344680413984262350683057077926078830853003121619711910287039687209805895912858230342129161687382890330538732382048445001702302010368331376,
  42949298101699488329717258765964448506188741831657834778596985215620828922991388552224186843485409982834075938549358615808694980189685225594782150599472580572312251121683778873603734190549970360154857048123970840521754354882567723676103680147299685846069633721767265144274547516151516072593849489931876,
  35526826712486371609270869462394033476934027712289323714578171363857389597934186407935952966696663790143322135543348009768107300431380994114544437698060110140076348648271974569933873526643469661319679710516324522078312983460080606600349919570775609439501089124759429977513922140,
  137066848454849828941760454325639022373326251373040271039975199532003524705947198482298941175882266333255339145109851498750551298128007351733995011136003192429317870794803575288035677982541895855140010681971903045559212029285422301236978076199998625678562248343160408,
  26727413826028844852573359387291821529423495359001541095815263321334868857307227973234043065016750805656749870605398948671114578632639251185267512260345458540484819703818060162482657362817427781253958061809783620966578482387782199826154592848,
  1164406381007814322586965072122117595562683044180165789981420863612629236870721448280179370190100451105176545124482431256852306317508629407294844541534910830437644796210053168704695452544524845453664818007820220479909448,
  9593832264701765982606452582875429371530354351053737633891865349366938961783858867718016843595390565387559121419109828429287290713061102588903997358402220791841888760976921290068741566417652290699842,
  16632510705255162762780670080653766855343439547413103598513695533435516423818082176608951576800316395263029593935643892500973587037843700366776109178165278301388813754406567770341948,
  15127180138469576643349099160570994505723657489146666295162810475046003567556280569027336281409890943054654136696457691076901693198706001994207199727399967788918291566136,
  515198637059086966628328453506472369338295795899581504884593382750122210918963923312207872782051177548782601954934712251896913866969434919818166546486261723700,
  11933241195079751535072573210430985398768540887069230447611162759785712792801418340942370005686583807168773096713334680320943049626150257198,
  5429916632827029993961146071662883042059761245641839690140833714977492908835848921865171798667324476750782260105981135598652970,
  4709701649869742826823131166681347850322460881340930696804584422505789031053180419100814307770379603862893092,
  8561680543848869692771736915801476036015996226129641752313040817364452958047571344569003121065504,
  7973686367132579621646308261716250363752242388324478410475925372321580497592288390331933,
  24850523912064720883610132778059285499186697485840,
  73586920605093428435062155644426,
  6073589954333391235059208,
]
def fam8Chunk_3 : List Nat := [
  260467040447284959802555102242272062199338468417211395296288908241660760304038632872626431108293471027911241095596698880366003463652019236713081726992184746170534805938734828435647772151689123117877590907362031745664911199579878240844012707259628679170492638936774054756019100763855928727689819351821135199396545674116925392952540913550493854934570839028543691913101953256307432869862274883250718294269462383958255887138266939485608939601028877029853130194967847147749508810279401225266039993436601869900074805788299310251086188208,
  1596459401682499103524683365419322860253981556907408025920751958095392901138306402683222159639111708766282450562745550750677392682826169428793152140959444884243894494848668548585715836350231003581604292664872645455474387087797626676502865494859444558710088449678751308310175181823442381961280100308049946900834557544139274318436570542116464,
  21487734104247981280108729617714127970347938112623018852332438616671874223424227730042026548887887297345695538563509317983097578575898486706610892367882169553277457187085969989613492144993853503234906332671272546864287127302653681492328832933163355201097132757576935518476839440745898252777955220522596,
  1162281961513176967665071450094673058594538329424691399300250358543544083260899364428936907377994990593681720968300343781805851348248848346117646828379936716536460930155493110439081053360528793521674959306597649306110378251772262361276518444875251932004419740577065371798356959542877,
  32311460665811293082943729552784164731687294726988806100578741610531678450510468253865795274302093994395656532600103682638944955024061447877819878138812864786203837511879446468219270774033143919432331389038717681141430435020520916868654411952288776098437367281487448,
  26727413826028844783170392033963903573669409063958168361795239188965810346595302617260305241153749953297962329237643224398592107790179490521120068785297230570804372695338346647352753829645065181166444375259299528855586484198695670440264732240,
  22108398540572800995748143440195759932618473933024485165318356630858528532229263924286733671837524076244468961991107744806080956964173255814455903665083073190793768940906351394677181648460152992084402801764367404646984,
  19175978982291509183023198957470475308893219049144551786694157129900985541930027757701612395276178497092730886291752693425914627020586372642025564395235169536076222667599380491330418874371099608485442,
  8321322536054269057211938906597989152346036335841984901352865526344339823138149425200826449677187603236699284960193459639250207370155463315336801301781593058501903217010802669127228,
  15127180138469576607341802473524531413076959719343402200464844003383674386730722960838418963794336329840128102986105623999199407535779823909739217692862282990027667060280,
  58362513611723381939785265991005963926540203572499360982050735441335761958488115290950926816397704778824474069136126194089801294353404740122145033338132378164,
  11933241195079751535072573210167955493163925274210200826712812945405072720701164696126255830471233817768419781268946049816356756991201263150,
  11380425639228583846163626516953526603050354718380312008233125794861958777730889611353567697744574996583047008457337451243879795789356,
  5178371727387593753864553615229450344820575970423399079974901487118938081913823460301597867773257488227294894595193701928,
  38083317083420328834169223492916344899862046734579016293257626636588783407328255893704892661312063014434,
  7786803092902909766544012911372058048235459834272269001197423509062908968058578026012,
  23407577266571246815784689522697234028124625840656,
  5081126176978045214011757794826,
  6066497171094055154630152,
]
def fam8Chunk_4 : List Nat := [
  195953622157557591478573242616019727677464962747762547437603963781154860865471617621002126346707664709931649227781348626312818385326431556107087388729611812170239881956306290925232465694734250907275385306479829923803869406437063916917953784222964334071507154665238729466357098508352414072350912012457687726471674829599629968623551241335211974376535738400196060813427932436716944737823398372438155500203504783431109082303549018723741684381750345690705711194427997528887090965073185918674953832100,
  228114190708844862903534909794426983087356816717805278132844085401909609594761493064706203509495393028044038770431915348765210290480420272619433623375084776957512932741620047154252368049012429084490698269718704844272125263323336661067023701662454635238019521686841172301371374343037585179941132396794462237123861065918463678357078781477488,
  21487734104247981280108729617714127970347938112623018852332438616671874223424823433230412669075295408405519266708250278619658064337217842683921070045057642534609467655809349904037096711719018899874067742198537627593085283025001605609608277412032773965999342870388798362087368640966722133483925197031012,
  37252577846872109596562811217399286047109575039904417662174150523412787346732713286520310593706014611069722648529968970603170783126871583539818702913886534163663743228811818043837201388422524331731739510234863658519532893434377622138039941065779503427265754843775368674727751324644958,
  129108056524098327325415955896378792192606931920020288953732744367386305541413071111268561561291289614371684021555341560535548766481246026487886046480543970142612630731729534554912258978688931149497807627121292314985386813036172138419508732763127472718973809462349400,
  26727413826028844852573359387291821529423495359001541095815263321334868857307227973234043065016750805656749870605398948671114578632639251185267512524444298491634848280306973212831307456840411029944494341702368126221644872584602281971794579024,
  88339317060146809481878682365108451111203130000658564517542394227270409841863699670764730523833871407423644461503350152891489348799385713942432091924839285063794786899662172998176035667499422949520503690354809023291976,
  9824084239054608366189007444864439676447082855479027337105270117751745496866671480543249247841679938956860540333168464311590185690174569051037693295003874090846094091240367401030392056420502920605045315,
  18287638647357472598240580107070413850179321904404105114430881469132009883585517538682343927987938366539164434053576105667900441777508051456974001604873481952343076867649388148196939759989931584,
  546345335520331000660499428658162605566861022393759231692448120442686726900221018576852870535800518687988459245902490208543998765378279261582039851122742560800366134558257226298,
  14772636853974195905607228978051300208082968475921291211391449222054369743565508176158321415335644191913534025584266896549313254759325398126211068257633022411963962935,
  5970256123353261805045845356567137485345925428971604515804335610624750151660320223121088507229507335384960414005714046231194287067627521582,
  50621411239636251510088779442485122815746164982140131871197190778520068944119730136241874517488276458102590961179612034507038468591037985326,
  276033052111526188197141977184933151070349250380953135925568888511484120627195131351105643919723808084221637751225894,
  36732935970298047686364582401066135257784973322684920844546041761632782004525372125561378445046841830214179,
  7786803092902909734528995807778918750295062606548038468981436224194989124750305551900,
  18556311389911768004947271143023447782445404687,
  84448410871804306533400649384594955,
  6083045073734567241715208,
]
def fam8Chunk_5 : List Nat := [
  169962674279702094347423226762451851376737716766825328842742431759215419043646721748575740055059192775912236892882560527491719051386909853719528268884863317260019022336514353498868102275627594505739602699980865883854000965483849597233569091736383045164264986788541627915338714368515571672939248780963422850341222460753244302082327820352235558709574836088750943249501532337259464558991798043972822702139727138702338685459814149705652154155862769379769318021628813874125899566750,
  57089409436090903158101085768535375270186466865903990406043710893232362961194624749337994949731313843713641104871390325389657569925061566214064196235686478267558267423904879760212928450102579605860528805696066134440350262247501891773300859957757524364397612782413699131726175077728348761461946227922756645051433180397553211545962904413808,
  42949298740924346050891231987327246815755219848156007621688976846965534189178299103694136560912838366708105008647650078570670375737760123541214025046365187345951761747338133957429757104038826463290326281860410634616244121673107928224605050119274725432894703815498786586815883456238434745533585708551780,
  18637638398093220732010292022118511040682015558389225987552836813217730028831658789825524381552581972146967247833934682723138534360894494105506866712416451267087359199271968458451680400170937750228122247313374181214358668275361369432720500141232766996813227455648240394554419965855326,
  32311460665811293082943729552784164731687294726988806100578741610531678943240721126533713334652968735405693609525690899106392873111664969836399422513738031628676874363551615122443138222111113231672169704622644568862656849147565725492531881260228792789304880281947736,
  118886539896391672976774569195515058673936558951913936693852991990863473000079840986658742094310193010032374807677237867724689482662209268744279101789027354245442943887835157810965431985899217246324254769637442746015710971202352331099286707778881106,
  96035782124811745715562173708172714482916251178703352821211692818463708907868539258641578989657059774013115401481243129428960359654065009741048760458463336301663034576146432138757879920272039566394987744453157180104621641,
  10548529507521886265000842989158301222672301965479433170450705279217806708456250865098671514658559347886639635758546011638502019293937568465687352643378318757829676211455072880103419172716040429564953877398160966,
  18287638647357472598240580107070413850179321904404105114430881469132373757683377842131901001546578496194439920411501358392876302409854487663200012303740864833117324077276987384031758867157238336,
  63380351659974061033644428489934861708861235191166281591805179971059982551425865549479542747424178818548896331316661919462278591743485633191525967099556143357879666473381662266,
  14426403177709175651608576780937168052863854407370991430129454781693262581557344974259576102472274226846203161857646101497495134722341190201751241467586031190543926,
  373460872854139056549216925069520453454589358109665687071198505651012866549459411246981579511246914188941317132661593982037293810251670860216058412795442,
  46039905318717730101454190725267359289644251767384301897643920582781990762236377344777093719528701668693282178819630412825508394,
  5178371727387593753849242860047061437581749916918075339503703731333776610445042910010700705474139590121451365675271456296,
  8977572737946872340343763292543577619818372643431243222852667011141873227864498182492311617655077342754,
  7786803092902909786763972911832275745851799207348123447730395871407793454679969131036,
  5586757230635306632064855916600416216813070,
  82483589447169964377431860304504948236,
  6073589954333391243460104,
]
def fam8Chunk_6 : List Nat := [
  169962674279702095487556898260521305471386345296090419472870258600189596692141239681012412138413684672854966432836561023795427490673990249814205852441383421028342517487899220973089386633022260630000503208261339236660016131398772255881154586677501659321188000587967547088800062579057111411555147456205411776094926174881943092655166706981238560097239851419738686025882841106471604887999946639186881922793014108423898017701134620455653083162726211262500647704368359640601610686110,
  57089409436090903145747432612571598348276904933329977866820388171291413483337473055035323884839650544630605684819820571907944837243059705632068446764255062445339542537252310155083407857242085902257241398653389905490504552427752874205716475580908473040660072143658554465211450916042551416946239977030264306007083100052827412319623355305584,
  42949298101699488617827228443016837713436296897545109421469561574797486733794254413754460033164519859442004575782168529052065554098228484620148669006698547307823178301541458420307341352542929547168652389408245212863495022999530472276016463474108496375415256296011170231547220778648506145676891165560420,
  148851454784629289462789002360862080233459271351891796148775132966619818512586057231366540669236210520481037271556492900683211572150589234411727639060547496536753983959794000313190905474481498778173620498748253267035915631732334623750715675411566318803331144799279871519425310431920734,
  32311460665811293159854848474873344899076595435181594461041741641481414491489546788452645766257664412028065433197488063316148647849632317167067135792083614096320891180705443723426994531086418508541584638098364992387663079564360448674050270903758844909412453918445144,
  26727413826028844852573359387291821529423495359001541095815263321334868857307227973234043065016750805656749870605401621980022413295139868005380634292977349866032697744707084740703569664232490343236216810858684590433587303978206408964544925264,
  782742847111777508639860673640889505885256074627302840807406324543864451390906505232169512304311408453946496527085972538142186168566423131601056868751530938546522671280624613482819192115705123117625590672986045512308875690494018132458062,
  9593832309256850139073202764918120833447261820714172274991083421429365894393967922488812633420735088273579176852536568770838642542485966678854813168267340340498061801105992949656311067349615552512578,
  19175978982291509187172714526351466276919069686907469746600625313102367792477256847992721315108160131509696613895058547699606470985143129164672551328532423220573457612558788326318537165301436377579074,
  15490232461792846445918005732889120166990806752607643853276000259464882572012260311898541018925400401756291177457772158975180193316638539683572958917490977781788331069869625,
  14426403177709175604806588510454587517499278979722233362267229008192363468032719239679417370057079699775194217682268723112619537715629783164903859427057631390338614,
  12512910319371945545640258526425074099199856108330235542071214547041069533181944472405284833692204471700338540563866373132235935648557125486002736,
  5693679927209150128324131443917847658202048697514456812710368048598082999423306361810089931750518724560781442558765610587591368771116,
  10350436668751118764989451453306796962490574998425491794328164745291283454267632865951155245955608974924491339284400311848,
  8977572737946872326744988412314049795351298144281782610422289743312022423760353086032006346565950128674,
  221638938661066501158644617418134984151565482608653590325616269508764808689922295737884,
  5586757313784374349873669658229654273658382,
  77161478860487532208421226406937117196,
  6083045073734567250116104,
]
def fam8Chunk_7 : List Nat := [
  154580151756546998046866882087234721896385567153328517369646489704053147697414514488217840518916092073388924284531398467504419055000839588395362485133082505468419991728776042647635479591404639082508758208723657701768707512031989037346819359360662797211826680654465687051796535746234583671795574405471567081695200845817419102021042738851502624965676353638069775651370638416335549584469027017175435211162823927820386098984744977642653776931092775910505931224158047898,
  57089409436090903145747432612571598348276904933329977866820388171291413483337473055035323884839650544630605684819820571907944837243059705632068446764255062449436376517865989892928087394838409967654041212978589036868445220040983146548385431509670363792503884849013667525004478436976173908964860116221716508461430813211348227644325587062384,
  22531523605641619129974738650069730563223431586804721130015124748668472697525028131891412409602668936476420902396937100618756638222884031404004819248193387421582668030541230085968108835827147966871392873599014752617420976318339438838469922177118483227095613691172115080863842076246865295822565835957933720166,
  19084942934449575174972466425908811938344873143336916457313471261280820955605024490055409451278641423511427132658764017605462289718596496190281239444085222252822085415211458478451467491218783750236680891793128234102175474333073062251346243688553974639221657911785956044051622767714164319,
  16165574432969541326176309002755478858193528835836130976955882772743460345073032050778403187270446001695477146467350936714690234607743334605640770199747348834279308376576282982342614304868008512244990727188325532008015419361202139259848064825756104115383191899997784,
  28025725097155703919270091796965930648823862519748123493687060188462176542401666166893126551819760429629928874264687886827772281489441581411918464230815385263824434355752477221248730041605428488914039734836524428200464393027391131302860092649508434,
  24308441266865743139145124029975542297891929917737655590368493956782190834792005525475762955245120244089989555044106759134510662477569381781903335834840609651686792803114528904904023077231190579511686635580561572399427455327143500,
  89440291863690824658890590833213397549897586560183165555035107133311893003736471209576572661227157913402545905653544551586708216719255501702731365904754988922809435769763227636319305496503416515533682979087844934,
  544142797670150829837782804754175898403586458721417329798332320813469848813566380474709884374984503919711787501515261702405957110116970200518923099205209763994971956503130848625768284733,
  8321322536054269057236542341586905382895135342274773017536276413816303635956732362346084217052656702187420881553534816896930025479180789390768912817559823429224814839261274283443772,
  59763213938404742999612925273320487516731234426025266563796820487396890116995277638451894365794618933199515485502758521189205990883264145387082562134861318761013,
  53080396912012822058024808867729743518480766149033489790641502011213844024157079333175014024740873616801753357153797402010309944793604615489733168,
  48276339759479762558862429493937946534498010941236761746623871669011208745502771610676985822672426725200046615109081707693670916951596,
  5178372032954244607888361045515902559337388272897567453518708910920613201938485071053668783824276425123722460581282726440,
  8977572737946872386967816808223448535941509258810115230073399088108748624937690170001029122805968421410,
  3804466695001229438007737141379615378943030374295426772351873257338639983374343707,
  19924687638515836976696923940932561696691683993474565650,
  3722903022000846850200962569,
  75018387585414573817689608,
]
def fam8Chunk_8 : List Nat := [
  147419120556399343535296327674135896583924834397629277581831445411732814500250353325097885626712886880291866573840521304611605696678962314982759938366968636959476463059211771628985862342266692240246542175983102514046390068084706342074221953735983655177904778151002585460468803163752158805652212529632155496306610914056223966618578661777022004094768859106740561554643750303394841116641488448248806363496043368537576410972465644958171880879796221885983417699992,
  59862584588858454856955259899159876309642803867371414871679055347100065184704074146156719777869621409486581986565628176008945165656978573892851803634275516358684356155541878373176739477315477467045289156834376973539611301566483397823133359098726683027085186982117630105845926937229829754088721257790089915155134284251389669107230052167650905714,
  1259384408759851140100547512250955545208084791565835385050686761178453290764883200085266781224948971034692002393825540022891024492218246527657186753403086926449768601536012838818918638348083119821071618783817279037327559549325255791501880298961055348191428631196111011848170060657048010952339689564388249650790,
  1218740970075641052046369960854471897088826623314825208712659319960155280649380811955436946590788475256760404246056501281350852383341384403378657640715320522478936056298726343464877366539823901271685165280876791176949302268323352819554517832713428457377577265666466386292335807493096620639,
  129108056524098327325415955895619446661004632019482080963735462642207588960194649909679742602986773324509129210916913520111614133981268003763711835780783867162539283976965882424047447259423461221597524481141968561515093487368435663527254614016955001993970984084422232,
  28025725097155703919270091797583667582679284023175066404770073888172870985868588161290345026591581247569161784920927645042844448337412420698309337917199703360421092723301689560595621584773692574181627103843997027251523596757563091532612722796531282,
  1037484000740890854334633271605080868744708526660243682151982580857360388477541633058451422620561702757612916460129398365189314771112880069396150083824891793009370071851544754455382299368762257098111208477747381578708976336604497484,
  801966303982437895345182128853471457282252089742855977860550356383032069690735705716176108023438590502375696938362588570636390392295685397680344094249805558937212246916605400853371614455250837143701944426054213,
  570575078209776076547982942277914746844439074540268898010616111629304960189534180972649391718069767330303244095809951790226445902606545673313448471094980534810263281965121723728583571362525759,
  15861998276953852427273435669568793158858718440449813459886260541377560066049654175385428978729549784911183923659938709736798846280902576796318158319630888272656437936351350330,
  14426403392420845582158504539228300162775411481970707845799789121317699087785198731021800066382229292604446458117253050419821053111175003138048994805677364886520374,
  49998281583713196011527094045083298035346901447915620802816671912118946688755912960489128074216732170528627090616801361183252214318677672817869360,
  323925671749432251199735913427882721139947559433532118271929869979090856881592131553776624571789277300491159049781534977739581642769964,
  5178371727387593753849242860047061437581749916918075339503703731333776610445042910010700705474139590121451365675278806568,
  4491521501416914774726039091760013437578640824643068978123268530374325781872921389675917100504499367458,
  3715299506837138123054430802128530643499053099897877707374876227869765608763930,
  19924687638515836976696923940932462418501449364407322130,
  73586920605170757587021920734730,
  78648711435314637200526856,
]
def fam8Chunk_9 : List Nat := [
  147419120556399343503396108318220480054703697721695869595240445698564546006725078498607555210126109016013818129338259077949672564746528877640069135286619269056385749060329058223495965070529114978193536003699508561972690399621391217040418225182006487991452186172522333564099403665609074751269406433042820090242593413115586427675855836865607379767215975034083981687690507141407670383690905293739544981238020067489511865825534308869024395516692204941934421085848,
  59862584588858454856955259899159876309642803867371410301598042748658595776225984127431960545479903965142479253159411363322967806832794507895712450431704927380291047961969106144018375215266469607807833650316144159370834311841775439720011619587588822437848416037939273708702053261776368455641774553534591999257850480077597914042511697436880143986,
  191043303909826055815060006703088816627993643482398054122857451863141080819974904468588319218346913197402712596952123897340572577674070079990845277189709829816564140367494134183268136103343456837994520775011175327574896520921103211250085904618898600613597352414200815844000055688376673724959645717939403884134,
  1313910052218219168065445960736065532937227276221026454092228718956375482707643606828972064631378033455986448569523102000820661160424628136096796009632401497362909976632185460405846923452697435307957518096260363859878711819539260979381107999927881198584809194472230658828926640291943812703,
  32311460665811293082943729552784164731687294726988806100578741610531678450510468253865795274302093994395656532600103682638944955024061447877819878138811420473432377184250244052897107525005008936545399102607920143812509491703624794663695291891801812007584186016744024,
  14021400735761362546326434099546646998524957281392443692248276864945094418181326484738469158727652063032960335109069753156084607478442423039409183201264303894537303561832738686074963546189074246557616420923088613458597196737515347613917024734778962,
  12161626511201855658545740572176758485951519909355323401665515058434092535839766013906308464674556475475251795463079325236028576888556783031704116635517435786450927769466358155955937535171193919830959162410909811579988831952187980,
  10301298347189342056374112169073050179114468841832617783608176492900468188372268971994242080234816465134861304783915697686708218834309792472156018288526779739053853214728749338643101300727725004716902406938181,
  8725539099565641230960864622371830898774649436661112391636118576893844401376724695972299210351014671846538897602239178127008023469234209594142378167860443803867679347376271699824479307326,
  16632510457709461184608255342013671183762215667795081188774341066272901294232997174773985721786079982315799932755744454994264243946773716195698872864237734403243294524558892963204668,
  450104372693113563751071937431031115971471484849044963732998453547494196132540980170444160034340821444312233457388783659530128424080976407237919182739518253973045,
  12512910133139258380780659993326677358271868582713098491513271692560502247518100844038075774060816822805912936506334381567133733548661836665710128,
  48276339759479762558862429493937946534498010941236761746623871669011208745502771610676985822672426725200046615109081707693670925352492,
  289441633650895684315006345868668463816742535567458315456289322839817973272224708697110425746593755070504972511660917919272,
  255532298640581456450159990078244765141911182855840179560251381889557552904853090752714365581879053834786,
  7426074227138324273062797090701453325149540572187362999050653702140452963728922,
  26057662961617176765252378587886293239765173993849504274,
  20302836900031081074171389266442,
  68533160356032436328967,
  5656471433428485,
]
def fam8Chunk_10 : List Nat := [
  137294754904135450258288633374702632478162364775031683589555738213066520175640544387146416315926340423537248866016286497888781656275064570494060530594195489824177463595130535050757196797550762983219265941250611619998412578945412502661736891774466715745117688712219087001028846637913095533167390556114558214547665243144693251397326436699933726123735285395834577910313855057030609234879636479299091716518644306333280974836586330895334850546617251766933,
  59862584588858454856955259899159876309642803867371414871679055347100065184704074146156719777869621409486581986565628176008945165656978573892851803634275516362980197943597848217966962168130080570242803918940236977923366815049693943875119802230684111384090564733448073137631460563020323892279637888862906099795904391924298791557145019534269222514,
  22531523605641619129974738650069730563223431586804721130015124748668472697525028131891412409602668936476420902396937100618756638222884031404004819248193387421582668030541230085968108471953050106567943316525456112487765700831981513585744946316486136790889387680473247697983067829037237696586731016850766413414,
  1199549922843469223736677146167987266619318897691715087954882951502446040965130764239747908336796665363345854437103447351686338819407650258508936222884392713950902185672937682761407137194792015244862125902517172429163780427219107130532187254956180180460084919979512594128541074577398737929824,
  32311460665811293082943729552784164731687294726988806100578741610531678450510468253865795274302093994395656532600103682638944955024061447877819878138811420473432377184250513383863816199805039429372610802047596969650169576248686957673491817372455286904394541995920984,
  29387102719475139392852555776095347696021130465507408340516402824176915230125369502616127067200957112259632299260969365618317755228624979959896659376247818760725496163334808294263938160486307681115425056552194552012672447923866274209820016479580430798420,
  103117635867961959390917601518271221811997925511748117938559892196481145683720100179869025672604560966729023111740882752850087749532746016071453714516884729953192517149491139467969796634911784159683207768079128365185518770382177868,
  657828277660784422469485727667686623336605067563688321259822906370884968415500021059214324136171162199733363820438446558687490025212481209145606434377475589859985444007675219688600514401572840296007550755684933,
  17440451285703155997529702885709895618982399348013720207269109622223156422896845730257011930433617967362361393389779281121053488987540769413311381115147708219239549082952487659609313513022,
  16632510457709461296181489257897204743293806954538108688603535000887493808724578687994827872804057307044861143489902235565269179471426059015896953841245133607935596487952126952083004,
  13758090188702750782782162199453914182185439090463860857264735028155494966359234021424552762380125541391651685008007772767010188397603146490442956125254979124,
  717809208068459547455390197267535026309269206749153325386452522757722751541066150341974775807019579695640169489646355100660534161972783538612148734416400947,
  43366596410883067473924270787934228221910134277932245830067842153158127583390598625425894971898512784386758761084186345940345386,
  10350436822799187071870105981307394296995119740171049968142892201508718085651970052098154803024869340777995831767480349224,
  38083317083420328834169223492916344899862046734579016293257626636588783407328255893704892661312070364706,
  7252025504506109064951551064264083326082173580557358452302798171586272277017,
  6441092648081587588670064084024276930939294280263569597546004,
  3731373774960087803317192201,
  76805382261049450391047,
  3409075040211461,
]
def fam8Chunk_11 : List Nat := [
  134076909086069775642859993529983039529455434350616868269610606304723088478009002041587428629735876512135796417490917852356355044808753795420842016420130834487900867785294083786452239978279243959506430191868282918360010489728152549623020204663667726772687757204515808260990004503791235589443218134000168207364847923115062816110129531315565257512877345039450572840568631024599013480851035942043908196408164226238371296169383611330473063464715683476,
  2111372049643772897555745379528727288856738360634108511952691644822339275948025822233947631994057816096344931330689271963721774675511905524936958275692603471783403119898429186366436974370890505745371473476535603299094961100381916155640588173333283158709947687601249754166059631076554862287932837460392506477381200686453956664425460170788333151063667,
  45035603206287642859983035754502451698647612976508379360403022091950028655987126106090433059920615460156356616674828317351690766830581313768612118564856583695818860347815482699309986867431295605679822558427075714223639912489149170031145246008233292244166089414208098567057216355587031619543082740696232232550,
  1485781661376881525340754884066488331603270818745945547213443072003177241456648368501798360939606359893803151797998774975802894328834183334585468038805017088550212213523567609998484620134635221816593226619531716468131696980046352195338032914742726866600673729473138246088872360355574071903,
  1082459428825580484853192651732520254882553899124908632878447285428218621072265658927091311084101899148599916108232311701221253115915552104001535874213964414351117732148145428063725651792580518836648520136446897034820315635815426719860814792818207459193027078529129158355546,
  28025724680042022086841724671784970793102054402429888774795812668073727743614445684760260104979023212159442474414265335129006242097596581834292285544820953513197971892081899669436780158608860342104832341283095636050787700975870892806166499581496914,
  108126678147884079645984726537017191726755571176427317376490813718029846373245715266445683496420060426378538208312911252244943313304186281078482758509641857979041008560810530633953687193482296652171704527944971843664692488809056300970574,
  19175979673426532334049502026420780002120771423071532160452973958423739496193743490042413541536054143039955052871375293563311355929740218198084586539760719906939056438025438983482849752218831434753602,
  588870268752926684796882995082717790429602056992611756776990988614945730130891071159674330647670204836441910586519147685007360146670614201711207413805250266284216597907331142309915488293337369789884994,
  15127180138469576607341802473524531413076959719343402200464844003383674386730722960838418963794336329840128102986105624000642354181273297977564660949317205987512497999416,
  64170262342324932516526448833568243042607345414732781974311068089764082176221816751599943183237964424838861631868008820808180183485670321857187857417984862638947520480824,
  11933241195079751535072573210167955493163925274210200826712812945405072720701164696126255830471233817768419781268946049816356756991192862254,
  50621411239636251504921730869035476225357786320718278685227872859205097221524314244437231087437509171296838147310063745508489729835350900270,
  9870945761489092895383935910301634720277775998216189583570058104764685954483644825192023487224971446218932660211238,
  261665073807955411404963829840122639505317051244380343869697415054906934174569564930779510355844151126997539,
  206417346988866572416056522557637639484894911394131919672355306808617719160345,
  25736903382660244256701280787839608284276124722799615339937300,
  3722903022000846850208312841,
  4732167625337296607751,
  5665277199572485,
]
def fam8Chunk_12 : List Nat := [
  510917559256280198177839162985382211123914176065870090625546520715028291589350880336197605314091520456094867567497116733783623280376227845202465754311996728149563861008097336632624049745633112351804700743875294912258172489235626677909505794406739335737207718985430542191103393161912500062108149904657954886104910393139407568875103831441561803333849127380378318654063163871114864939548648460193962783773856589042182078998294297510973730197138,
  62770469497846843160086718604021466461260012708032848720485737139640797951116259251885030265318721006346628738196357845945161667418590451737414100939035350491139795573512474660060952593045262951520301206494896598174508504292377843595402605883111637308555416978899848053831465979924546966582797162742689384424010379351412215459048131317388171319185012,
  22531522276095931218771291267624209450635559554381794616103339154915327185701283016256548030526665310701560045044770346613444526552801331596871223075544413821497462947405858067828959818026271494283711151401665695446405932251934563101413936483106942638402650441178383731654887597505085443800434699976916862566,
  39062159068361769293757996313631190519552096672481282618676032700812444485554615562805120358709075194424019229963819794024549897019559840676864011012186951649844213295884011216965080265279274665528070617994497143476037579231979597985928195105750739812714495479031255980768487485773878136416,
  1288710164083149635941244196742854210074930384638836010369747242523799335298669330609511140521913873010532949716851528420942253554850271657522427954174947917686925626740465306364975661113296564513023787830757919670974107912610154450092456962110038359327930769405600458329,
  117423093364867170135235897665206218026473499794048694606076844722526938276309601778557173568503252067338625430163041091974822970196047222742862267206507684618106966828406219492029161019499087062563774779817576973559577365216793889774168055831020995363412,
  746481749641206272735462831154717927823310923220923271949201893371452762022882946648186056489578500695130249088080006764278255691737296894867693387530443799376057369766659682568092737571064549962245696294850181610232226209603782220,
  20107471337335301537448816307183515102786690416018686997011497288311628410364634749949529224872202964650404879008131269024809514136786736296669348438733282149088493391055745804463780099096161460276670611012,
  18287638647357472594283293683500743206876009987968971049017102365399346868448283918096172709728411194889765631000282948900141360302530644075418056864962739503338168929434834413680372161315524160,
  15861998040875874695404296247495337661516395252032357395910588327666718465291535273446843912243037434327802173825492358805518459779836179155554655893648718195197932496957214266,
  14426403177709175651608576780937168052863854407370991430129452570383962655415813387759539342540821275808719899853610696871726900741693534709641916844510411442097718,
  49998281583713196011527094045084742348118361698991047850733417808109503722526097459558995530283217838943551988473405509265634992209501941784383024,
  11380425639228583846161435327940926932114163291043501327143824348245346825410288182203645711599906737488530251229605370130129224732204,
  294608682224345330905394724530090317002711853486773287178884738731622616689121961247938052296604110438381605681118520029736,
  8977572737946872340343763292543577619818372643431243222852667011141873227864498182492311617655085743650,
  3543185717427385447519635828285134795420061455145666098485365333857142296,
  6441092648081587588670064084024276930939294280263569589145108,
  73586920605170757587021929135626,
  197330754493288668990983,
  5508850801156,
]
def fam8Chunk_13 : List Nat := [
  124868852166523947979193174773811399498447249038719449443379981727081433383756319099652980109430734545118917168575262513343575452276276233997980147991451280645933810421539548585612550357616733721929071649786348378621051544070385908356886547676909460474446189780268639569161463998063686744734269444303015678218241801332536169444909971295182649376714655190893906556559004554936242522051076946402887787900612241119116291045097135126854893201,
  64276960765795167395928799850517981656330253013025632182690272535774654182043584033183841751999627038876918093169544120020730154001924437925124688306048436155098497599946590667527640008987285846272900598015021003630442080126561148938883989994850558609049170493178207213348876759111558659138080819834129230532339307252916098896022090072222281848929779317,
  45035603206287642674821604327779937556825366154872445760802112369450915564369599129553634671072638035317696926934871912631834997802330415712974444003092880395467874631129080080950083915777085453347159662326470432148054942155646684963569039159505921484224279887575516805933731452316600989975872730490427412070,
  1657427197089159968423891654463639315535490632700712548998649136682750314426286248511784592680928306305151756837173731845397219809330649933311597415804066929879001502228011492316431552653460526146970333250537637711888855391418411164435184427159888606363923496636496583912960160250732344247904,
  1057089285962480942239445948957539311408744042114168586795358677175994747140884432545987608480568260887304605574445616895723879996011281351563999877162074623389763410300923269593482081828691912926414570445748922885566714488101002656114076946111530721868190506376102693465,
  117423093364867170135235897665202825996426881302863621802431975736560367248895870506026525339809145930814909464770017472245912362478329799320622142362605336432458282540104268992555471404059376504512467687433033456856289793986764778124615098098277103439444,
  103117635867961959206766608098070990018166711208777721260937466512119492520641281140750755610188309827416591555005293712897895318783914866557693544778801913605314805935684373451488010742725742254934153605429896611681150378677634636,
  20107471636599691575035542322540862165039262758297445797349475022840069736539194401220380448294103925406264789927599348833572853340208430887549912275418285965187430796286575103918157318500006490525477637700,
  712289164523871938557048836363235950559282452004033794655191475071937707577816661444970332460469988779983638361381704636198355722150386346740752769201959146039026868383641578266970752557841587776,
  15861998040875874801808823831460194342893416361368282974818739891897248741105192567752255657538529034704464412534500017971697644341985137737886765885727880797926530356305989178,
  14426403177709175629756188070582845886307400407560960407782284462579553715196684855479219470219538774770446410753258859409032502098704007180963031618056191469074998,
  53080396912012822063442851992683280141643850692312570916972465517777459813149290147339959814048967010763400050971254434027754036598160336235791920,
  423323110422240827150341646778001416974434428229034052756039666953416274152221317042872722190367353909991793621905168682946393179948588,
  385010126067064290646468768298292540725410097574271324225300911124046500983441835199185081537841464441946112512510052222504,
  8767160876901242519866956340374587519353879534600823459817058971917020487836852550179059203004020257,
  7786803092902909734528995807778918751738009252041512536806879480649912122235136511516,
  19924687638515836976696923940932561696691683993481915922,
  3739844530225171765647115785,
  4732167655046681202183,
  5517447035396,
]
def fam8Chunk_14 : List Nat := [
  121942238443871042974818077727452259025868256727888197949470742074231390443016931196191508223628189241764660190229721401547491051558095499432802872177203365462174297273873254288481943428962665256937048400802040927360352474945558959999309176666822574674520528816978319076078904371761835290029611326353779572538678765375509041541460968604763426474818044302467153548775976578801605058716614562307977759054192487091517028285487290690571920,
  65819607824174251427673883430895294534660116171222035312235519937005825021888832319749529856497173034656960273084548946698906597744822383854279815001619739882976332646553094779180798013972732911751529596451030416229659331377023539560323645242876004429795253141681090238606725763136942483460819968420944560006123349516110475892020156000530116167724693055094,
  45035603206287642976926803891864823613858780248060574508727958883918777086367278328037779959994711838603070209827637113981146911605721247730314463552138485212267357993026037658852614899913173368000719181247751493501582805289323646719281369919816057315802437105065595923782237913690564400248706861224397114982,
  1111842096740869232013496696521505077596763890890057054252820899860261921853546515411052586723254408658032073769140708674525233711514090080888200248755977692012891094182573021000055225032277091741630286051085611070044491290986995423292473330259594482570916146508727556773707648280869447140960,
  16553548219360810318088443457645651904536890305043451463956350906279170056036750497248811443282562063789925973312364990188509733429009669339467334459480056690031527343968845706369266722855933911006238300293139452066519991584339780737686954879466356121814291735000074841,
  836457026384191400514872792988638340963082653713705214365122548349046771858694313969543295532572503643071647746570374862826110203660903922939840065362747780753583611603767248952595842157530073190671661178912940158302668884477282567325514930395117267191380,
  23738712174673577284321410185522990525285087811903342732313915882733529061115187966823798900610390919965804159353428136556134404311380011379360444161360384253209308441504715044466680106063396158324535089282750947248509634226763,
  10548529507521886265085497649277682182977350288304137401808251039316427270647677170561155577418463165601015224754378433003773413927578447006359986383714485112156097690200953553119696203657635058390448052493852230,
  17440451285703156042817252182012535167107615617215573018394189778410323340760979328373356847798448760880767059737828089873750243672567395278951297051675934575255488125639820980576160072254,
  16632510457709461252991916830074820677859893433776448267358960894022296276818255737660748336599777947312132892358615960954427951500480075148536011745143827986960876584877621932723772,
  391602108213901715360151686421697479001599490769200807486369044261516467554965951607714956717585244292583330553697763571308737394378456023652131160626466665012,
  13120737255766630995885461333162514037627282870986969963837020378298321004610224386371946997913801322352522849510209089484574259839941831528568898315826,
  11113696913309163912267026687197345768254180694194697613560420410153523758706790112076565465397419238247368281026320578359399695915,
  43907075232236604791787714029906444457076121637203434149713038631944521508858091572923237307688144584908062282770448871976,
  4283448697487749838518921178347779477556645183156259748858115493171188119808970453782906707904032,
  4183055368640380701726338911578071711192504339519021080921654152101209184036516947369945329183,
  5586757313784374349872594096304891987246606,
  5203073205225518299148039982006795,
  229230963288835491892743,
  5523897884164,
]
def fam8Chunk_15 : List Nat := [
  55486702045231222199883555305351949735762868493005566678190320820349683515214254849498890923133618156122727144334648729948712791882009636980497949167909243804181123163634847642512325944694120196167592185732733968914472085518844277005127709134643539288582986200737021708949158054915887888447537228055985645749116818809183919150569920902975365595126444027479816668937939186048483535040199199838943267027209914600989091958412,
  65819607824174251427673883430895294534660116171222035312235519937007277406070718731057747518379150989738071866509104774959795479441356866196646637147427419152193514706760073016079835223065475779517565408514166118099984131418320310331822741083898085861082581184891040131779935185843739763467257679230358794528224131332817956565919361110603084482260886372982,
  188691636002580468002487677973696827353331381519650630413581583538230998171623615530179198028001523657902606551392186508996960748651112252141034500176269253568256731225475656335389291105187234065392063901183285503086737017325099123734239715889162425739768800487549309260880140405178628415133023063861307283999834728,
  39062159068361769293757996313631190519552096672481282618676032700815836515601234136179816624047280231031057177379561465779257544825757531861219086854150482270576122466982164419894873590371077220078932182416056954267571046109045036085538553087704732151449563579469195509790216858579448644192,
  17774237058728428585062305471533309021646514471425271974384235567271490073937113179640806754283696342891422514334699456926042663781992099862854696728568109925707888296685135521025122024080347460742163128837397086249867840231885503409709358127714780531323517836156198273422462556,
  797707582840148354067681115139616337740976957048135008206484363888785144671148599595588012249538901942321441408701300490213499263440040514888610899962840136318272114853256144899823127827735382737221823477015077114519174524343049583100204349619439186,
  24891843857270520909848056765239595969830913698655157191987962670365374065625548015770409294562678360492917484817148819800662361097904417984495503673307176659724309658702966332474878887518086884352650980179827326084728659876957023821,
  20107471337335301533097733870028561117498016057675797534284612506643055815614820786364423857922734133258858343422368648557636678333175211325792196152297186635494600191835144600658648965721857023424924225092,
  520528485446312318834920906696782806986355859916058681310773625085650109243293448524690611461166235028427228347409323955405982298541272414557489892968723650765721192447896514359457681133084345920,
  15861998276953852427273435669568793158858718440449813459886260541377560066049654175385428978729549784911183923659938709736798846280902576796318158319630888272656437936359751226,
  14426403177709175726530542152850279619900371800548130499754497479350219456232655436681175758657017499630878239745015905984198656680732836082722102115192574999970358,
  6260267654208683681053980929401882652910535058721950184083807573524500404657299307902050953964656717132983539394281048625627042034821673228701232,
  48276339759479762563790111010060427489992299062862522002408209589500492996330003868333696858871723611929503403834926638409062042043948,
  289441633650895684315006345868668463816742535567458315456289322839817973272224708697110425746593755070504972511660926320168,
  8561680543848869648307574551147058124369022983008616659977596652262715320153176318534237502933536,
  35467852916028656842344648663807981554290323271024056052097702991765722080439567466922935714335,
  22323205248423811736855210802874474581474830,
  84448410871804396561591952078802443,
  4732167695761929997831,
  5532497265156,
]
def fam8Chunk_16 : List Nat := [
  3643038582586153620402365620839724738774935173849414614400456272837878511752966485863662438552131217463001109082661508322704932514350086429730479793956589104842842789318835900845855706402233211591012361796430640767091954812919460803935648407699593496996241587276162047741856809069894972967555692846847275172848043773265188145739173692617409493304750341397986080219657695394994491627150424936178086221671443809813819018,
  65819607824174251427673883430895294534660116171222035312235519937011540581210720397034697189526545293206310635038299736151913230159613498204681692342950941181290913170602232785029192578620014351070531772700749957238663802382323941213145970901597398860603650560983217515962828888927642882880482983914881687557184576589841049662074990148119690454654817829494,
  1544937722239120947191087137058327261147443695326504543899454793142473250868675646246681396842704294233937160166612570800033066136506358248113843516416688637468820207908502308801941063658254688000997018932156564172855905988449261260509533986124415092736868068788367813043650993831147727629236831334661784548068821058153,
  156082063052247441827733440939543316642879788917081292038498033825606342816653437547437401748785028682723924138059621099826799257945436088745716465131997507871244951477007776793145591696384697343408798539780971320895136570515072056259027165833634928718920726631143326323248007760274514775648,
  35526826712486371701523236255189831826603128022253515717853618026140288280252767038114943961503188786809179476238293041954406113078923187129867775990762910158447682324792496327753447713827532304025821392914028593674776517378152478827644239634350802271940923440029965186906138204,
  29387102282099743351732148289441597534347779797082325295415777547060692533240896217594043029276763571253037789443039730848111401396987513553573105031730764834832543270896198009817104919672857540141527790346304548556156222710179586567309770449533312962132,
  23182336453108016214302400062802459859727701879634369214180859847588645284913679015251307289756151116628495938388093251589462383545787340247874195952598168618501152922615812772407548910437431816218085032888103644371138645578,
  21084211865017701140369489390499068502341599685693457075310021843765748894914126320563363165229929352415157820403756168392759685617012835645636842054010130276447533563006588882416019500506291536537882211928523334,
  584268880086810702385134532892584700768705612329235351562870898308408279234083001315992977119303441746230521954109390633191880604269102769472971234401260067645709600732284645098069577075226592832,
  590026301385989744825590668305775880696548725980303076878677976275976923306314826038733737746653510032530527987916589009669754387681607269433541598933708217708940972897150710330,
  14426403177709175689069559548878222859456023902266885948624462130912470452700691578279610757163715031165560571859635641161438725350903709107627995669164253356507702,
  12219638801893806962240733419883393185429469865549380323669562799998128404307543002811098399373460425266471405308185683825663906310454595259951,
  339660685180332672234014285158555552202041652080575374449107135343195174345472350936132877886988513234639817592010516373091176374235599745582,
  39441689669623035546396086636319051616324747455291047484918487333115756567733449320379031515538879712213633835470374,
  293706807420004701339678403854029393960506641565837722446243940065845131821712014238501205755673322349149731,
  7082056156744247133741749086195393873127122637263045363576951339439718936,
  25736903382660244256701280787839608284276124722799615331536404,
  5081126297503417474828601396746,
  197330754493288677391879,
  183778586325508,
]
def fam8Chunk_17 : List Nat := [
  3299966946007942238079487822362115947890416224382303505651803038512175109208817934797220542995469573118876795678100551800261317314298482409471465438530141453010013829068868190843963197467142378608990218661149651524329419501869871510729296061721361915869413593953787074956927022012985624729714330354815169384888481991979084574333117832892599290946365720448646605134929384746561876348667232364390638572647731367513737,
  65819607824174250986146639621806055015085042278428915603450027854355145354985536467714426495265132204096978533073795856560533734799328273593153917051866859522459540106731737064589691691494564254322332769303005592700977897012529123309237659933233412117453302259519966668063109221341362312024871869890454297800116997379605523951622930560199945119708060746358,
  24773670734061441828807325443228125028590946450917289385600747941374031916023450534427661804967892206084308975747852695145224697684311228685009645192842172902681760975648263668725151677376330156696563201893972818595975730443153257494197357372446078397290680338028931900387534345304981502696331422431300429276366803830378,
  39062159068361769285305283815460550639845866686737290920048898908742181882148207751836700433125426955721809330124722134885223896218177218807260293880873583588722628903935138966923447570478863891661451523467734914563058576680444821992781310813457337159145698785024986364210221908599990390368,
  35526826712486371693835539022493822485417573886240726024015110768907272251588626888257477215234236569560206890059564225234884266881797174216681281796694369027972662791029051641705031946493701372311882030363584743697742313813518374271519912861448482667112535760055638172558691932,
  1246909636529616427944010454783850382424965986049694947316230054435542336055105916796791329362070109753257584084623379898455102797824222206239241734487713031754599577936229799779013837170069529942144162955097596153255003166650153519471000401186886875361876,
  11598230849458556803270092556168325887633819493632625009217753466066448722686544431597050156282955623126270099127845120655087067497784407645897021992227278189024425272941235473824639016134357204290305253475345236218188138058,
  21084211865017701003496053065246858281978487759940112393680169932913613191939117803294123710518186332411438095191527449200321305335392933415052455175374948726712266936570218190454425043045745396405976268064951878,
  511399100840745472765086652343472318356065362514766612522219679587167350702589651055070626903825570236033788429102543843133687929360205011328009546626255122801759359809639078381805216965725062720,
  67287397005865708435016838782042349159154089426058144982860484883220809527316735992532890431608103758678554354167803516069482732584565464941508574272112531174231635746496470586,
  14426403177709175689069559548878222859456023902266885948624462130912470452700691578279610757163715031165560571859637084108084218824971534550884451268342233280024118,
  12219638801893807044211799776817609079160445482708355079108729916610002395388799585372852177119451561486895654590468774396205288627836022396463,
  446863585248826403393686672928998880378097070028062865677630033671189321609552097633491386087209432065299638844649558973903218326928356053550,
  9870945761489092895383935910301634720277775998216189583570058104764685954483644825192023487224971446218932668612134,
  8977572737946872385025147915997720398567036499307090774895940569857398166096480581337922870722236006946,
  7786803092902909785078976245135361568406315041594628243312674132027387049762440722972,
  5998734988348174457131013352446515980120091028757009,
  3722887652376085154769143305,
  3731373774960087803324542473,
]
def fam8Chunk_18 : List Nat := [
  403042888288219136255933850892515863538761918728057531775951040145854671303066825809441269788209390905675865438275460869380853259831996310476020320552442186978294387138706500547771193657767249225016060847099429754805904459454775023557787034108351134222323721936539834590413275071867363211997037597636118380459478296681778213818897176786379841298408902651024503646069946726650895405041549182829887294365032779400,
  65819607824174251256760374822494712975987864462752611717627992721541708684873007107084606579341471796696662286029968145915412486320714665444937385739912009470256508296785332137138622338644086952425384304630676877198564955847260436408912240978306379417035718101859549224859985273064522141913408902331518012018730874288655916901317143514368554032038243057270,
  49517169389219371047635124557149424095828990343134959345141209591623834732927564956540643480686501216892796621027042524750087278640739558640476939218426188145916890103045174657593919584564442830478933734292343637543721569700765250979436848047384269097408050127343555174144360104660842131018203752844346595155519326929514,
  20492300132987958221539239518846633882854402649519938328106344811126589034485648568373119992327971847920912996967554358119638504349916308101578779263551371130570857673463201428755282893329375490060189427170936573409683090065598193999716658752191273634563992957492223591693194510010935398061049442,
  17774238107555043483297019273456786916559061400405894832694088547849148890998630078963032376735244050801304120678425554324547728147115969693135653022547162509861897021134746685978659603868566646565488336336088636713135639469833359180609144286049098329401212919428919821124609628,
  118886539896391673267776820295199640273106999402276877615250595430183883202860528472566368548968879420297740938660439930207356854711600869655338181164610528773899640182283151444278134070784289133613816567335149881881223154085045189740661284683122258,
  1311005035903655093456446187283094278296798073393652747423765510705202851986325110859792604195811161656939070781107808809713357694140089762346492529291180286674438918500978027661318593005133285315823449326060757111869131466554709389901,
  20107471337335301533097733870028561117498016057675797534284612506643055815614820786059725918989114143767507381824260872261771855942738376279484598211298113132903607905394162065902728558069507380082673454660,
  77577086997080942786846159459805454508226990840010255191326525336750657165607801746806103437135767263004444521601207164001680760842360025179983554152488179873744914204019070808706476596655043136,
  67287397005865708314852708766922402748468272740823951254798897402911764833789629233519918676792980110278479748341408718203902429508637467126506157564524574608757371954316456506,
  14426403177709175689069559548878222859456023902266885948624462130912470452700691578279610757163715031165560571859635641161438725350903709107627996345344748449183286,
  347812541624660656367630628002360885454890651730509183435885706591431858529764610572700928441478790891302113544812047837336821304868600201062959,
  50621411239636251510088779442485122815746164982140131871197190778520068944119730136241874517487494465341791528444588649285519424456441507374,
  280960733627648669152636265306558911326133588301442420176396120769140831650850259063661625191310987890833956131571238,
  4491521501416914774726039091760013437578640824643068978123268530374325781872921389675917100504492017186,
  7786803092902909786763972911832275747294745852841597515555839156196915349382671371804,
  23969359120968956739363522071241967644799616860970513,
  3731350133113387558992086537,
  3748317646673494963776390665,
]
def fam8Chunk_19 : List Nat := [
  100868255492088609310293037269914818229951728805794325064235133485129260825234026063869192774430544668248304994744067220425507822132124623566576178216752520073708759096349891481716616570501459280021029796777050089697353908061190470556927695162588656595355084764011607723697837843883304653544381517746964843891353313736508453648126490171027978982722240376613596053857384116515650985116322826953409244703780507272,
  65819607824174251413431091046930413216082179085338252379932052306935989352389682661299772297366120577445451208479253599655565130228230484234884583624659785577999952710366376133428167598843417835494435598400124903318537434300430090676198577431075502818649227116913167896301810871056415176202171148400012867109730740969760647614833353781660116340111240597110,
  49517169389219371047635124557149424095828990343134959345141209591619534824002976733044630445467164749070403666929134496129149565338188156888219467289164587786948613925186244189012318773653777195107723382292583593757759163615643097610523582938111510701939962499000014700707707097431328895657406665603345151769218137460330,
  40959643116878839541331512439086195770030231331020362493218399855580839337518977264112602768814886442859749802253389433451338172662506221333707833334317386003448259112680562932424313644446207488336872168112967926434159331553423305066135282549260201463301409759349559955970017648408211212607688290,
  34694166711412472364768785405458820143167117209231948943216423853653390839761095984231012237178622726542608370108844042712259903972888195575262333820251146821986838676805579021942368441976850297899746690048673029310998037801213726345957712675055165929480800260614480526641755,
  124661572458398795182073233011795554200643225020499468755956803227690506194097124355895047765400191980606846039934673486571911676350622717647237096792168370072264788425209059862653941129625306451010625083507249336354386672733732269002428105803506644793940,
  23182336108079665376917605255946709167105348922795082556708861122559112414210835730787940813383032218226844797600155372872650919951485331478691190182842766727000403980554446777442802185359053648837709444827161688403076989514,
  21084211865017701144931930008121261528512611343775563647721936238115920790083477335971665431077731692738974515507581422810588513690536697636185896005817146396909656400804062284889605295337598205610055615023943238,
  17859022116560031830354778987793694537964853503875948290055764028710299676219027263765793661844151557509536749023713817285294297170440082104900446157190175294947086523845214854302274877551167,
  16632510457709461209802344213209052676184081409467430312413317631639717663034768212735079666090327939890550233253927938033976802424140825808257818966195281914017406012203413681273404,
  511766238229021661770837503106931672729661078249509852179896151020529439327265095286146592961721351847564326343409208024187168745573756822025928563587537417780,
  419192363222235407448440731904498409453287240908523056407457639973139573012051154086779952081237753335677304731112703363904849089757517359441070987600434,
  47144863046366955623889091302673775912595713809801525143187374676768758540530050401051743968797390508741920951111301542733320714795,
  294608682224345330905394724530090317002711853486773287178884738731622616689121179255177252863895116479844690775278488366632,
  4283448697487749838546060028723849166485969306840857845331167187987713419040610540255540305474080,
  8361016156102411765925365772604548949579124006844352207009370449131236623846458441105030120991,
  23143853910327629077816505709718247409165,
  22601419834304325271305181357146725900,
  3467223627493574150,
  3385960573724165,
]
def fam8Chunk_20 : List Nat := [
  3001302453420014206203166233865082129241651477407052430545993991938462485640064128162721811345790750346056298147323606645169381694630358114838113977866797952638093037484275729042531745532999029351329177731985844650475848218615571050947359490470610565024574700656860276551871513383450589684982532855934883540862760002836566440792295700186153245248712313602700968825665209825978918094869887112444278489733,
  65819607824174251427673883430895294546856929315778129045942067321494632377514732354152245081628638408075305552530037113626876528306764666604186202179056034836710329603366973125921887574533157936520617467194075948483986337520342707815057407766795087336681811980840529380618603332359505941938318793312676775355656492465676212006319243227724141186071498067574,
  54444703518000510001313446244291441081526994350851530378056288976273286839626356417878915192446220046827802409716213313651366190725154011986137791350700038847881853825520078770567629182137650184564467002099232626381513329016384675272293528628263376088845350764583345142719368322032667898791560608318065462395682557468896195531043438,
  19542981474116055623838366728647316653020633489203015534601344482698297760838088952306719142673158258885161930870752022680218588770038212237144265068401565080948256046667150803333817829323626829499679319614854233153905686116776179116223981564014436580464764216523329964661004766141263494752,
  1223674092645029693902885504752458569535265933928104540419046505313716347057040414613645583979206190869199529820609001443554331697919059671551730492741243445652453207068317998578629385170245017211844695821646939832604221831578073072602141648463794215195634583451068642389892265564,
  28698342072363030548615130002318242869285653575229849555031639605690399764013481357474862031777446342313858924733075357450702251881634772592572948947175089239032154950104430970811637569011240011236728888562126499384161252684699401050934223792944943699,
  24308441266865743197006618947311205527607147482858474646715528252252757956618262825919611022101720503862459158579572885494109045357322337763347790406301532275782920989216507062816375896249384534033039774205508943449250880390434380,
  600128484631485647199839180506418101220171900842097415459013643829270543370325101455136211761567890652123935481557355851535185831040409670299670908695168205393992516295788878513934410542187481232018560490047276614,
  17440451285703156084330838855267279822231302249878855752007582059287402027557643812535566206769628340831882563398386739234761816317792434651156386215610852379874346397411271176929519935038,
  16632510457709461252991916830074820677859893433776448267358960894022296530453991011181028284071418178400675771100077388677700827336047050352035422158129078895645512263300310424896060,
  58362513611723381835559497337227038590557846119165299378707832507223525504878200818800678091596307551952651841311287618348833975471937641979572814584825506356,
  373460872854139056549216925069520453454589358109665687071198505651012866549458419970644176470829558004146115422251864727441281774453522920667592637023794,
  44407394724744261093298453286844649699235977500602619729989470364833922645391972992436116451224077091212040971350206818242913807915,
  41357609187014644121097822941008129523995144749723907000417711111425022363031341817960333932109383307664571815334340470312,
  8561680671274445125229695927073900655210984010567418562680641179843119120150715413300550637208096,
  267124785223136042386321063399036023802642959313596040780106650405146075919867156916098979996191,
  88550576878313166928853706892273057284621,
  82483589447170048294081317659014596108,
  3475112630948506118,
  5641063220409861,
]
def fam8Chunk_21 : List Nat := [
  91739143947132660787601899999688244383318652326238807231185266879249254159059435072898203367248304293127813143439344229848735514766473113299757125298932312292331208144703231410584225826309254979130007977192737554731683124388418372309764327336703076170854541005210165565012886946688292954000953336036621013342865795662790612224339952679977515780796283016207663364658411142291339434359601845274414724,
  69016861093841339850089919725626104968466587016587643327539631679797711971171363886255070036482977250615441446382341822512433861994197008237078337158811259322236878413225133220485574268124835700271413302028009370622138708709007782760885599528367426443567931973344341940034578809937569298733732395594287251655353749078711231052822614305354150558217156975091781240,
  25977078096501025377081880275214244572011464014526921910312943688255458827805715194494183566116605893792728652958366046961548665122611539489371656287084628359138522306088192153070222036509219004896362784264749807278215840363350951800723755211202012774792648785635668408341670394861445975976819866569292099738710715231501304428,
  163663905347073413561957420566617844992263355110825368011318716886796051170428422808447719804387999029389634673442739065844925932950639165791776545047742479732866906238955957988448912305753964584006998531417400365757811913952883487352457401218695115640227450294228337246485571400740126001641299554,
  16950833376625469765636649388873328999209137692565706875292491734312246674794829728720581582797662915100188985523115454099521781112414201534647809972615033077113264686591225649279311850066382203788652730781472645920870059047190782546893022984603638706127335653345236878938,
  30814610162555020484785889124749512576176257548505396328965894357186712733735605991792943030740112098052509584776886332152249596273878620552346964571363536539267317274993888432943009338504805590048347255528555166991718069525794286612590186976770625172889669206,
  11060934876879269412209523938199654862864831705754562116138518738861090887126221707121704582154613526769580751488151796055726915821760933189190812938574240162867507283236615958225790560861275789632420196780541860644424,
  11060934876879269412971050026801093288565896479020522521666280728800871763036815677007702408728886179579138383385701567096358663446942950350114272289700102749857928385011110980113437275660159973935135394055719180308040,
  586633837095492197732949861278373388589953908139579883654287851869502133602433182489847885388746306236186815121645004362664173618591021624312472595385222045116216033188412548364664573501,
  8321323027080945371371280084162235453635424838615111705040239047584861369226283112526477324720651650668024683198042483156942834409773841916703460626360805411779159695432572527569468,
  14088284353231616917391400002474891492839583651299277595395977119958031519834213488760717475237223266674814873092302764837538537754403429100482910617627173465653,
  491331708010756460789040044313881272638603015803891663441270239591715060156787799179275391370822122143538095431265556575676835886672000952613287174866482,
  10853219480372373110117579047102627933751691178266707416094031165553912352242865035651088782634264166886535837350152096214683178,
  10598847306546367561594988524858771760123002613935155167378321614344927319707617333348510518297466204956667731729899877803561,
  8561680543848869690919063488004417799536739825541582846542301721436880270096283513521160345095712,
  8165054839943761511363654882554867139986545531181878740199589553439148709578838452452999710,
  86490312288155780560014491842908859131769358,
  82483589447170048294081317659021946380,
  3483001636550921734,
  3393664678660613,
]
def fam8Chunk_22 : List Nat := [
  91739143947132660787601899999688244383318652326238807231185266879249254159059435072898203367248304293127813143439344229848735514766473113607265014606772833711949827352762392449913898778096919841456767022830126359615413881914340106160137686893475701976390289886933175256752770948437731689971468689052526462740093831784587743450532519043244896313089117112919869936272387611556716538091142167617605252,
  69016861093841339850089919725626104968466587016587638058594954459619782434396705967288094770119435184043420944858468244679533713369827245487898158249167918069523007712626274565932505753665384697386447889883339431836461501041447918909172959941468589408299359260148829418622634816926403261535692782929504761493954452456500873876873470680532534597319366097560929912,
  51922515409470090945991077546847451815523044634912361998360726374597974673398591362144765384511008396667004446739128893311732639538540339022364629290198262264945115247210073239546701502550269079633954955421482535269572502572698411460212335586037581506064207767179826078336569728777880438262526459280967319614016361723386138220,
  40959642507266510492611847216269281214997693474750466848857306187665043264530890059214093298713414988232478462404302289161688771344230353953006381702214208790413448629969081902518523122830179310865897418036712990787781819352505747124955249094275790329267190650934045410263399449784567570128440930,
  135379609477812927673575361369201146157624574000312846079100793355100200316826400869639241014134802501792870718810915206958553232871550045724148755761544190408663412390730230745814081894181334564838660791886645105135162801616031920692038266257461026229821718398468292087386,
  30814610162555020491453903557629363645957380776636068858224270042759043910295254406356068909981103166855305959356353933309211527078808675006682390513869004797330964852624627622949987363988855458085455554283414362713775991587906700837924589708776293698982584918,
  22108399337397231768733340991836255555937525426576114882891987980676365246132089059806845191149638782241660963324933693014368661558803171586646371311726885329095013623978139718806347352733243794874872321283917042696776,
  11060935529565674246208167380357819023675894618884595207833413868582290313958555512028307346700793000366962737299809238588279488851179461045151504155363277383528797199719784267762906060392824010930805324716308409893448,
  17031690708694488363604334819596952951397756103397320070319904354772853542536761535679263873798465176593635315818737050033947086247844174464019908413681191433149735413094137045159000637,
  16632510457709461184608255342013671183762215667795081188774341066271456981461536890889797802124155220737709492221239475626855324482101501394214878858338598330247641296692751699558972,
  7048434768683449232742348987403801941791334017550834885717166195066757367134123881954736398297675108176743821273345830769338278957142689567359148773692483003957,
  55658830272410756907996651971079863157804342383542346361835320002769017701032830065537145701976209617311744019640156671194654641508567044689509641881138,
  5429916312417173508036223681216707493973721000882287767195435643787046143074021314407380502943251394851190844253173320393962026,
  394250369092673833621984018737451561702819939916053836006708132991023617007044439243965523494749659588552819212810293476047401,
  273535780068491307403592768920612888373906390337122345758829210014869581741943968682085355516218912,
  4085015008437871779029627843337960655461430019061544024337552882911337093785661081415962142,
  18121397841710710942331319475608835725044238,
  3903746759197521941513121619259915,
  3739844530225171765654466057,
]
def fam8Chunk_23 : List Nat := [
  87489265391476307458147804582272390730046427586604558764220238615002805970493152523556953220644619742062384789731191454495360366783976282702303838547480001410987454935042973242134066535241202758539242938642280096290823381180674667712593802312442805571681918492810533254258201809176465658102613989288980624206376259757748800311149603668079882081752204714774958930908983615041814785515041328770,
  36206760340527468831900333964544836880599895324371804778961673835966761494161654712460537322939014396622687208114193722139228860908398393186432847512141852071525634975483436203704940962643758428504152667232704534185705719189090622049286808269659233237138280933167419264554988541537155902978494492069912132420369875033461682735992224747318533730044243676648665602066042,
  51922515409470091080818063252315438043011851916796324625210879329917641428664844867870577415866632581872371037711828042589611350757203258738852592729125044268133360382025993457346605936468347114719008861577661517738615294037041419109966107075243401821168705613152450515887050795824939601541329927347550770458060410129119823468,
  40959642507266510598971584742562139230229859320443733403160839665287109788884916568384738709684505000331645092382844330519280983229618671204099185062447843627134256173827638227116958103399684759276386619394199127124514309328572549678039033779632069044897876533529480308585167582558437005521338978,
  33881022179113742455740804159540208317693736755647014345720454563004865262922464759765580145546592512267419944327686319130046177321797365297836721132335767879558893410598554602895126560631245608877294620944814388584820010039665441825360372596532698320218578695841261817434,
  30814610162555020484785889124749512576176257548505396328965894357186712733735605991792943030740112098052509584776886332152249596273878620552346964571363536537056007975067746901356509301670666560376617630424052636555889723627059315288322081411040089098851192406,
  11060934876879269412298290783088994872697658055908799180238488641802262041746658736798334603789800543835520733740980478425055782841853570911514282216879694670346820267206291833085195823291389852255163400235970740618824,
  10801694215702411535447549592860346555368806695223436699451649064260021525143221422654623311276506281575439590148483515395863975861840329734512626056923632754847844034765776438394568912545418299791818805753704886855,
  615130162366242826730025633739831654314099509181368116082678538561915069244304976762474736269390046807915825852994032094584948516287699090735075264178654591179781343216572682626591992605327935,
  68902294534006485437457242912811365538973787572283540462449136520418108955972337656353679801966698248886839658667830800455150318166595036100104780054643231922413195004412386162235,
  450104372693113563751071937431031115971471484849044963732998453547494196132540980170444160034340821444312233457388783659530128424080976407237919182739518245572149,
  13120737255766630941940264229363352466232209196788026390806666734152537589427390680796825922786739854217436692779454578281655660772752627383551621336626,
  10853219641903480383073268249216157976810723334174509388242598056790550545612099718824770962302167224850945586939766189804101162,
  44960845037810283306790619166624199124045948556496316569306151559111190025070685770673395003072660054945855777556939645120041,
  8561680543848869690919063488004417799536739825541582846542301721436880270096283513521160353496608,
  4085015008437871779008922604297494093404740626183374257403533161151612681427697458309236254,
  5586757313784374349872594096304891978845710,
  3912628987452500606874383760241163,
  3748317646673494963783740937,
]
def fam8Chunk_24 : List Nat := [
  87489265391476307666398906707466358550375606847990805846390978698014501723346171449936265582985705757866462692725110664273163500993553692311160555287162880315495252263120517665598935651841351162277556894775009937444561759682888377627412291401831707780794251082537929024828468995724856184838619344321512160786442938376487229543144259498092113764165753541164586455327712529710785238962113875586,
  72369424138335776774647887666218118643414819947505404689818196828275565627882984058393796318575174353541337130081810458882797849274427122109202654464637675060267211073586294747117348555453956353579787343868528056341526713670301159854555259793385195085175109068559875829351767372088679708368326987874521297096849598876548062320753898136412910882902666334427232773082746,
  50705581454560635941806119408933638180305174477284760096669547532225597915223034789189805653614752460518676043258015179526335663909844054395564960245695046487086895773430168118936261332891148757486041301192349208944191108520760677073889527335917529407351930184609090678024903057177008512065908054145163046045219047558770283,
  41942673927440906744434531549459743964157638118144478053229881536169004306185176694849909339026189837750379570456993130363235886991275414963022757616545362279374003502438625181626516351741460890158633049823481328862403491896822495454375650726677518655680661256147493449561795290851304676297134450275,
  33881022179113742536387957594388792500894140135040975593581305283458015681828143013248521486999396718506740739680489243479793884567576056605774588980319867734663774790699391357736184217428472374012500653478631170257886201317278821828840936863179834559524550787405006783066,
  30814610162555020411437730362686314326941771246899419880465261087924651091805192114385331473019570098310178384328544299387197862628113809558683747358219931186298969722052305584733995194937638999744026900552852292123986937409467510677174080120877873060109094486,
  629280325900944693998218568538697866905042971097403139512350690591921189285082013583420908384097812508441507771509485969381472058620055748504892815854692160663103250411950975632725933489681050242852160805578191436514888,
  1137115606452943674401333078244255464416682660332193154278731312121708239131563914336112666201269971782398969848127374274269830388192020905561371622592686357849262496298880047563179152875512544388344548835761934062151,
  695594887230343689997118004260972607968049269535189252592960424874939167556461583442353840293427723417952771837286820933787456759912486666739016376173788228553737176155899978776338625544767039,
  15861998040875874801808823831460194345832750590169653500347526436238898727217948926136885429159759183464388337137525474990516515241122557618474126704702695868429582153080749626,
  64170262342324932398655613676950838802784226170371962790297410395538105806150082810897749592582646066381178872869666522667258905342856265473874931822550159008497584309816,
  50621411239636251504921730869035476225357786320718278685227872859205097221524314244437231087437509171296838147310063745508489729835342499374,
  47682077010834880839850515408595369372698689887920018008057281410330721558338082275857093881813747568634631243340302811797382747139821551150,
  4822734489466616654628182631029804644716670659294422100767217326288834782731759278113675029458608096578578805285,
  9413667311265379611148301938242174446278669912958559293645959606821746355255311871648314555237522955196960292,
  6753975064033743946434277569833458199658355768900208848580591488534,
  6753975164554798787377301116969840207136601439067164642136878498326,
  3739812613850689963215029769,
  76818828887464523589314257417,
]
def fam8Chunk_25 : List Nat := [
  87489265391476307666398906707466358550375606847990805846390978698014501723346171449936265582985705757866462692725110664273163500993861200200468395808582498934703311424159847338550723316703677921323194283579893668202087681416738750986969064027637243529675974092229668908830218434460826700191635249770909388822564735507713422109507526878624406598262465747736200431796977906814516779284457066114,
  2257929010626750970492643399312193964715675262254766365875157075931212405866861844072580193388601279614496279526904387819045469262995064144166145926587177608974498232327997682856418814320758303080885121224662527706678026960554815816922539733780101331468153447950784008974780527968485034920508889452686038887318946266809748522198800907255918998062663192597382879191673,
  54444703518000510366536222237143874426065890184310903936427794354659178942419430624018297068210855123337922552088230031122183370907728304437180992209519781402640101504570982930188755529879329434753489938263987002497647116592804768315054671733173109057827187354156683764730778300746858931767494533407703815581549731241309900772277870,
  39062159068361769031723505364393030055169894541593598458891379064535457403500357533834346071203444792294318120684109649854412946469606345631093200244752170485582838873694336897515711199378740140967421295813480251961327471934196541391445461134581978390672491602757776940512643343157521564256,
  35526827992933864105647256534239133476424993770222433960396298556715108963975936816984706549529158916089993558152384135275538288681738720246013266823716613506182180220173216497376283763018531826683381065286253136070871363362315317022880767760180573563598817662953072776468620892,
  28025724680042022020131962892888909052036771069560399956085585552432031019544415388159044952907662443665877856184643903763124726760993620110551340569347705716883664366339399258957818034399840488535930037495200708455814440333723349263012091313262162,
  108126678147884079337194502853042886429289177372455307848908764885412208989323952013443864314708817165593179906381230860295623481789162315117713107061004133421351671047563642100159645997142244466808480071963529191997240660638657723500110,
  764814666731298346848661545613738496095897760146003702030706745512992925348983483997512920401991453649879166544306362696300878898902593038254112333535962637841427084843259240010615934806109491893485178435,
  9593832264701765982606452582875429371530354351053737633891865349366938961783858867718016843595390565387559121419109828429287290713061102588903997358402220791841888760976921290068742242598147383403074,
  15127180138469576607341802473524531413076959719343402200464844003383674386730722960838418963794336329840128102986105623999199407535779823909739217692861606809532574483000,
  15127180363611080577154523465946250282109694464424029848750965971447073444551873544669710578107685685611186331673670849938272469314252928993114855222403834831357386690104,
  339660685180332672234014285158555552202041652080575374449107135343195174345473252512403250431131631729787220258605515466149239555535742383662,
  47682077010834880839850515408877187618965496166602163473729945920930367090829602479638866384801355230235901426332401106305116884275396887086,
  269563527452662293161271462094661280342137939825149546802313367686996211551339094244977855818899120269813549250085,
  263245632277990520665304162201817656584119081860497604299134148131832237843104584223611187323143672138489794084,
  6753975064033743958114872601802592148776424775664278869915232495126,
  26987099201376348281714802203389705096293121757160241676932257694230,
  3748275094587992367437973001,
  6057025887114931251187208,
  213487970911748,
]
def fam8Chunk_26 : List Nat := [
  43771290003129669074215436618906317237847296907922078875623801738199184884224766437850747371328621159203221811591963533951963594787289164895077001746387733924117682937724126934258825171092589795443598013522002856051445539119904785023519079713414010629930830481091169491284193236229055441161841224557119034363755489786909285095875569235816812050298131443840093110635019791569757735424235349634,
  70673265760093531654751193910140419182244217450396502921252858078008944989031496927243653771725823824889689631456458253148481112019042539064485515128560683277608357268925593971183191607623416473332593107836676105972457499149293953947908565669699257426530732079702108313744650979121977113329526618265118797979088203081503961021664096759709405211821432441731113709177,
  54444703518000510354754860508510206554676918919877984873600376292506612284982178741360117404717816500265811200752964121484295111802921744099842669388066052606592326842491789260058470166785621437285965649867150560838280651836621688058256075177848540641188805788148925062190794908340154381761026687898005870165143883941516831745904238,
  39062159068361769031723505364393030055169894541593598458891379064532065373453738965596501272221073258852309355768493628051209012357914376613028068805847384295588374708585418898449232947269206942621227592611708114839574005981658472640951244440946153576100822267671693548477010411941318889056,
  35526826712486371609270869462394033476934027709875847603111471392832906309812026688563006209213375664128254132917140651040434058049471723081951941382953388126944725136436745486925025623483543522272403896504445177174867910142836798072283473281112952147015110328041253505960248924,
  28025724680042022020131962892888909052036771069560399956085585552432031019544415388159044952907662443665877856184643903760451417853158957609934520456225937183832289968489934858846290162137633096456616745772731552139350228391291955658885098562915922,
  1081521709454816664676422197421826866558519282925181689936971729557332822006023295699487480963215972057081523745161195144324272133573765051899781669618201058800411784880023992136249333705496434040793793172807731866858461904296531616117326,
  833174018297561324515929614824711780969424008640463321114808484897305448142369671590978971636744059708705134030603550260820162225706569811559390184237576475716171326250963929510834605130684291028505900611,
  18726541974894051936546092731904761043841034227680226354193512822168931193291042732130480854761893063567120006144289739673744752949791379533228090229721845251418284983741270439608701093187096882753,
  533540366719073242832518973298986919498887717181405499699656367619811256738497088453957881382617694031238729732326650594281248794314725841388710792112053282031607553279547961,
  7568199204871184857776170323779511321513768815398281462912781578402119857152031829652039345747336165613094225034772354913064606920463209324321983267351929915701426392632,
  47682077010834880839850515408595369372698689887920018008057281410330721558338082275857093881813747568634631243340302811797382747139813150254,
  637542648068442783198319820729991237503914553340991955631313923509504661116645740952057842149809001326978980630185804923702383250703448371758,
  307973909297238849711954621999642725801532212186539855651792685698483624945083497042150640326291433563842603401765,
  9413667311265379611148301938242174446278669912958559293645959606821746355255311871648314555237522955205361188,
  6753975064033744003421493126558778270992176174503908651679941782038,
  20892549265244382273676953718287301813670045497373500865786388,
  3921511218125330911464904250634763,
  6066470620080670541614600,
  254203219684868,
]
def fam8Chunk_27 : List Nat := [
  83436265365101153810642056066772833566709926210979994549007643332484060259335663341099694462437267057478318013888541655059204451354957850172332609698757087855694269339059923119843578873939590431105707114792856621726095696905030283267684285312777472939290649211692743941611528954834599700888013632415629795469755326029867051636616034004979580179541055268409563897659639031923266304982656,
  75884841285279575286624145580183570533981697927611089243334975737965633251711245376190794979663466672244174345804405361431422035234352597556001100837196061801674883593451873370813442454993135893991133606799916272698975462954325572119663298787117615568812086358795047516765472945919528559889883706709985279046313761654683237782556901162085954484685623339622199440693447888508,
  197857520913041816816176519418952839998168694647146385647045676270663208668917816775769359929119412869934941145322253437635962635618800773400419188720916732202655928479096594062868932948674416641153104316172826226502665505315011492080814766629562533073130871439198792250342846760766805560370917499430547107089913236587114,
  171614043213212851699143064228061873430607539848688821087836534878289056152083153874790876241605950470241265567339893558707409052810647819060045494425924201054998863653736541973957244305945538815693458108644567099754813751175699437694880074581266853961032649019499092808479493099086646554944826499927652,
  33881022179113742316440825514880569014454758781229591675386736298234786720056826240585848695338823381972765993213570672125412158092605482999961144731329724324299760122633286531432721845021613964811815091375995359898883447038876644110596531693345184730306732880680700198490,
  30814610162555020411437730362686314326941771246899419880465261087924650621901005033365054392149061197658211262321571047438569026016293952825374487055598659966881158050775760701081378483777054726167105772598190444767484180167794031776137630359460902090367307350,
  938070549584918999295684962342669876432625019930020776896272453844923008494888993797050196768463867968529324354761893219326982067801106109690927802745829630279652219179718768256531538038322059298308809758861815904744008,
  10801694903256043857193850011726670750661280389062140961697725674067568123036272418294992256739231350761637980523264678956841536903711691223761461520603118763334875162119266985149839566246891276524379154517497415239,
  570575078209776076547982942277914746844439074540268898010616111629304960189534180972649391718069767330303244095809951790226445902606545673313448471094980534810263281965121723052403076269883967,
  7935831581167477662235002316818431968437363239945673187885358528313610164126820335500751566389779534451997497206057086658306617622452290758135633514645799600439119652205889082,
  14772637073838945876130308648169779366682021357538004834098984060229323865892043500566323267975402795626953173112067123629896758385843203213362170681013621643796971063,
  51836325109387521638901988644048980538183893760350572128148925302802540534308764189353737009822346929532409793083159671746963410002533070692911,
  5830328589499633462218549968117738750679916756899980999607413610000629354880470137951943049174413752865962255182006441639360363271723565,
  5057003938431879499890977583511623593102918235251530716326864170820911330018051827200848421703394946410089325833919015,
  4491521766453736130745058104728805042340871831686693408449130667411096711221720158847191248077907973666,
  7786803092902909766544012911372058048235459834272269001197423509062908968058569625116,
  2930854532130723518985637316116978824677580342800,
  20790104985631827019951502608949771,
  3490892841176590854,
  5649865764280837,
]
def fam8Chunk_28 : List Nat := [
  83436265365101153810642056066772833566709926210979994549007643332484061531688298751278066766260294903912483066417854548621592527889401416627229265787754989825983055530027207065323480965721085192410222338813495609871811342731667077471611079248917391840083994706926816818152559748719538307249452993223959865336153203420328612119738286379480731437332754396625476903792001768697935938195072,
  37965542171108983509320921999075704558266553766758959611117391195165408291690266361996127102263459996564517507151827481082197522285836721683026548495438109585250407768227647506298025634051626276109968014398225192564652322366415850945794662389332183162369795926167507847905999912506869052718699831153074082637481457585923708204270940737591526227587928386448568386537782977148,
  49517169389219370715466944824849125399420694839911020952109801306758540376438139863209353057726477339493783361725609006636558895580594438813805917165569778670257944036061388272305052360684206760433908271592423560816760761814145259620937267496918432210483044853074706840391839105965203382122696029743318447140372349993578,
  1340019867845169398982193371491009795416982516262729058144574986347127540088522810879623038719369010196861731621005365752725505456172774711264206456640721840692393781933630579618639773168421974714049540473639384788647003407482272546874998524508616691347965639753127417905379272659495510887904393674339,
  1135040978040211882485421337983079158783728837328800194629150740765179768809472035575133698611325762421429206459469529802784942107257326610032495283654388811775514297192682602805829873843698134449497776090706094710324416965182072564969445229345319897533136284591086445767468852828,
  28025724680042022020131962892888909052036771069560399956085585552432031019544415388159044952907662443665877856184643903760451417853158957609934520456225673084992338818461358369933239813487539073473368055236451659554844973324901758838802952922797650,
  101848298340925765468504332668042375653292831458720751373225855745050279958174742437152752085578350247862142751555465547621669478923983782302760180106010933318414527753388809816964104401942317125513365068459421377766973580901798780922446,
  603003155202996925232008186964703017399912506360434438939638772341704427654032456867506514583214289752516516440595607229447536790190708942552276391736576272675037796257107089725353460012377466664842509891,
  9368976864508642713938674575115352376413341621791183862295979903739615131244109299305481087324936609642167164895055242940272111857896451834819153484636074551267638477642571239898741521523532301889,
  494894991488900659385565454389667046055898443884341149713084015105296065315602736950231596324270017780210705826528544233460683422944197182054150838718069075140036027255220793,
  14772636853974195844870336584276834187578778017342423457569059289681463004361405292010720737504807705364937124611337072034849282149072903353306144376889540064332943927,
  457588311294798237075135153079294853507171399708736374453893154479297865328181347976695179353302458434866830176921148389276895566774636599150127,
  622600242254338655467109199931632067874916555997062456671205003427250645621724356398493986474422852858377910771665825120803108643265085997,
  9870945614577406691139441853194226312181102582650434269894105740682719506208193901125503083072615205202852447273510,
  257075812771475117837211095900212555257928790879392191698373191534992419767375226459564309492450028736350755,
  7786803092902909734528995807778918750295062606548038468981436224194312944255212995100,
  24850523912064720883610132777971565404892045512208,
  84448410871804396561591952087203339,
  66926914410187926022,
  3401368785694213,
]
def fam8Chunk_29 : List Nat := [
  2603214912227243103655353740019213108458684643147517902410712282936704272569339413542362410407425858624837470198350528262685820656197019126418009166377616093178149132042021222448988566841760463255990210144201692103110020083171399644719895107780787695179124369025038910958779880634251539185833439253524721220033368021225048152121873696629919229084744730642453505059575819187751599416959,
  37965539930828931157878724587206566876911915839648489567904516104222682900502051251773020383938099959953030861935548796385864042055884753533857009512891654677752064220052519600736112174845141637927170387196200389638310560204419888105952964268166200150865510067776959822750011667043905439148715901261793282912286285975240762014432339155289299820784795364552272348730261243516,
  53168655779297373393315293465341998588551678632693344603125367473150988559552908926303800088204117999068094123918396022085049038047957889544859414905194054234591159793235423562705561963041859543917318225941067001519914997247328196764601453710506016415840373630246099084422553210790790454880070156452958392765970641086440874339949,
  40959643983521960111598514697435791413795910971784353736439099864267210267006747263146270814236042997222649484468008513051867517878871719939797034393755787941187824504628569276371807757616215029197367700577515065088166952833335880765674739672558614908350862793609107922806117546430001539786490466,
  33881022179113742543719516997518379046061637899640575139859788919585583985908909997342688111318029431920943372688917344537401451382144869935528110454831045876708634679634243017972322652075513468713940681056792560326706317992941422480781780914844332612367539596196705844826,
  123127037548158957791725116630191275273327476520044403995261633531768406830019616994552366831766866039761666499058640976058591970425861362229383971278481202901547137721751676480951438057388538505843195712546073623129992804440435556626775939963610218955480350294,
  93784943481261470425353685261887416487222901541702492989464543768030965730340370369767166982086972435559683009259026493582969101224672861075242930135218101857092807203268000135505742109640663639057605219192536308695624,
  21084211865017701140369489390499068502341599685693457075310021843765748894914126320563363165229929352415157820403756168392759685617012834824090137293476183934834086499366241688025777056336882062658166115324137030,
  18287638647357472503265705733086139508570088378742834680057413891232268469295482908449976541966128577400507991822833295046289179408310978265436449822811665104438011718339612457753519604232097344,
  15861998040875874801808823831460194342893416361368282974818739891897541416588961742269814803157777423133669214755528734058045399172128246185641125979005076605029187866958872122,
  14772636853974195943967275164518686330777980723761285631748605418854624723182239167161523976864785919622019317498896287727819424441070424148707432565957196799969794615,
  51836325109387521546330910149104765763324072941711495036105923357204550598778603659511679505907194332509994525127258776868371890643396103876143,
  11380425469850941599875293580495394723516309994743563314710565549970217044137469259587469009976188250831485020675901346184105609399852,
  301679290597729618847124197918812484610776937970455846071177972461181559489660087557301506932628599275360963353885172087669289,
  8561680543848869635338772213281678958274171966821463213369645827590963767776825987081819026099744,
  4085015008437871779008922604297494093404740626183374257403533161151612681427697458316586526,
  22323205248423811736855210802874474573073934,
  3930395924678239786815974539276811,
  6073554169804975009435144,
  2102786,
]
def fam8Chunk_30 : List Nat := [
  81480727895606595306624456390520770991541782394331477797570786498334085238204357308273248959998640030797415465055546440164573128333578215476780723418220281449259396472156394843476232676914275055774389490608464837671494143490444989281377357881506568658679182409397352145367920607895100174961918901146622600042072623871509929595510940874434435281604918020622661578014509838103128731263,
  75884841285279575467253183457492329974637338241275427228030805557405879503823027892014333368546282022938961122512664483733488637600781693992779282607911914763994751118696822600753320878883687737411279093884285675206372715313549708995650136093108674321632575166674240357638358823955261425056035557336446408206115760351088161723682442982506755557480942366695138705022745841276,
  51922515409470090867341467136660996514822954512454538705879487015035643233763998945204610591858598702737033382304792189742936380492317394273625353397804496238944394391616937952225286860601658930750351792176120248448120530154814460338900167888371645133223770295565209624867438855652933515011656254177765648923756526079652662892,
  1340019867845169398982193371491009795416982516262729058144574986347127540088522810879623038719369010196861731621005365752725505456172774711264206456640721840692393781933630579982513871028725424271123099113769040064133361332734997522735630870944822917358664507136008192152588900258731345707011560981091,
  33881022179113742455740804159540208317693736755647014345720454563004865779587582395976214993597071344696760582302010860221385013315937207411172360861765370255502842397214146891929139105054128229639941515024147748196341996628030759015572103663091346200588343129549667569242,
  30092392736870137192173719848388195875172126512212301102505756208190149154038677726362501984702110674258382463080331742126633085170418319447959899708706526175440187734277400861891912791027145933864251373427328646544053293358870268495800225905849453908775509,
  22639000105546548160859499154589643979344451723298677503122830854367411395086145310155594749935224192300882570864906257862460333434469290825502257746715705766771712358544232215169619369388979936791031958385685399483328073,
  21084211865017701144931930008121261528512611343775563647721936238115920790083477335972035937684216642645036973033350613538855919754129430668400069013317191758398308345440921408585162713662447267760874596107043398,
  18287638647357472598240580107070413853568143546016187426186204255202043744590437205854550518901028347494911122416103048544973625871041298715270545244695587573208166829940724743291744827035632192,
  15861998276953852427270381597478428621555136160944134525309185457086764702677334609145406746999910212753723773551796304908167022627182293530346108320833541174409765903269891642,
  471968642701054248223844007863680883460901683697072171891292586427017274203875290823203655552427630767458970312898445481635982803635268566683667791632561670091074824759,
  5970256123353261804957604452937601026046873528085570093982647632019882226667816783795021438131788020770066958182422715954215373478882706990,
  50621411239636251600490223285204082556820208750342355593895434866018105990535902528665758798654635673371493938557773116940393955080598701614,
  9870945614577406716771286396560552112778927555537581502345325175240195844776847981404193134104310875909809834561062,
  9193034620479767113350272095111789852639451621301648750500807636198295237946924590684495388739715745876515,
  7786803092902909786763972911832275745851799207348123447730395871407117274184876573212,
  5858139637058764118292005226997874581340933866000,
  6351272554319378634370684305930,
  6082998902770714299862536,
  4203010,
]
def fam8Chunk_31 : List Nat := [
  2603214912227243103655353740019213108458684643147517902410712282936704272569339413542362410407425858624837470198350528262685820656197019126418009166377616093178149132042021223232928229437010200868559577865086862554604773246429182592748484422105926896032965543289226177799260137050842254723404196015925744739251063833813387837595203987006869845542889636330093352475602402097623071736447,
  75884841285279575286624145580183570533981697927611089243334975737965633251711245376190794979663466672244174345804405361431422035234352597556001100837199453831721502264426747496912484051735728308909262627633194480700781875298189591619742973591908115238505762287740660269650825691317498917768798199005236916359847779620195915834235641363695971954464480057723621924789567898236,
  51922515409470091215645048367637514520707979378043083130290788988746554128914254351869561778404328700004581109690052142432347518287992123440996747017900458661292949422750528744965946098749101348133884411752151642822170186245334904397630224063656910512768044626036941535280322314381211611773512160436149340256887282567228690028,
  167591839075403175487444398660216673272077675633485176843590366092079156398518704955850465079693311006094985905605364803425204155341454505770779182128888299246455711988690900980171686201092059734023166496171417974535999399887752691048916378847943798415592909101289817340401225114357889025680690964067,
  143725007685392614232435410154961263524132947359737075246013034824470127922063289595775094542441923302659550499422707645153858077985873436851825552796945683504764418009844675734742409575621184546318197913293986709506846717498369632810476461669234766596159142407241964979802,
  29387102282099743351732148289441597534347779797082325295415777547060692533240896217150880844435654955330451624101886466920540122236736640085898339559283716968203308334255274279191321084987447201039307981862625631390677044295771746577929908111181107332692,
  24308441266865743197006618947311205527607147482858474646715528252252757956618262825919611022101720503862459158579572885494109043146013037837206258819801452033745163402220672029901155207876311256227679554014206435238839793853926988,
  784279478051685878993670394809388497897794326526459068622092462868388813459535535326881895731513752546059527066670702605481012712659152140246047666883454867410114234409970705122659178012566115520624144053765670470,
  586633837095492197732949861278373388589953908139579883654287851869502133602433182489847885388746306236186815121645004362664173618591021624312472595385222045116216033188412548364672974397,
  16632510457709461296181489257897204743293806954538108688603535000886049495953118401923389228359120621094268475837775890844690829113541407788642353425392998335566381219814243487990332,
  524048627946518181653337603181498032875172944127498088632213658645022145871119457573014111192802664291905870175651029016767660795467526985754550849113638316035637,
  13120737255766631029956026534682932487976697121255829642681871954984191868669138855968690016742610985510587492257643914835225965289699107860833113214514,
  303501550447121593076292094125584903115104620975183170587894032986084971141896296146781261787660293316809821893828804765307388458,
  42350191807502995580004170691592324632571028223717280768427736178099222899744094021591381946480008507048521538902364641881641,
  8561680543848869692771736915801476036015996226129641752313040817364452958047571344569003112664608,
  7973686367132579619920871675018610246048066602592899321152178311196044338956739300416029,
  24850523912064720883610132778059285499186689084944,
  6361183337633312330084215964170,
  6057045511582193355329032,
]
def fam8Chunk : Fin 32 → List Nat
  | ⟨0, _⟩ => fam8Chunk_0
  | ⟨1, _⟩ => fam8Chunk_1
  | ⟨2, _⟩ => fam8Chunk_2
  | ⟨3, _⟩ => fam8Chunk_3
  | ⟨4, _⟩ => fam8Chunk_4
  | ⟨5, _⟩ => fam8Chunk_5
  | ⟨6, _⟩ => fam8Chunk_6
  | ⟨7, _⟩ => fam8Chunk_7
  | ⟨8, _⟩ => fam8Chunk_8
  | ⟨9, _⟩ => fam8Chunk_9
  | ⟨10, _⟩ => fam8Chunk_10
  | ⟨11, _⟩ => fam8Chunk_11
  | ⟨12, _⟩ => fam8Chunk_12
  | ⟨13, _⟩ => fam8Chunk_13
  | ⟨14, _⟩ => fam8Chunk_14
  | ⟨15, _⟩ => fam8Chunk_15
  | ⟨16, _⟩ => fam8Chunk_16
  | ⟨17, _⟩ => fam8Chunk_17
  | ⟨18, _⟩ => fam8Chunk_18
  | ⟨19, _⟩ => fam8Chunk_19
  | ⟨20, _⟩ => fam8Chunk_20
  | ⟨21, _⟩ => fam8Chunk_21
  | ⟨22, _⟩ => fam8Chunk_22
  | ⟨23, _⟩ => fam8Chunk_23
  | ⟨24, _⟩ => fam8Chunk_24
  | ⟨25, _⟩ => fam8Chunk_25
  | ⟨26, _⟩ => fam8Chunk_26
  | ⟨27, _⟩ => fam8Chunk_27
  | ⟨28, _⟩ => fam8Chunk_28
  | ⟨29, _⟩ => fam8Chunk_29
  | ⟨30, _⟩ => fam8Chunk_30
  | ⟨_, _⟩ => fam8Chunk_31

def W_CplN4N5 (w : Word) : Prop :=
  ∃ (c : Fin 32) (v : Nat), v ∈ fam8Chunk c ∧ w = decWord (unpack55Word v)

def B_CplN4N5 (w : Word) : Prop :=
  ∃ (c : Fin 32) (v : Nat), v ∈ fam8Chunk c ∧ w = invWord (decWord (unpack55Word v))

theorem CplN4N5_inv_iff (w : Word) : B_CplN4N5 w ↔ W_CplN4N5 (invWord w) := by
  constructor
  · rintro ⟨c, v, hm, rfl⟩; exact ⟨c, v, hm, invWord_invWord _⟩
  · rintro ⟨c, v, hm, heq⟩; exact ⟨c, v, hm, by rw [← invWord_invWord w, heq]⟩

def checkFam8Packed (v : Nat) : Bool := checkJointPair m4_11 fam8PairOpNat v

section
set_option maxRecDepth 8192

private theorem fam8Chunk_0_ok : fam8Chunk_0.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_1_ok : fam8Chunk_1.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_2_ok : fam8Chunk_2.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_3_ok : fam8Chunk_3.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_4_ok : fam8Chunk_4.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_5_ok : fam8Chunk_5.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_6_ok : fam8Chunk_6.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_7_ok : fam8Chunk_7.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_8_ok : fam8Chunk_8.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_9_ok : fam8Chunk_9.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_10_ok : fam8Chunk_10.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_11_ok : fam8Chunk_11.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_12_ok : fam8Chunk_12.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_13_ok : fam8Chunk_13.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_14_ok : fam8Chunk_14.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_15_ok : fam8Chunk_15.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_16_ok : fam8Chunk_16.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_17_ok : fam8Chunk_17.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_18_ok : fam8Chunk_18.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_19_ok : fam8Chunk_19.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_20_ok : fam8Chunk_20.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_21_ok : fam8Chunk_21.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_22_ok : fam8Chunk_22.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_23_ok : fam8Chunk_23.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_24_ok : fam8Chunk_24.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_25_ok : fam8Chunk_25.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_26_ok : fam8Chunk_26.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_27_ok : fam8Chunk_27.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_28_ok : fam8Chunk_28.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_29_ok : fam8Chunk_29.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_30_ok : fam8Chunk_30.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_31_ok : fam8Chunk_31.all checkFam8Packed = true := Eq.refl true
private theorem fam8Chunk_all_ok (c : Fin 32) : (fam8Chunk c).all checkFam8Packed = true := by
  rcases c with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact fam8Chunk_0_ok
  | 1, _ => exact fam8Chunk_1_ok
  | 2, _ => exact fam8Chunk_2_ok
  | 3, _ => exact fam8Chunk_3_ok
  | 4, _ => exact fam8Chunk_4_ok
  | 5, _ => exact fam8Chunk_5_ok
  | 6, _ => exact fam8Chunk_6_ok
  | 7, _ => exact fam8Chunk_7_ok
  | 8, _ => exact fam8Chunk_8_ok
  | 9, _ => exact fam8Chunk_9_ok
  | 10, _ => exact fam8Chunk_10_ok
  | 11, _ => exact fam8Chunk_11_ok
  | 12, _ => exact fam8Chunk_12_ok
  | 13, _ => exact fam8Chunk_13_ok
  | 14, _ => exact fam8Chunk_14_ok
  | 15, _ => exact fam8Chunk_15_ok
  | 16, _ => exact fam8Chunk_16_ok
  | 17, _ => exact fam8Chunk_17_ok
  | 18, _ => exact fam8Chunk_18_ok
  | 19, _ => exact fam8Chunk_19_ok
  | 20, _ => exact fam8Chunk_20_ok
  | 21, _ => exact fam8Chunk_21_ok
  | 22, _ => exact fam8Chunk_22_ok
  | 23, _ => exact fam8Chunk_23_ok
  | 24, _ => exact fam8Chunk_24_ok
  | 25, _ => exact fam8Chunk_25_ok
  | 26, _ => exact fam8Chunk_26_ok
  | 27, _ => exact fam8Chunk_27_ok
  | 28, _ => exact fam8Chunk_28_ok
  | 29, _ => exact fam8Chunk_29_ok
  | 30, _ => exact fam8Chunk_30_ok
  | 31, _ => exact fam8Chunk_31_ok
  | _ + 32, h => omega

private theorem h7_W_in_CplN4N5 : ∀ i : Fin 7, W_CplN4N5 (fam8H7U i ++ fam8H7V i)
  | ⟨0, _⟩ => ⟨⟨29, by decide⟩, fam8Chunk_29[19]'(by decide), List.getElem_mem (l := fam8Chunk_29) (n := 19) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨13, by decide⟩, fam8Chunk_13[15]'(by decide), List.getElem_mem (l := fam8Chunk_13) (n := 15) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨30, by decide⟩, fam8Chunk_30[13]'(by decide), List.getElem_mem (l := fam8Chunk_30) (n := 13) (by decide), by rfl⟩
  | ⟨3, _⟩ => ⟨⟨11, by decide⟩, fam8Chunk_11[2]'(by decide), List.getElem_mem (l := fam8Chunk_11) (n := 2) (by decide), by rfl⟩
  | ⟨4, _⟩ => ⟨⟨26, by decide⟩, fam8Chunk_26[5]'(by decide), List.getElem_mem (l := fam8Chunk_26) (n := 5) (by decide), by rfl⟩
  | ⟨5, _⟩ => ⟨⟨14, by decide⟩, fam8Chunk_14[18]'(by decide), List.getElem_mem (l := fam8Chunk_14) (n := 18) (by decide), by rfl⟩
  | ⟨6, _⟩ => ⟨⟨6, by decide⟩, fam8Chunk_6[10]'(by decide), List.getElem_mem (l := fam8Chunk_6) (n := 10) (by decide), by rfl⟩
private theorem h7_B_in_CplN4N5 : ∀ i j : Fin 7, H7E2Edge i j → B_CplN4N5 (fam8H7U i ++ fam8H7V j) := by
  intro i j h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨30, by decide⟩, fam8Chunk_30[19]'(by decide), List.getElem_mem (l := fam8Chunk_30) (n := 19) (by decide), by rfl⟩
  · exact ⟨⟨6, by decide⟩, fam8Chunk_6[7]'(by decide), List.getElem_mem (l := fam8Chunk_6) (n := 7) (by decide), by rfl⟩
  · exact ⟨⟨30, by decide⟩, fam8Chunk_30[19]'(by decide), List.getElem_mem (l := fam8Chunk_30) (n := 19) (by decide), by rfl⟩
  · exact ⟨⟨17, by decide⟩, fam8Chunk_17[14]'(by decide), List.getElem_mem (l := fam8Chunk_17) (n := 14) (by decide), by rfl⟩
  · exact ⟨⟨5, by decide⟩, fam8Chunk_5[16]'(by decide), List.getElem_mem (l := fam8Chunk_5) (n := 16) (by decide), by rfl⟩
  · exact ⟨⟨12, by decide⟩, fam8Chunk_12[10]'(by decide), List.getElem_mem (l := fam8Chunk_12) (n := 10) (by decide), by rfl⟩
  · exact ⟨⟨5, by decide⟩, fam8Chunk_5[16]'(by decide), List.getElem_mem (l := fam8Chunk_5) (n := 16) (by decide), by rfl⟩
  · exact ⟨⟨29, by decide⟩, fam8Chunk_29[7]'(by decide), List.getElem_mem (l := fam8Chunk_29) (n := 7) (by decide), by rfl⟩
  · exact ⟨⟨29, by decide⟩, fam8Chunk_29[7]'(by decide), List.getElem_mem (l := fam8Chunk_29) (n := 7) (by decide), by rfl⟩
  · exact ⟨⟨21, by decide⟩, fam8Chunk_21[12]'(by decide), List.getElem_mem (l := fam8Chunk_21) (n := 12) (by decide), by rfl⟩
  · exact ⟨⟨21, by decide⟩, fam8Chunk_21[12]'(by decide), List.getElem_mem (l := fam8Chunk_21) (n := 12) (by decide), by rfl⟩
  · exact ⟨⟨27, by decide⟩, fam8Chunk_27[7]'(by decide), List.getElem_mem (l := fam8Chunk_27) (n := 7) (by decide), by rfl⟩
end

/-- `[机证]` PILLAR 2 CROWN JEWEL — 8TH FAMILY `Cpl_n4e1_n5e1(1998)` (`1,248` UNFILTERED WORDS):
    Over EVERY `[OrderedFieldK K]`, `W_CplN4N5` / `B_CplN4N5` are `P_d`-sound and satisfy
    EXACT `r_K = 3 < 4 = r_+ = r_NFA` (closing the 8th family decisively as Side A)! -/
theorem theorem_CplN4E1N5E1_exact_rK_3_vs_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utCplN4E1N5E1.isClosed 0 = true ∧
    utCplN4E1N5E1.astSize = 82 ∧
    (∀ w, B_CplN4N5 w ↔ W_CplN4N5 (invWord w)) ∧
    (∀ w, W_CplN4N5 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_CplN4N5 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_CplN4N5 B_CplN4N5) ∧
    SignedPromiseCertifies (fam8Rep3 K) W_CplN4N5 B_CplN4N5 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_CplN4N5 B_CplN4N5) ∧
    NonNegPromiseCertifies (nfaToNonNeg K fam8NFA4) W_CplN4N5 B_CplN4N5 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_CplN4N5 B_CplN4N5) ∧
    NFAPromiseCertifies fam8NFA4 W_CplN4N5 B_CplN4N5 := by
  have hlb := theorem_H7E2_universal_lower_bounds K W_CplN4N5 B_CplN4N5 fam8H7U fam8H7V h7_W_in_CplN4N5 h7_B_in_CplN4N5
  have hnfa : NFAPromiseCertifies fam8NFA4 W_CplN4N5 B_CplN4N5 := by
    constructor
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointPair_sound m4_11 fam8PairOpNat (List.all_eq_true.mp (fam8Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      exact (evalNfa4Nat_iff m4_11 (fun k => (fam8PairOpNat k).2) (unpack55Word v) hpd.1).mp hc.2.2.2.1
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointPair_sound m4_11 fam8PairOpNat (List.all_eq_true.mp (fam8Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff m4_11 (fun k => (fam8PairOpNat k).2) (invWordNat (unpack55Word v)) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2.2.2.2] at ht; cases ht
  refine ⟨utCplN4E1N5E1_isClosed, utCplN4E1N5E1_astSize, CplN4N5_inv_iff, ?_, ?_, hlb.1, ?_, hlb.2.1,
    theorem_nfa_compiles_to_nonneg K fam8NFA4 W_CplN4N5 B_CplN4N5 hnfa, hlb.2.2, hnfa⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointPair_sound m4_11 fam8PairOpNat (List.all_eq_true.mp (fam8Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointPair_sound m4_11 fam8PairOpNat (List.all_eq_true.mp (fam8Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩
  · constructor
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointPair_sound m4_11 fam8PairOpNat (List.all_eq_true.mp (fam8Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      unfold fam8Rep3 fam8MatOp
      rw [intMat3Rep_eval_decWord K (fun k => (fam8PairOpNat k).1) (unpack55Word v) hpd.1]
      exact OrderedFieldK.intCast_ne_zero_of_ne_zero (intNeZero_true hc.2.1)
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointPair_sound m4_11 fam8PairOpNat (List.all_eq_true.mp (fam8Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      unfold fam8Rep3 fam8MatOp
      rw [← decWord_invWordNat hpd.1,
          intMat3Rep_eval_decWord K (fun k => (fam8PairOpNat k).1) (invWordNat (unpack55Word v)) (invWordNat_ge_one hpd.1),
          intEqZero_true hc.2.2.1]
      rfl



-- ============================================================================
-- SECTION 7: MASTER THEOREM (`track58e_master`)
-- ============================================================================

/-- `[机证]` SPRINT 58E MASTER THEOREM:
    Simultaneously certifies over EVERY `[OrderedFieldK K]`:
    1. Pillar 1 (`Cpl_H7jK1_n4e1(1959)`, `1,382` unfiltered words): EXACT `r_K = 3 < 4 = r_+ = r_NFA`
       (decisively refuting gap-2 on `Cpl_H7jK1_n4e1`), AND constructive resolution showing `cplH7NFA4`
       achieves `¬ HasBoolRankLe2` on `.pos 164` and `.pos 52` inside 4 states;
    2. Pillar 2 (`Cpl_n4e1_n5e1(1998)`, `1,248` unfiltered words): EXACT `r_K = 3 < 4 = r_+ = r_NFA`
       (closing the 8th family decisively as Side A via our `max_digits = 11` `M_3(Z)` WFA3 with
       explicit rank-2 left-kernel collapse on `M[123]`). -/
theorem track58e_master (K : Type) [OrderedFieldK K] :
    (utCplH7jK1N4E1.isClosed 0 = true ∧
      utCplH7jK1N4E1.astSize = 47 ∧
      (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_CplH7jK1 B_CplH7jK1) ∧
      SignedPromiseCertifies (cplH7Rep3 K) W_CplH7jK1 B_CplH7jK1 ∧
      (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_CplH7jK1 B_CplH7jK1) ∧
      NonNegPromiseCertifies (nfaToNonNeg K cplH7NFA4) W_CplH7jK1 B_CplH7jK1 ∧
      (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_CplH7jK1 B_CplH7jK1) ∧
      NFAPromiseCertifies cplH7NFA4 W_CplH7jK1 B_CplH7jK1 ∧
      ¬ HasBoolRankLe2 (fun u v => cplH7NFA4.trans u (.pos 164) v) ∧
      ¬ HasBoolRankLe2 (fun u v => cplH7NFA4.trans u (.pos 52) v)) ∧
    (utCplN4E1N5E1.isClosed 0 = true ∧
      utCplN4E1N5E1.astSize = 82 ∧
      (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_CplN4N5 B_CplN4N5) ∧
      SignedPromiseCertifies (fam8Rep3 K) W_CplN4N5 B_CplN4N5 ∧
      (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_CplN4N5 B_CplN4N5) ∧
      NonNegPromiseCertifies (nfaToNonNeg K fam8NFA4) W_CplN4N5 B_CplN4N5 ∧
      (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_CplN4N5 B_CplN4N5) ∧
      NFAPromiseCertifies fam8NFA4 W_CplN4N5 B_CplN4N5) := by
  have hp1 := theorem_CplH7jK1_exact_rK_3_vs_rplus_rNFA_4 K
  have hx64 := theorem_CplH7jK1_X64_rank3_in_4_states
  have hp2 := theorem_CplN4E1N5E1_exact_rK_3_vs_rplus_rNFA_4 K
  exact ⟨
    ⟨hp1.1, hp1.2.1, hp1.2.2.2.2.2.1, hp1.2.2.2.2.2.2.1,
     hp1.2.2.2.2.2.2.2.1, hp1.2.2.2.2.2.2.2.2.1, hp1.2.2.2.2.2.2.2.2.2.1, hp1.2.2.2.2.2.2.2.2.2.2,
     hx64.2.2.1, hx64.2.2.2⟩,
    ⟨hp2.1, hp2.2.1, hp2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.1,
     hp2.2.2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.2.2.2.2⟩
  ⟩

end Track58E
