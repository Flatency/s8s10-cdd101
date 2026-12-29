/-!
# Sprint 67E2 Pillar 3: Formal Certification of the `e5` `K_4`-Overtake Phenomenon (`m = 4 -> m = 5`)
#   `ZeroC_k7_d8_e5(12161)` (`42`c / `51` AST, `W = 2,412` / `4,824` Unfiltered Words, `0` RationalNet Diffs)
#   Pure-Kernel Lean 4.24.0 (`Init`-Only, Zero Extra Dependencies)

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  clean standard Lean foundations.
* **EXACT `m = 4 -> m = 5` PHASE BOUNDARY (`K_4` Overtakes `1^(m+1)`)**:
  - At `m = 4` (`ZeroC_k6_d7_e4(6734)`, Atlas #28), `EmThreeFactorObsSchema 4` (`1^5`) activates at `W = 1,468`
    while `has_K4 = False` (`omega = 3 < 4 = r_K = r_+ = r_NFA`).
  - At `m = 5` (`ZeroC_k7_d8_e5(12161)`), `K_4` clique birth **overtakes** `EmThreeFactorObsSchema 5` (`1^6`)
    by `delta_W = +553` positive words (`+2,524` FIFO steps):
    1. **Pre-`1^6` `K_4` Clique (`W = 1,859`, `step = 9,637`)**: upper-triangular `K_4 = [0, 1203, 2236, 5291]`
       (`4` diag `W`-words + `6` upper-tri `B`-words) ALREADY forces `4 <= r_K(K)` over EVERY `[FieldK K]`
       and `4 <= r_K <= r_+ <= r_NFA` over EVERY `[OrderedFieldK K]` via `DirectedTriangularKmSchema 4`!
    2. **Independent `1^6` Obstruction (`W = 2,412`, `step = 12,161`)**: `28 / 28` `EmThreeFactorObsSchema 5`
       witness (`13 W + 15 B`, `mid = [1, 1, 1, 1, 1, 1, 47, -41]`) INDEPENDENTLY forces `4 <= r_K(K)`
       over EVERY `[FieldK K]` and `4 <= r_K <= r_+ <= r_NFA` over EVERY `[OrderedFieldK K]`!
-/

namespace Track67E2E5K4Overtake

-- ============================================================================
-- SECTION 1-3: EXACT STACK SEMANTICS, LINEAR/NFA RANKS & UNIVERSAL `K_m` META-THEOREMS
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

def UTerm.astSize : UTerm → Nat
  | .var _ => 1
  | .lam b => 1 + b.astSize
  | .app f a => 1 + f.astSize + a.astSize


-- ============================================================================
-- SECTION 3: UNIVERSAL ARBITRARY-`m` HANKEL & `K_m` CLIQUE RANK LOWER BOUNDS
--   OVER EVERY `[FieldK K]` AND EVERY `[OrderedFieldK K]`
-- ============================================================================

/-- Reversal permutation `i ↦ m - 1 - i` on `Fin m`. -/
def revFin (m : Nat) (i : Fin m) : Fin m :=
  ⟨m - 1 - i.val, by have := i.isLt; omega⟩

/-- `[机证]` Lower-triangular `m x m` Hankel rank lower bound over EVERY `[FieldK K]`:
    if `dot (f i) (g i) ≠ 0` and `dot (f i) (g j) = 0` for all `j < i`, then `m ≤ r`. -/
theorem FieldK.lower_triangular_mxm_dim_ge {K : Type} [FieldK K] (r m : Nat)
    (f g : Fin m → Fin r → K)
    (hdiag : ∀ i : Fin m, FieldK.dot (f i) (g i) ≠ FieldK.zero)
    (hlower : ∀ i j : Fin m, j.val < i.val → FieldK.dot (f i) (g j) = FieldK.zero) :
    m ≤ r := by
  exact FieldK.triangular_mxm_dim_ge r m
    (fun i => f (revFin m i)) (fun j => g (revFin m j))
    (fun i => hdiag (revFin m i))
    (fun i j hij => hlower (revFin m i) (revFin m j) (by
      dsimp only [revFin]
      have hi := i.isLt; have hj := j.isLt; omega))

/-- `[机证]` Permuted-triangular `m x m` Hankel rank lower bound over EVERY `[FieldK K]`:
    for ANY index ordering `σ : Fin m → Fin m`, if `(f (σ i), g (σ j))` is upper-triangular
    with nonzero diagonal, then `m ≤ r`. -/
theorem FieldK.permuted_triangular_mxm_dim_ge {K : Type} [FieldK K] (r m : Nat)
    (σ : Fin m → Fin m) (f g : Fin m → Fin r → K)
    (hdiag : ∀ i : Fin m, FieldK.dot (f (σ i)) (g (σ i)) ≠ FieldK.zero)
    (hupper : ∀ i j : Fin m, i.val < j.val → FieldK.dot (f (σ i)) (g (σ j)) = FieldK.zero) :
    m ≤ r :=
  FieldK.triangular_mxm_dim_ge r m (fun i => f (σ i)) (fun j => g (σ j)) hdiag hupper

/-- `[机证]` Sharp dual zero-diagonal strictly-upper Hankel rank lower bound over EVERY `[FieldK K]`:
    if `dot (f i) (g j) = 0` for all `j ≤ i` (including zero diagonal!) and `dot (f i) (g (i+1)) ≠ 0`
    on the superdiagonal (`i < m - 1`), then `m - 1 ≤ r`. -/
theorem FieldK.strict_upper_zero_diag_dim_ge {K : Type} [FieldK K] (r m : Nat)
    (f g : Fin m → Fin r → K)
    (hzero : ∀ i j : Fin m, j.val ≤ i.val → FieldK.dot (f i) (g j) = FieldK.zero)
    (hsup : ∀ i : Fin (m - 1),
      FieldK.dot (f ⟨i.val, by have := i.isLt; omega⟩) (g ⟨i.val + 1, by have := i.isLt; omega⟩) ≠ FieldK.zero) :
    m - 1 ≤ r := by
  exact FieldK.lower_triangular_mxm_dim_ge r (m - 1)
    (fun i => f ⟨i.val, by have := i.isLt; omega⟩)
    (fun j => g ⟨j.val + 1, by have := j.isLt; omega⟩)
    (fun i => hsup i)
    (fun i j hji => hzero ⟨i.val, by have := i.isLt; omega⟩ ⟨j.val + 1, by have := j.isLt; omega⟩ (by
      dsimp only; omega))

/-- Directed upper-triangular `m`-clique witness in `(W_pos, B_neg)`:
    `W_pos (u i ++ v i)` for all `i < m` and `B_neg (u i ++ v j)` for all `i < j < m`. -/
structure DirectedUpperKmSchema (m : Nat) (W_pos B_neg : Word → Prop) where
  u : Fin m → Word
  v : Fin m → Word
  hdiag : ∀ i : Fin m, W_pos (u i ++ v i)
  hupper : ∀ i j : Fin m, i.val < j.val → B_neg (u i ++ v j)

/-- Directed lower-triangular `m`-clique witness in `(W_pos, B_neg)`:
    `W_pos (u i ++ v i)` for all `i < m` and `B_neg (u i ++ v j)` for all `j < i < m`. -/
structure DirectedLowerKmSchema (m : Nat) (W_pos B_neg : Word → Prop) where
  u : Fin m → Word
  v : Fin m → Word
  hdiag : ∀ i : Fin m, W_pos (u i ++ v i)
  hlower : ∀ i j : Fin m, j.val < i.val → B_neg (u i ++ v j)

/-- Unified directed triangular `m`-clique schema (either upper-triangular or lower-triangular). -/
inductive DirectedTriangularKmSchema (m : Nat) (W_pos B_neg : Word → Prop) where
  | upper (s : DirectedUpperKmSchema m W_pos B_neg)
  | lower (s : DirectedLowerKmSchema m W_pos B_neg)

/-- Reversing the vertex order converts any `DirectedLowerKmSchema m` into a `DirectedUpperKmSchema m`. -/
def DirectedLowerKmSchema.toUpper {m : Nat} {W_pos B_neg : Word → Prop}
    (s : DirectedLowerKmSchema m W_pos B_neg) : DirectedUpperKmSchema m W_pos B_neg where
  u := fun i => s.u (revFin m i)
  v := fun j => s.v (revFin m j)
  hdiag := fun i => s.hdiag (revFin m i)
  hupper := fun i j hij => s.hlower (revFin m i) (revFin m j) (by
    dsimp only [revFin]
    have hi := i.isLt; have hj := j.isLt; omega)

def DirectedTriangularKmSchema.toUpper {m : Nat} {W_pos B_neg : Word → Prop} :
    DirectedTriangularKmSchema m W_pos B_neg → DirectedUpperKmSchema m W_pos B_neg
  | .upper s => s
  | .lower s => s.toUpper

/-- `[机证]` UNIVERSAL `K_m` CLIQUE RANK-LOWER-BOUND META-THEOREM (`∀ m : Nat, ∀ [FieldK K]`):
    For ARBITRARY `m : Nat` and EVERY field `K` (characteristic `0` AND every finite characteristic `F_p`),
    ANY promise problem `(W_pos, B_neg)` containing a directed upper- or lower-triangular `m`-clique
    unconditionally forces `m ≤ r_K(K)` and `m ≤ r_NFA`! -/
theorem theorem_universal_Km_clique_forces_rK_ge_m_every_field (K : Type) [FieldK K] (m : Nat)
    (W_pos B_neg : Word → Prop) (hK : DirectedTriangularKmSchema m W_pos B_neg) :
    (∀ r : Nat, r < m → ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_pos B_neg) ∧
    (∀ r : Nat, r < m → ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_pos B_neg) := by
  let s := hK.toUpper
  exact theorem_triangular_Km_rank_ge_m K m W_pos B_neg s.u s.v s.hdiag s.hupper

/-- `[机证]` UNIVERSAL `K_m` ORDERED-FIELD RANK HIERARCHY BOUND (`∀ m : Nat, ∀ [OrderedFieldK K]`):
    Over EVERY `[OrderedFieldK K]`, any `DirectedTriangularKmSchema m` forces `m ≤ r_K ≤ r_+ ≤ r_NFA`. -/
theorem theorem_universal_Km_clique_forces_all_ranks_ge_m (K : Type) [OrderedFieldK K] (m : Nat)
    (W_pos B_neg : Word → Prop) (hK : DirectedTriangularKmSchema m W_pos B_neg) :
    (∀ r : Nat, r < m → ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_pos B_neg) ∧
    (∀ r : Nat, r < m → ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_pos B_neg) ∧
    (∀ r : Nat, r < m → ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_pos B_neg) := by
  have hb := theorem_universal_Km_clique_forces_rK_ge_m_every_field K m W_pos B_neg hK
  exact ⟨hb.1, fun r hr nn hc => hb.1 r hr nn.rep hc, hb.2⟩

/-- `[机证]` UNIVERSAL SINGLE-WORD `(m - 1) → m` RANK-CLIFF META-THEOREM (`∀ m : Nat, ∀ [OrderedFieldK K]`):
    If `(W_pre, B_pre)` contains a `DirectedTriangularKmSchema (m - 1)` and an `(m - 1)`-state NFA `A_pre`
    (fixing `m - 1 = r_K = r_+ = r_NFA`), and adjoining a single word `w_cliff` completes a
    `DirectedTriangularKmSchema m`, then the post-cliff problem satisfies `m ≤ r_K ≤ r_+ ≤ r_NFA`! -/
theorem theorem_universal_single_word_Km_cliff (K : Type) [OrderedFieldK K] (m : Nat)
    (W_pre B_pre W_post B_post : Word → Prop) (w_cliff : Word)
    (hW_ext : ∀ w, W_post w ↔ W_pre w ∨ w = w_cliff)
    (hB_ext : ∀ w, B_post w ↔ B_pre w ∨ w = invWord w_cliff)
    (hPreK : DirectedTriangularKmSchema (m - 1) W_pre B_pre)
    (A_pre : PromiseSafeNFA (m - 1))
    (hA_pre : NFAPromiseCertifies A_pre W_pre B_pre)
    (hPostK : DirectedTriangularKmSchema m W_post B_post) :
    (∀ w, W_post w ↔ W_pre w ∨ w = w_cliff) ∧
    (∀ w, B_post w ↔ B_pre w ∨ w = invWord w_cliff) ∧
    (∀ r < m - 1, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_pre B_pre) ∧
    SignedPromiseCertifies (nfaToNonNeg K A_pre).rep W_pre B_pre ∧
    (∀ r < m - 1, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_pre B_pre) ∧
    NonNegPromiseCertifies (nfaToNonNeg K A_pre) W_pre B_pre ∧
    (∀ r < m - 1, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_pre B_pre) ∧
    NFAPromiseCertifies A_pre W_pre B_pre ∧
    (∀ r < m, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_post B_post) ∧
    (∀ r < m, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_post B_post) ∧
    (∀ r < m, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_post B_post) := by
  have hpre := theorem_universal_Km_clique_forces_all_ranks_ge_m K (m - 1) W_pre B_pre hPreK
  have hnn := theorem_nfa_compiles_to_nonneg K A_pre W_pre B_pre hA_pre
  have hpost := theorem_universal_Km_clique_forces_all_ranks_ge_m K m W_post B_post hPostK
  exact ⟨hW_ext, hB_ext, hpre.1, hnn, hpre.2.1, hnn, hpre.2.2, hA_pre, hpost.1, hpost.2.1, hpost.2.2⟩

/-- Pure-kernel soundness bridge from `checkTriangularKm m u v = true` to `P_d`-soundness
    and `DirectedUpperKmSchema m (WposTri u v) (BnegTri u v)`. -/
theorem certify_triangular_Km_every_field (K : Type) [FieldK K] {m : Nat} (u v : Fin m → Word)
    (hcheck : checkTriangularKm m u v = true) :
    (∀ w, WposTri u v w → ValidWord w ∧ inPd w) ∧
    (∀ w, BnegTri u v w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r : Nat, r < m → ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep (WposTri u v) (BnegTri u v)) ∧
    (∀ r : Nat, r < m → ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A (WposTri u v) (BnegTri u v)) := by
  have hall := checkAllFin_true hcheck
  have hW : ∀ w, WposTri u v w → ValidWord w ∧ inPd w := by
    rintro w ⟨i, rfl⟩
    have hi := hall i
    simp only [Bool.and_eq_true] at hi
    exact ⟨validWord_of_bool hi.1.1, inPd_of_isInPdBool hi.1.2⟩
  have hB : ∀ w, BnegTri u v w → ValidWord w ∧ ¬ inPd w := by
    rintro w ⟨i, j, hij, rfl⟩
    have hi := hall i
    simp only [Bool.and_eq_true] at hi
    have hj := checkAllFin_true hi.2 j
    simp only [hij, ite_true, Bool.and_eq_true] at hj
    exact ⟨validWord_of_bool hj.1, not_inPd_of_isNotInPdBool hj.2⟩
  let sch : DirectedTriangularKmSchema m (WposTri u v) (BnegTri u v) :=
    .upper ⟨u, v, fun i => ⟨i, rfl⟩, fun i j hij => ⟨i, j, hij, rfl⟩⟩
  have hlb := theorem_universal_Km_clique_forces_rK_ge_m_every_field K m (WposTri u v) (BnegTri u v) sch
  exact ⟨hW, hB, hlb.1, hlb.2⟩

-- ============================================================================

-- ============================================================================
-- SECTION 4: UNIVERSAL `EmThreeFactorObsSchema m` (`1^(m+1)`) OBSTRUCTION OVER EVERY `[FieldK K]`
-- ============================================================================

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


-- ============================================================================
-- SECTION 6 (PILLAR 3): UNIVERSAL ALGEBRAIC DORMANT-VS-ACTIVE `e_m` DICHOTOMY
--   Over EVERY `[FieldK K]` and EVERY `m : Nat` (`1^(m+1)` factor-peeling schema!)
-- ============================================================================

theorem mem_replicate_eq {α : Type} (x : α) : ∀ (n : Nat) (y : α), y ∈ List.replicate n x → y = x
  | 0, _, h => by cases h
  | n + 1, y, h => by
      cases h with
      | head => rfl
      | tail _ hrest => exact mem_replicate_eq x n y hrest

/-- Universal parametric `e_m`-induced 3-factor `1^(m+1)` non-invertibility schema
    for ARBITRARY `m : Nat` (instantiates `m = 2` -> `1^3` of Atlas #20, `m = 3` -> `1^4` of Atlas #22,
    and every higher `m >= 4` uniformly!). -/
structure EmThreeFactorObsSchema (m : Nat) (W B : Word → Prop) where
  u : Fin 3 → Word
  v : Fin 3 → Word
  hdiag : ∀ i : Fin 3, W (u i ++ v i)
  hupper : ∀ i j : Fin 3, i.val < j.val → B (u i ++ v j)
  m1 : Word
  m2 : Word
  m3 : Word
  pre : Word
  tail : Word
  hann : ∀ i : Fin 3, B (u i ++ ((List.replicate (m + 1) m1 ++ [m2, m3]).flatten ++ tail))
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

/-- `[机证]` PILLAR 3 UNIVERSAL `e_m` (`∀ m : Nat`) 3-FACTOR RANK-4 THEOREM OVER EVERY `[FieldK K]`:
    For EVERY `m : Nat` and EVERY field `[FieldK K]` (characteristic `0` AND every finite characteristic!),
    ANY promise language `(W, B)` containing an `EmThreeFactorObsSchema m W B`
    UNCONDITIONALLY forces `r_K >= 4`! -/
theorem theorem_general_em_3factor_obs_forces_rK_ge_4_every_field
    (K : Type) [FieldK K] (m : Nat) (W B : Word → Prop)
    (S : EmThreeFactorObsSchema m W B) :
    ∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B := by
  have hfs : ∀ f ∈ (List.replicate (m + 1) S.m1 ++ [S.m2, S.m3]),
      ∃ (um vm : Fin 3 → Word),
        (∀ i : Fin 3, W ((um i ++ f) ++ vm i)) ∧
        (∀ i j : Fin 3, i.val < j.val → B ((um i ++ f) ++ vm j)) := by
    intro f hf
    rcases List.mem_append.mp hf with hrep | htail
    · have heq : f = S.m1 := mem_replicate_eq S.m1 (m + 1) f hrep
      subst heq; exact ⟨S.p1, S.q1, S.hdiag1, S.hupper1⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
      rcases htail with rfl | rfl
      · exact ⟨S.p2, S.q2, S.hdiag2, S.hupper2⟩
      · exact ⟨S.p3, S.q3, S.hdiag3, S.hupper3⟩
  exact theorem_general_factor_list_obs_forces_rK_gt_r K 3 W B S.u S.v S.hdiag S.hupper
    (List.replicate (m + 1) S.m1 ++ [S.m2, S.m3]) S.pre S.tail S.hann S.hpre hfs

/-- Corollary over EVERY `[OrderedFieldK K]`: `EmThreeFactorObsSchema m W B` forces `4 <= r_K <= r_+ <= r_NFA`. -/
theorem theorem_general_em_3factor_obs_forces_all_ranks_ge_4
    (K : Type) [OrderedFieldK K] (m : Nat) (W B : Word → Prop)
    (S : EmThreeFactorObsSchema m W B) :
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B) := by
  have h4 := theorem_general_em_3factor_obs_forces_rK_ge_4_every_field K m W B S
  exact ⟨h4,
    fun r hr nn hcert => h4 r hr nn.rep hcert,
    fun r hr A hA => h4 r hr (nfaToNonNeg K A).rep (theorem_nfa_compiles_to_nonneg K A W B hA)⟩


-- ============================================================================
-- SECTION 5: UNIVERSAL `K_4`-OVERTAKE COEXISTENCE META-THEOREM (`∀ m : Nat, ∀ [FieldK K]`)
-- ============================================================================

/-- Pure-kernel `P_d`-soundness checker for all `28` witness words (`13 W + 15 B`) of
    `EmThreeFactorObsSchema m`! -/
def checkEmObs (m : Nat) (u v p1 q1 p2 q2 p3 q3 : Fin 3 → Word) (m1 m2 m3 pre tail : Word) : Bool :=
  let mid := (List.replicate (m + 1) m1 ++ [m2, m3]).flatten
  checkTriangularKm 3 u v &&
  checkAllFin 3 (fun i => validWordBool (u i ++ (mid ++ tail)) && isNotInPdBool (u i ++ (mid ++ tail))) &&
  validWordBool (pre ++ tail) && isInPdBool (pre ++ tail) &&
  checkTriangularKm 3 (fun i => p1 i ++ m1) q1 &&
  checkTriangularKm 3 (fun i => p2 i ++ m2) q2 &&
  checkTriangularKm 3 (fun i => p3 i ++ m3) q3

/-- Positive witness language (`13` words) of an `EmThreeFactorObsSchema m` tuple. -/
def WposEmObs (u v p1 q1 p2 q2 p3 q3 : Fin 3 → Word) (m1 m2 m3 pre tail : Word) (w : Word) : Prop :=
  WposTri u v w ∨
  w = pre ++ tail ∨
  WposTri (fun i => p1 i ++ m1) q1 w ∨
  WposTri (fun i => p2 i ++ m2) q2 w ∨
  WposTri (fun i => p3 i ++ m3) q3 w

/-- Negative witness language (`15` words) of an `EmThreeFactorObsSchema m` tuple. -/
def BnegEmObs (m : Nat) (u v p1 q1 p2 q2 p3 q3 : Fin 3 → Word) (m1 m2 m3 tail : Word) (w : Word) : Prop :=
  let mid := (List.replicate (m + 1) m1 ++ [m2, m3]).flatten
  BnegTri u v w ∨
  (∃ i : Fin 3, w = u i ++ (mid ++ tail)) ∨
  BnegTri (fun i => p1 i ++ m1) q1 w ∨
  BnegTri (fun i => p2 i ++ m2) q2 w ∨
  BnegTri (fun i => p3 i ++ m3) q3 w

/-- Pure-kernel soundness bridge from `checkEmObs = true` to `P_d`-soundness AND `EmThreeFactorObsSchema m`! -/
theorem certify_emObs_every_field (K : Type) [FieldK K] (m : Nat)
    (u v p1 q1 p2 q2 p3 q3 : Fin 3 → Word) (m1 m2 m3 pre tail : Word)
    (hcheck : checkEmObs m u v p1 q1 p2 q2 p3 q3 m1 m2 m3 pre tail = true) :
    (∀ w, WposEmObs u v p1 q1 p2 q2 p3 q3 m1 m2 m3 pre tail w → ValidWord w ∧ inPd w) ∧
    (∀ w, BnegEmObs m u v p1 q1 p2 q2 p3 q3 m1 m2 m3 tail w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r,
      ¬ SignedPromiseCertifies rep
          (WposEmObs u v p1 q1 p2 q2 p3 q3 m1 m2 m3 pre tail)
          (BnegEmObs m u v p1 q1 p2 q2 p3 q3 m1 m2 m3 tail)) := by
  unfold checkEmObs at hcheck
  simp only [Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨huv, hann⟩, hpreV⟩, hpreP⟩, hp1⟩, hp2⟩, hp3⟩
  have c_uv := certify_triangular_Km_every_field K u v huv
  have c_p1 := certify_triangular_Km_every_field K (fun i => p1 i ++ m1) q1 hp1
  have c_p2 := certify_triangular_Km_every_field K (fun i => p2 i ++ m2) q2 hp2
  have c_p3 := certify_triangular_Km_every_field K (fun i => p3 i ++ m3) q3 hp3
  have hW : ∀ w, WposEmObs u v p1 q1 p2 q2 p3 q3 m1 m2 m3 pre tail w → ValidWord w ∧ inPd w := by
    intro w hw
    rcases hw with h | rfl | h | h | h
    · exact c_uv.1 w h
    · exact ⟨validWord_of_bool hpreV, inPd_of_isInPdBool hpreP⟩
    · exact c_p1.1 w h
    · exact c_p2.1 w h
    · exact c_p3.1 w h
  have hB : ∀ w, BnegEmObs m u v p1 q1 p2 q2 p3 q3 m1 m2 m3 tail w → ValidWord w ∧ ¬ inPd w := by
    intro w hw
    rcases hw with h | ⟨i, rfl⟩ | h | h | h
    · exact c_uv.2.1 w h
    · have hi := checkAllFin_true hann i
      simp only [Bool.and_eq_true] at hi
      exact ⟨validWord_of_bool hi.1, not_inPd_of_isNotInPdBool hi.2⟩
    · exact c_p1.2.1 w h
    · exact c_p2.2.1 w h
    · exact c_p3.2.1 w h
  let S : EmThreeFactorObsSchema m
      (WposEmObs u v p1 q1 p2 q2 p3 q3 m1 m2 m3 pre tail)
      (BnegEmObs m u v p1 q1 p2 q2 p3 q3 m1 m2 m3 tail) := {
    u := u, v := v
    hdiag := fun i => Or.inl ⟨i, rfl⟩
    hupper := fun i j hij => Or.inl ⟨i, j, hij, rfl⟩
    m1 := m1, m2 := m2, m3 := m3, pre := pre, tail := tail
    hann := fun i => Or.inr (Or.inl ⟨i, rfl⟩)
    hpre := Or.inr (Or.inl rfl)
    p1 := p1, q1 := q1
    hdiag1 := fun i => Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))
    hupper1 := fun i j hij => Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩))
    p2 := p2, q2 := q2
    hdiag2 := fun i => Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))
    hupper2 := fun i j hij => Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩)))
    p3 := p3, q3 := q3
    hdiag3 := fun i => Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))
    hupper3 := fun i j hij => Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hij, rfl⟩)))
  }
  exact ⟨hW, hB, theorem_general_em_3factor_obs_forces_rK_ge_4_every_field K m _ _ S⟩

/-- Monotonicity of `DirectedTriangularKmSchema m` under promise-problem inclusion. -/
def DirectedTriangularKmSchema.mono {m : Nat} {W1 B1 W2 B2 : Word → Prop}
    (hW : ∀ w, W1 w → W2 w) (hB : ∀ w, B1 w → B2 w)
    (s : DirectedTriangularKmSchema m W1 B1) : DirectedTriangularKmSchema m W2 B2 :=
  let u := s.toUpper
  .upper ⟨u.u, u.v, fun i => hW _ (u.hdiag i), fun i j hij => hB _ (u.hupper i j hij)⟩

/-- Monotonicity of `EmThreeFactorObsSchema m` under promise-problem inclusion. -/
def EmThreeFactorObsSchema.mono {m : Nat} {W1 B1 W2 B2 : Word → Prop}
    (hW : ∀ w, W1 w → W2 w) (hB : ∀ w, B1 w → B2 w)
    (s : EmThreeFactorObsSchema m W1 B1) : EmThreeFactorObsSchema m W2 B2 where
  u := s.u; v := s.v; hdiag := fun i => hW _ (s.hdiag i); hupper := fun i j hij => hB _ (s.hupper i j hij)
  m1 := s.m1; m2 := s.m2; m3 := s.m3; pre := s.pre; tail := s.tail
  hann := fun i => hB _ (s.hann i); hpre := hW _ s.hpre
  p1 := s.p1; q1 := s.q1; hdiag1 := fun i => hW _ (s.hdiag1 i); hupper1 := fun i j hij => hB _ (s.hupper1 i j hij)
  p2 := s.p2; q2 := s.q2; hdiag2 := fun i => hW _ (s.hdiag2 i); hupper2 := fun i j hij => hB _ (s.hupper2 i j hij)
  p3 := s.p3; q3 := s.q3; hdiag3 := fun i => hW _ (s.hdiag3 i); hupper3 := fun i j hij => hB _ (s.hupper3 i j hij)

/-- Universal `K_4`-overtake coexistence schema: `(W_pre, B_pre) ⊆ (W_full, B_full)` ALREADY contains
    a directed triangular `K_4` BEFORE `EmThreeFactorObsSchema m` (`1^(m+1)`) activates in `(W_full, B_full)`. -/
structure K4OvertakePhaseSchema (m : Nat) (W_pre B_pre W_full B_full : Word → Prop) where
  hW_sub : ∀ w, W_pre w → W_full w
  hB_sub : ∀ w, B_pre w → B_full w
  hK4_pre : DirectedTriangularKmSchema 4 W_pre B_pre
  hObs_full : EmThreeFactorObsSchema m W_full B_full

/-- `[机证]` UNIVERSAL `K_4`-OVERTAKE COEXISTENCE META-THEOREM (`∀ m : Nat, ∀ [FieldK K]`):
    Whenever a pre-activation prefix `(W_pre, B_pre) ⊆ (W_full, B_full)` ALREADY satisfies
    `DirectedTriangularKmSchema 4` while `(W_full, B_full)` satisfies `EmThreeFactorObsSchema m`,
    over EVERY `[FieldK K]` (char `0` AND every finite characteristic `F_p`):
    1. `(W_pre, B_pre)` ALREADY forces `4 <= r_K(K)` and `4 <= r_NFA` BEFORE `1^(m+1)` activates;
    2. `(W_full, B_full)` satisfies `4 <= r_K(K)` and `4 <= r_NFA` via the lifted `K_4` clique; AND
    3. `(W_full, B_full)` INDEPENDENTLY satisfies `4 <= r_K(K)` via `EmThreeFactorObsSchema m`! -/
theorem theorem_universal_K4_overtake_dual_rK_ge_4_every_field (K : Type) [FieldK K] (m : Nat)
    (W_pre B_pre W_full B_full : Word → Prop)
    (S : K4OvertakePhaseSchema m W_pre B_pre W_full B_full) :
    ((∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_pre B_pre) ∧
     (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_pre B_pre)) ∧
    ((∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_full B_full) ∧
     (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_full B_full)) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_full B_full) := by
  have hpre := theorem_universal_Km_clique_forces_rK_ge_m_every_field K 4 W_pre B_pre S.hK4_pre
  have hfull_k4 := theorem_universal_Km_clique_forces_rK_ge_m_every_field K 4 W_full B_full
    (S.hK4_pre.mono S.hW_sub S.hB_sub)
  have hfull_obs := theorem_general_em_3factor_obs_forces_rK_ge_4_every_field K m W_full B_full S.hObs_full
  exact ⟨hpre, hfull_k4, hfull_obs⟩

/-- `[机证]` UNIVERSAL `K_4`-OVERTAKE ORDERED-FIELD HIERARCHY BOUND (`∀ m : Nat, ∀ [OrderedFieldK K]`):
    Over EVERY `[OrderedFieldK K]`, `4 <= r_K <= r_+ <= r_NFA` ALREADY holds on `(W_pre, B_pre)` AND
    holds via BOTH independent mechanisms on `(W_full, B_full)`! -/
theorem theorem_universal_K4_overtake_all_ranks_ge_4 (K : Type) [OrderedFieldK K] (m : Nat)
    (W_pre B_pre W_full B_full : Word → Prop)
    (S : K4OvertakePhaseSchema m W_pre B_pre W_full B_full) :
    ((∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_pre B_pre) ∧
     (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_pre B_pre) ∧
     (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_pre B_pre)) ∧
    ((∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_full B_full) ∧
     (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_full B_full) ∧
     (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_full B_full)) := by
  have hpre := theorem_universal_Km_clique_forces_all_ranks_ge_m K 4 W_pre B_pre S.hK4_pre
  have hfull := theorem_general_em_3factor_obs_forces_all_ranks_ge_4 K m W_full B_full S.hObs_full
  exact ⟨hpre, hfull⟩

-- ============================================================================
-- SECTION 6: FORMAL `e5` `K_4`-OVERTAKE CERTIFICATION ON `ZeroC_k7_d8_e5(12161)`
--   (`42`c / `51` AST, `0` RationalNet Diffs: `K_4` at `W = 1,859 / st = 9,637`
--    OVERTAKES `EmThreeFactorObsSchema 5` (`1^6`) at `W = 2,412 / st = 12,161`
--    BY `delta_W = +553` WORDS / `delta_steps = +2,524` FIFO STEPS!)
-- ============================================================================

def utDriverL8 : UTerm :=
  .lam (.app (.app (.app (.app (.app (.app (.app (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0))

def utZc7E5Body : UTerm :=
  .lam (.lam (.lam (.lam (.lam (.lam (.lam
    (.app (.lam (.app (.var 0) (.app (.var 0) (.var 6))))
          (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.app (.var 5) (.app (.var 6) (.app (.var 7) (.var 0))))))))
                      (.app (.var 1) (.var 0)))))))))))

/-- Closed zero-Church UTLC term `ZeroC_k7_d8_e5` (`42`c / `51` AST, active-`e5` `m = 5`). -/
def utZeroCK7D8E5 : UTerm := .app utDriverL8 utZc7E5Body

theorem utZeroCK7D8E5_isClosed : utZeroCK7D8E5.isClosed 0 = true := rfl
theorem utZeroCK7D8E5_astSize : utZeroCK7D8E5.astSize = 51 := rfl

/-- Exact 4 prefix words `U[0..3]` of `ZeroC_k7_d8_e5`'s pre-`1^6` upper-triangular `K_4 = [0, 1203, 2236, 5291]` (`W = 1,859`, `step = 9,637`). -/

def e5K4U : Fin 4 → Word
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.pos 126, .pos 95, .neg 94, .neg 103, .pos 1, .pos 94, .neg 41, .neg 48, .neg 54, .neg 62, .neg 71, .neg 77, .neg 82, .pos 1, .pos 77, .pos 71, .pos 62, .pos 54, .pos 48, .pos 41, .neg 81, .neg 102, .neg 142, .neg 164, .neg 190, .neg 225, .neg 270, .neg 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 47, .neg 41, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 82, .pos 77, .pos 71, .pos 62, .pos 54, .pos 48, .pos 41, .neg 94, .neg 103, .neg 146, .pos 1, .pos 103, .pos 94, .neg 95, .neg 126, .neg 198, .pos 1, .pos 126, .pos 95, .neg 94, .neg 103, .pos 1, .pos 94, .neg 41, .neg 48, .neg 54, .neg 62, .neg 71, .neg 77, .neg 82, .pos 1, .pos 77, .pos 71, .pos 62, .pos 54, .pos 48, .pos 41, .neg 81, .neg 102, .neg 166, .neg 279, .neg 337, .neg 402, .neg 488, .neg 1]
  | ⟨3, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 61, .neg 41, .neg 48, .neg 54, .pos 1, .pos 48, .pos 41, .neg 60, .neg 69, .pos 1, .pos 60, .neg 41, .neg 48, .pos 1, .pos 41, .neg 47, .neg 68, .neg 85, .neg 91, .neg 98, .neg 106, .neg 117, .neg 1, .pos 7, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 47, .neg 41, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 82, .pos 77, .pos 71, .pos 62, .pos 54, .pos 48, .pos 41, .neg 94, .neg 103, .neg 146, .pos 1, .pos 103, .pos 94, .neg 95, .neg 126, .neg 424, .pos 1, .pos 126, .pos 95, .neg 94, .neg 103, .pos 1, .pos 94, .neg 41, .neg 48, .neg 54, .neg 62, .neg 71, .neg 77, .neg 82, .pos 1, .pos 77, .pos 71, .pos 62, .pos 54, .pos 48, .pos 41, .neg 81, .neg 102, .neg 166, .neg 618, .neg 748, .neg 900, .neg 1078, .neg 1]
  | ⟨_ + 4, h⟩ => by omega

/-- Exact 4 suffix words `V[0..3]` of `ZeroC_k7_d8_e5`'s pre-`1^6` upper-triangular `K_4 = [0, 1203, 2236, 5291]` (`W = 1,859`, `step = 9,637`). -/

def e5K4V : Fin 4 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4]
  | ⟨1, _⟩ => [.pos 4, .neg 2]
  | ⟨2, _⟩ => [.pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 102, .pos 81, .neg 41, .neg 48, .neg 54, .neg 62, .neg 71, .neg 77, .neg 1, .pos 82, .pos 77, .pos 71, .pos 62, .pos 54, .pos 48, .pos 41, .neg 94, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨3, _⟩ => [.pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 102, .pos 81, .neg 41, .neg 48, .neg 54, .neg 62, .neg 71, .neg 77, .neg 1, .pos 82, .pos 77, .pos 71, .pos 62, .pos 54, .pos 48, .pos 41, .neg 94, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 283, .pos 238, .pos 199, .pos 171, .pos 146, .pos 103, .pos 94, .neg 41, .neg 48, .neg 54, .neg 62, .neg 71, .neg 77, .neg 82, .neg 1, .pos 7, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 41, .neg 47, .neg 1, .pos 68, .pos 47, .neg 41, .neg 1, .pos 48, .pos 41, .neg 60, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 4, h⟩ => by omega

/-- Exact `EmThreeFactorObsSchema 5` (`1^6`, 6-step) witness on `ZeroC_k7_d8_e5(12161)` (`W = 2,412`, `step = 12,161`). -/

def e5ObsU : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 60, .neg 41, .neg 48, .pos 1, .pos 41, .neg 47, .neg 68, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 70, .neg 41, .neg 48, .neg 54, .neg 62, .pos 1, .pos 54, .pos 48, .pos 41, .neg 61, .neg 75, .pos 1, .pos 61, .neg 41, .neg 48, .neg 54, .pos 1, .pos 48, .pos 41, .neg 60, .neg 69, .neg 92, .neg 99, .neg 108, .neg 119, .neg 132, .neg 1, .pos 7, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 60, .neg 41, .neg 48, .pos 1, .pos 41, .neg 47, .neg 68, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1]
  | ⟨_ + 3, h⟩ => by omega

def e5ObsV : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 41, .neg 47, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨1, _⟩ => [.pos 1599, .pos 1340, .pos 1125, .pos 935, .pos 780, .pos 68, .pos 47, .neg 41, .neg 1, .pos 48, .pos 41, .neg 60, .neg 1, .pos 69, .pos 60, .neg 41, .neg 48, .neg 1, .pos 54, .pos 48, .pos 41, .neg 61, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 75, .pos 61, .neg 41, .neg 48, .neg 54, .neg 1, .pos 62, .pos 54, .pos 48, .pos 41, .neg 70, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 80, .pos 70, .neg 41, .neg 48, .neg 54, .neg 62, .neg 1, .pos 71, .pos 62, .pos 54, .pos 48, .pos 41, .neg 76, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 86, .pos 76, .neg 41, .neg 48, .neg 54, .neg 62, .neg 71, .neg 1, .pos 77, .pos 71, .pos 62, .pos 54, .pos 48, .pos 41, .neg 81, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 102, .pos 81, .neg 41, .neg 48, .neg 54, .neg 62, .neg 71, .neg 77, .neg 1, .pos 82, .pos 77, .pos 71, .pos 62, .pos 54, .pos 48, .pos 41, .neg 94, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 103, .pos 94, .neg 95, .neg 646]
  | ⟨2, _⟩ => [.pos 117, .pos 106, .pos 98, .pos 91, .pos 85, .pos 68, .pos 47, .neg 41, .neg 1, .pos 48, .pos 41, .neg 60, .neg 1, .pos 69, .pos 60, .neg 41, .neg 48, .neg 1, .pos 54, .pos 48, .pos 41, .neg 61, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => by omega

def e5ObsM1 : Word := [.pos 1]

def e5ObsM2 : Word := [.pos 47]

def e5ObsM3 : Word := [.neg 41]

def e5ObsPre : Word := [.pos 3, .neg 5]

def e5ObsTail : Word := [.neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]

def e5ObsP1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 7, .neg 2]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 61, .neg 41, .neg 48, .neg 54, .pos 1, .pos 48, .pos 41, .neg 60, .neg 69, .pos 1, .pos 60, .neg 41, .neg 48, .pos 1, .pos 41, .neg 47, .neg 68, .neg 85, .neg 91, .neg 98, .neg 106, .neg 117, .neg 1, .pos 7, .neg 2]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 41, .neg 47, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2]
  | ⟨_ + 3, h⟩ => by omega

def e5ObsQ1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 48, .pos 41, .neg 59, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨1, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 68, .pos 47, .neg 41, .neg 1, .pos 48, .pos 41, .neg 60, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 68, .pos 47, .neg 41, .neg 1, .pos 48, .pos 41, .neg 60, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 132, .pos 119, .pos 108, .pos 99, .pos 92, .pos 69, .pos 60, .neg 41, .neg 48, .neg 1, .pos 54, .pos 48, .pos 41, .neg 61, .neg 1, .pos 75, .pos 61, .neg 41, .neg 48, .neg 54, .neg 1, .pos 62, .pos 54, .pos 48, .pos 41, .neg 70, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => by omega

def e5ObsP2 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 68]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 61, .neg 41, .neg 48, .neg 54, .pos 1, .pos 48, .pos 41, .neg 60, .neg 69, .pos 1, .pos 60, .neg 41, .neg 48, .pos 1, .pos 41, .neg 47, .neg 68, .neg 85, .neg 91, .neg 98, .neg 106, .neg 117, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 68]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 41, .neg 47, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 68]
  | ⟨_ + 3, h⟩ => by omega

def e5ObsQ2 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 41, .neg 1, .pos 48, .pos 41, .neg 60, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 69, .pos 60, .neg 41, .neg 48, .neg 1, .pos 54, .pos 48, .pos 41, .neg 61, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 75, .pos 61, .neg 41, .neg 48, .neg 54, .neg 1, .pos 62, .pos 54, .pos 48, .pos 41, .neg 70, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 80, .pos 70, .neg 41, .neg 48, .neg 54, .neg 62, .neg 1, .pos 71, .pos 62, .pos 54, .pos 48, .pos 41, .neg 76, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 86, .pos 76, .neg 41, .neg 48, .neg 54, .neg 62, .neg 71, .neg 1, .pos 77, .pos 71, .pos 62, .pos 54, .pos 48, .pos 41, .neg 81, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 102, .pos 81, .neg 41, .neg 48, .neg 54, .neg 62, .neg 71, .neg 77, .neg 1, .pos 82, .pos 77, .pos 71, .pos 62, .pos 54, .pos 48, .pos 41, .neg 94, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 103, .pos 94, .neg 95, .neg 779]
  | ⟨1, _⟩ => [.neg 41, .neg 1, .pos 48, .pos 41, .neg 60, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.neg 41, .neg 1, .pos 48, .pos 41, .neg 60, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 132, .pos 119, .pos 108, .pos 99, .pos 92, .pos 69, .pos 60, .neg 41, .neg 48, .neg 1, .pos 54, .pos 48, .pos 41, .neg 61, .neg 1, .pos 75, .pos 61, .neg 41, .neg 48, .neg 54, .neg 1, .pos 62, .pos 54, .pos 48, .pos 41, .neg 70, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => by omega

def e5ObsP3 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 69, .pos 60]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 70, .neg 41, .neg 48, .neg 54, .neg 62, .pos 1, .pos 54, .pos 48, .pos 41, .neg 61, .neg 75, .pos 1, .pos 61, .neg 41, .neg 48, .neg 54, .pos 1, .pos 48, .pos 41, .neg 60, .neg 69, .neg 92, .neg 99, .neg 108, .neg 119, .neg 132, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 69, .pos 60]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 41, .neg 47, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 68, .pos 47, .neg 41, .neg 1, .pos 48, .pos 41, .neg 60, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 69, .pos 60]
  | ⟨_ + 3, h⟩ => by omega

def e5ObsQ3 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 48, .neg 1, .pos 54, .pos 48, .pos 41, .neg 61, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 75, .pos 61, .neg 41, .neg 48, .neg 54, .neg 1, .pos 62, .pos 54, .pos 48, .pos 41, .neg 70, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 80, .pos 70, .neg 41, .neg 48, .neg 54, .neg 62, .neg 1, .pos 71, .pos 62, .pos 54, .pos 48, .pos 41, .neg 76, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 86, .pos 76, .neg 41, .neg 48, .neg 54, .neg 62, .neg 71, .neg 1, .pos 77, .pos 71, .pos 62, .pos 54, .pos 48, .pos 41, .neg 81, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 102, .pos 81, .neg 41, .neg 48, .neg 54, .neg 62, .neg 71, .neg 77, .neg 1, .pos 82, .pos 77, .pos 71, .pos 62, .pos 54, .pos 48, .pos 41, .neg 94, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 103, .pos 94, .neg 95, .neg 536]
  | ⟨1, _⟩ => [.neg 48, .neg 1, .pos 54, .pos 48, .pos 41, .neg 61, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.neg 48, .neg 1, .pos 54, .pos 48, .pos 41, .neg 61, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 154, .pos 134, .pos 121, .pos 109, .pos 100, .pos 75, .pos 61, .neg 41, .neg 48, .neg 54, .neg 1, .pos 62, .pos 54, .pos 48, .pos 41, .neg 70, .neg 1, .pos 80, .pos 70, .neg 41, .neg 48, .neg 54, .neg 62, .neg 1, .pos 71, .pos 62, .pos 54, .pos 48, .pos 41, .neg 76, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => by omega

/-- Pre-`1^6` `K_4` witness promise problem (`W = 1,859`, `step = 9,637`: `4` diag `W` + `6` upper-tri `B`). -/
def W_E5K4 (w : Word) : Prop := WposTri e5K4U e5K4V w
def B_E5K4 (w : Word) : Prop := BnegTri e5K4U e5K4V w

/-- Standalone `EmThreeFactorObsSchema 5` (`1^6`) witness promise problem (`W = 2,412`, `step = 12,161`: `13 W + 15 B`). -/
def W_E5Obs5 (w : Word) : Prop :=
  WposEmObs e5ObsU e5ObsV e5ObsP1 e5ObsQ1 e5ObsP2 e5ObsQ2 e5ObsP3 e5ObsQ3 e5ObsM1 e5ObsM2 e5ObsM3 e5ObsPre e5ObsTail w
def B_E5Obs5 (w : Word) : Prop :=
  BnegEmObs 5 e5ObsU e5ObsV e5ObsP1 e5ObsQ1 e5ObsP2 e5ObsQ2 e5ObsP3 e5ObsQ3 e5ObsM1 e5ObsM2 e5ObsM3 e5ObsTail w

/-- Full `ZeroC_k7_d8_e5(12161)` dual-obstruction witness promise problem (`K_4` ∪ `EmObs(5)`). -/
def W_E5Overtake (w : Word) : Prop := W_E5K4 w ∨ W_E5Obs5 w
def B_E5Overtake (w : Word) : Prop := B_E5K4 w ∨ B_E5Obs5 w

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
/-- Pure-kernel check of all `10` words (`4 W + 6 B`) of `ZeroC_k7_d8_e5`'s pre-`1^6` upper-triangular `K_4 = [0, 1203, 2236, 5291]`. -/
theorem e5K4_check_ok : checkTriangularKm 4 e5K4U e5K4V = true := Eq.refl true

/-- Pure-kernel check of all `28` words (`13 W + 15 B`) of `ZeroC_k7_d8_e5`'s `EmThreeFactorObsSchema 5` (`1^6`) witness. -/
theorem e5Obs5_check_ok :
    checkEmObs 5 e5ObsU e5ObsV e5ObsP1 e5ObsQ1 e5ObsP2 e5ObsQ2 e5ObsP3 e5ObsQ3 e5ObsM1 e5ObsM2 e5ObsM3 e5ObsPre e5ObsTail = true :=
  Eq.refl true
end

/-- Concrete `DirectedTriangularKmSchema 4` on `ZeroC_k7_d8_e5`'s pre-`1^6` `K_4` (`W = 1,859`). -/
def e5K4Schema : DirectedTriangularKmSchema 4 W_E5K4 B_E5K4 :=
  .upper ⟨e5K4U, e5K4V, fun i => ⟨i, rfl⟩, fun i j hij => ⟨i, j, hij, rfl⟩⟩

/-- Concrete `EmThreeFactorObsSchema 5` (`1^6`, 6-step!) on `ZeroC_k7_d8_e5(12161)` (`W = 2,412`). -/
def e5Obs5Schema : EmThreeFactorObsSchema 5 W_E5Obs5 B_E5Obs5 where
  u := e5ObsU; v := e5ObsV
  hdiag := fun i => Or.inl ⟨i, rfl⟩
  hupper := fun i j hij => Or.inl ⟨i, j, hij, rfl⟩
  m1 := e5ObsM1; m2 := e5ObsM2; m3 := e5ObsM3; pre := e5ObsPre; tail := e5ObsTail
  hann := fun i => Or.inr (Or.inl ⟨i, rfl⟩)
  hpre := Or.inr (Or.inl rfl)
  p1 := e5ObsP1; q1 := e5ObsQ1
  hdiag1 := fun i => Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))
  hupper1 := fun i j hij => Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩))
  p2 := e5ObsP2; q2 := e5ObsQ2
  hdiag2 := fun i => Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))
  hupper2 := fun i j hij => Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩)))
  p3 := e5ObsP3; q3 := e5ObsQ3
  hdiag3 := fun i => Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))
  hupper3 := fun i j hij => Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hij, rfl⟩)))

/-- Concrete `K4OvertakePhaseSchema 5` linking pre-`1^6` `K_4` (`W = 1,859`) and `1^6` (`W = 2,412`). -/
def e5OvertakePhaseSchema : K4OvertakePhaseSchema 5 W_E5K4 B_E5K4 W_E5Overtake B_E5Overtake where
  hW_sub := fun _ hw => Or.inl hw
  hB_sub := fun _ hb => Or.inl hb
  hK4_pre := e5K4Schema
  hObs_full := e5Obs5Schema.mono (fun _ hw => Or.inr hw) (fun _ hb => Or.inr hb)

/-- `[机证]` PRE-`1^6` `K_4`-OVERTAKE THEOREM ON `ZeroC_k7_d8_e5` (`W = 1,859`, `step = 9,637`):
    Strictly BEFORE `1^6` activates at `W = 2,412` (`+553w / +2,524st` later!), the upper-triangular
    `K_4 = [0, 1203, 2236, 5291]` is `P_d`-sound and ALREADY unconditionally forces `4 <= r_K(K)`
    and `4 <= r_NFA` over EVERY `[FieldK K]` via `DirectedTriangularKmSchema 4`! -/
theorem theorem_ZeroCK7D8E5_pre16_K4_forces_rK_ge_4_every_field (K : Type) [FieldK K] :
    utZeroCK7D8E5.isClosed 0 = true ∧
    utZeroCK7D8E5.astSize = 51 ∧
    (∀ w, W_E5K4 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_E5K4 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_E5K4 B_E5K4) ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_E5K4 B_E5K4) := by
  have hc := certify_triangular_Km_every_field K e5K4U e5K4V e5K4_check_ok
  exact ⟨utZeroCK7D8E5_isClosed, utZeroCK7D8E5_astSize, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩

/-- `[机证]` INDEPENDENT `EmThreeFactorObsSchema 5` (`1^6`) RANK-4 THEOREM ON `ZeroC_k7_d8_e5(12161)`:
    Over EVERY `[FieldK K]` (char `0` AND every finite characteristic `F_p`), all `28 / 28` words
    of `EmThreeFactorObsSchema 5` (`mid = [1, 1, 1, 1, 1, 1, 47, -41]`) are `P_d`-sound and
    INDEPENDENTLY force `4 <= r_K(K)`! -/
theorem theorem_ZeroCK7D8E5_EmObs5_independently_forces_rK_ge_4_every_field (K : Type) [FieldK K] :
    utZeroCK7D8E5.isClosed 0 = true ∧
    utZeroCK7D8E5.astSize = 51 ∧
    (∀ w, W_E5Obs5 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_E5Obs5 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_E5Obs5 B_E5Obs5) := by
  have hc := certify_emObs_every_field K 5 e5ObsU e5ObsV e5ObsP1 e5ObsQ1 e5ObsP2 e5ObsQ2 e5ObsP3 e5ObsQ3
    e5ObsM1 e5ObsM2 e5ObsM3 e5ObsPre e5ObsTail e5Obs5_check_ok
  exact ⟨utZeroCK7D8E5_isClosed, utZeroCK7D8E5_astSize, hc.1, hc.2.1, hc.2.2⟩

/-- `[机证]` PILLAR 3 CROWN THEOREM — FORMAL `m = 4 -> m = 5` `e5` `K_4`-OVERTAKE CERTIFICATION (EVERY `[FieldK K]`):
    On the closed zero-Church UTLC term `ZeroC_k7_d8_e5(12161)` (`42`c / `51` AST), ALL `38` witness words
    (`10` pre-`1^6` `K_4` words + `28` `EmObs(5)` `1^6` words) are `P_d`-sound, and BOTH:
    1. `K_4 = [0, 1203, 2236, 5291]` ALREADY forces `4 <= r_K(K)` and `4 <= r_NFA` via `DirectedTriangularKmSchema 4`
       strictly BEFORE `1^6` activates (`W = 1,859 < 2,412`), AND
    2. `EmThreeFactorObsSchema 5` (`1^6`) INDEPENDENTLY forces `4 <= r_K(K)` on `(W_E5Obs5, B_E5Obs5)` and
       `(W_E5Overtake, B_E5Overtake)` over EVERY `[FieldK K]`! -/
theorem theorem_Pillar3_ZeroCK7D8E5_E5_K4_Overtake_every_field (K : Type) [FieldK K] :
    utZeroCK7D8E5.isClosed 0 = true ∧
    utZeroCK7D8E5.astSize = 51 ∧
    (∀ w, W_E5Overtake w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_E5Overtake w → ValidWord w ∧ ¬ inPd w) ∧
    ((∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_E5K4 B_E5K4) ∧
     (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_E5K4 B_E5K4)) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_E5Obs5 B_E5Obs5) ∧
    ((∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_E5Overtake B_E5Overtake) ∧
     (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_E5Overtake B_E5Overtake)) := by
  have hk4 := theorem_ZeroCK7D8E5_pre16_K4_forces_rK_ge_4_every_field K
  have hobs := theorem_ZeroCK7D8E5_EmObs5_independently_forces_rK_ge_4_every_field K
  have hdual := theorem_universal_K4_overtake_dual_rK_ge_4_every_field K 5
    W_E5K4 B_E5K4 W_E5Overtake B_E5Overtake e5OvertakePhaseSchema
  refine ⟨utZeroCK7D8E5_isClosed, utZeroCK7D8E5_astSize, ?_, ?_, hdual.1, hobs.2.2.2.2, hdual.2.1⟩
  · intro w hw
    rcases hw with h | h
    · exact hk4.2.2.1 w h
    · exact hobs.2.2.1 w h
  · intro w hw
    rcases hw with h | h
    · exact hk4.2.2.2.1 w h
    · exact hobs.2.2.2.1 w h

/-- `[机证]` PILLAR 3 ORDERED-FIELD CROWN THEOREM (`ZeroC_k7_d8_e5(12161)`, EVERY `[OrderedFieldK K]`):
    Proves `4 <= r_K <= r_+ <= r_NFA` ALREADY on the pre-`1^6` `K_4` sub-problem AND on the full
    dual-obstruction witness `(W_E5Overtake, B_E5Overtake)` over EVERY `[OrderedFieldK K]`! -/
theorem theorem_Pillar3_ZeroCK7D8E5_E5_K4_Overtake_all_ranks_ge_4 (K : Type) [OrderedFieldK K] :
    utZeroCK7D8E5.isClosed 0 = true ∧
    utZeroCK7D8E5.astSize = 51 ∧
    (∀ w, W_E5Overtake w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_E5Overtake w → ValidWord w ∧ ¬ inPd w) ∧
    ((∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_E5K4 B_E5K4) ∧
     (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_E5K4 B_E5K4) ∧
     (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_E5K4 B_E5K4)) ∧
    ((∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_E5Overtake B_E5Overtake) ∧
     (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_E5Overtake B_E5Overtake) ∧
     (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_E5Overtake B_E5Overtake)) := by
  have hf := theorem_Pillar3_ZeroCK7D8E5_E5_K4_Overtake_every_field K
  have hall := theorem_universal_K4_overtake_all_ranks_ge_4 K 5
    W_E5K4 B_E5K4 W_E5Overtake B_E5Overtake e5OvertakePhaseSchema
  exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hall.1, hall.2⟩

end Track67E2E5K4Overtake
