/-!
# Sprint 55E: Exact `E2_Full_1681` `ω = 3 < 4 = r_K = r_+ = r_NFA` Closure,
# 3-Family Coupled Side B Exact Closure Atlas & Universal `∀ m : Nat` Parametric
# Global Unfiltered Rank Separation (Pure-Kernel Lean 4.24.0)

* **Zero external imports** (pure Lean 4.24.0 core `Init` only).
* **Zero forbidden proof/compiler shortcuts**
  (100% pure Init kernel).
* **Pillar 1 (Crown Jewel)**: Upgrades `54E`'s `4 <= r_K(E2_Full_1681)` refutation on
  the ENTIRE UNFILTERED `1,681`-step trace of `utNestLK4D5E2` (`950` words) to **EXACT
  TIGHT `ω = 3 < 4 = r_K = r_+ = r_NFA`** over EVERY `[OrderedFieldK K]` (and `4 <= r_K`
  over EVERY `[FieldK K]`) via an explicit pure-kernel `54`-custom-letter 4-state NFA!
* **Pillar 2A (3-Family Side B Exact Closure Atlas + Base Side A)**:
  Pure-kernel certifies **SECOND** (`Cpl_xL5_n4e2(1784)`, `982` words) AND **THIRD**
  (`Cpl_L5R2_n4e2(1823)`, `1,034` words) independent closed-UTLC global unfiltered
  Side B families to **EXACT `ω = 3 < 4 = r_K = r_+ = r_NFA`** (each via a 15-word
  semigroup-invertibility `4 <= r_K` obstruction over EVERY `[FieldK K]` + explicit
  4-state NFA!), alongside Side A `Full_1464` (`998` words, exact `r_K = 3 < 4 = r_+ = r_NFA`)
  and closedness of all 4 new coupled/depth-6 UTLC families!
* **Pillar 2B (Universal `∀ m : Nat` Parametric Global Unfiltered Separation)**:
  Constructs explicit infinite closed-UTLC families `utParamSideA (m)` and `utParamSideB (m)`
  (`astSize = 42 + 13 * m`, strictly growing in `m`, proved closed for ALL `m : Nat`),
  proves full `OrderIso` stack/`P_d`/rank invariance and general `DisjointFreshPairs m φ`
  extension theorems, and machine-proves **FOR ALL `m : Nat`** BOTH:
    - Side A: exact `r_K = 3 < 4 = r_+ = r_NFA` with strictly growing `+2m` distinct active words!
    - Side B: exact `4 = r_K = r_+ = r_NFA` (and `4 <= r_K` over EVERY `[FieldK K]`) with `+2m` active words!
  PLUS constructive canonical instantiations `(shiftIso m, canonicalExt m)` proving non-vacuity for ALL `m : Nat`!
-/

namespace Track55E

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


-- ============================================================================
-- SECTION 2 (NEW IN 54E): UNIVERSAL SEMIGROUP-INVERTIBILITY & `GL_r(K)` RANK LOWER BOUNDS
-- ============================================================================

def utDrvXL5 : UTerm :=
  .lam (.app (.var 0)
    (.app (.app (.app (.app (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 0)))

def utCplXL5N4E1 : UTerm := .app utDrvXL5 utB4End1

theorem utCplXL5N4E1_isClosed : utCplXL5N4E1.isClosed 0 = true := rfl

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

def IsInvertibleMat {K : Type} [FieldK K] {r : Nat} (M : Fin r → Fin r → K) : Prop :=
  ∀ z : Fin r → K, (∀ p : Fin r, FieldK.matVec M z p = FieldK.zero) → ∀ p : Fin r, z p = FieldK.zero

theorem isInvertibleMat_of_left_inv {K : Type} [FieldK K] {r : Nat}
    (M M_inv : Fin r → Fin r → K)
    (hinv : ∀ z p, FieldK.matVec M_inv (FieldK.matVec M z) p = z p) :
    IsInvertibleMat M := by
  intro z hz p
  rw [← hinv z p]
  exact FieldK.matVec_zero M_inv (FieldK.matVec M z) hz p

/-- A `GL_r(K)` linear representation (every letter matrix has trivial kernel, e.g., every invertible
    or unipotent `UT_r(K)` / Chen-2 representation). -/
def IsGLRep {K : Type} [FieldK K] {r : Nat} (rep : LinearRep K r) : Prop :=
  ∀ a : SignedLetter, IsInvertibleMat (rep.mat a)

theorem matVecWord_right_injective_of_GL {K : Type} [FieldK K] {r : Nat}
    (rep : LinearRep K r) (hgl : IsGLRep rep) :
    ∀ (m : Word) (z : Fin r → K),
      (∀ p : Fin r, matVecWord rep m z p = FieldK.zero) → ∀ p : Fin r, z p = FieldK.zero
  | [], _, hz, p => hz p
  | a :: rest, z, hmz, p =>
      matVecWord_right_injective_of_GL rep hgl rest z (hgl a (matVecWord rep rest z) hmz) p

/-- `[机证]` GENERAL 9-WORD `GL_r(K)` LOWER BOUND (`r_K^{GL_r} > r`) OVER EVERY `[FieldK K]`:
    An `r × r` triangular block `(u_i, v_j)` annihilating `m ++ tail` while `pre ++ tail ∈ W`
    rules out EVERY `GL_r(K)` representation (including all unipotent `UT_r(K)` / Chen-2 WFAs)! -/
theorem theorem_gl_rank_gt_of_tri_and_tail (K : Type) [FieldK K] {r : Nat}
    (W B : Word → Prop) (u v : Fin r → Word) (m pre tail : Word)
    (hdiag : ∀ i : Fin r, W (u i ++ v i))
    (hupper : ∀ i j : Fin r, i.val < j.val → B (u i ++ v j))
    (hann : ∀ i : Fin r, B (u i ++ (m ++ tail)))
    (hpre : W (pre ++ tail)) :
    ∀ rep : LinearRep K r, IsGLRep rep → ¬ SignedPromiseCertifies rep W B := by
  intro rep hgl hcert
  have hb0 : ∀ p : Fin r, bwdVec rep (m ++ tail) p = FieldK.zero :=
    FieldK.triangular_right_annihilator_zero
      (fun i => fwdVec rep (u i)) (fun j => bwdVec rep (v j)) (bwdVec rep (m ++ tail))
      (fun i => by rw [← evalRep_split]; exact hcert.1 _ (hdiag i))
      (fun i j hij => by rw [← evalRep_split]; exact hcert.2 _ (hupper i j hij))
      (fun i => by rw [← evalRep_split]; exact hcert.2 _ (hann i))
  rw [bwdVec_append] at hb0
  have htail0 : ∀ p : Fin r, bwdVec rep tail p = FieldK.zero :=
    matVecWord_right_injective_of_GL rep hgl m (bwdVec rep tail) hb0
  have hzero : evalRep rep (pre ++ tail) = FieldK.zero := by
    rw [evalRep_split]
    exact FieldK.dot_eq_zero_of_right_zero _ _ htail0
  exact hcert.1 _ hpre hzero

/-- `[机证]` GENERAL 15-WORD SEMIGROUP-INVERTIBILITY OBSTRUCTION (`r_K > r`) OVER EVERY `[FieldK K]`:
    Even WITHOUT any `GL_r` assumption, if `m1` and `m2` each appear as middle factors of `r × r`
    triangular blocks, they are FORCED right-injective; peeling `m1, m1, m1, m2` off the annihilated
    suffix `m1 ++ m1 ++ m1 ++ m2 ++ tail` forces `bwdVec rep tail = 0`, contradicting `pre ++ tail ∈ W`! -/
theorem theorem_semigroup_invertibility_rank_gt (K : Type) [FieldK K] {r : Nat}
    (W B : Word → Prop)
    (u v : Fin r → Word)
    (hdiag : ∀ i : Fin r, W (u i ++ v i))
    (hupper : ∀ i j : Fin r, i.val < j.val → B (u i ++ v j))
    (m1 m2 pre tail : Word)
    (hann : ∀ i : Fin r, B (u i ++ (m1 ++ (m1 ++ (m1 ++ (m2 ++ tail))))))
    (hpre : W (pre ++ tail))
    (u1 v1 : Fin r → Word)
    (hdiag1 : ∀ i : Fin r, W ((u1 i ++ m1) ++ v1 i))
    (hupper1 : ∀ i j : Fin r, i.val < j.val → B ((u1 i ++ m1) ++ v1 j))
    (u2 v2 : Fin r → Word)
    (hdiag2 : ∀ i : Fin r, W ((u2 i ++ m2) ++ v2 i))
    (hupper2 : ∀ i j : Fin r, i.val < j.val → B ((u2 i ++ m2) ++ v2 j)) :
    ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B := by
  intro rep hcert
  have hb0 : ∀ p : Fin r, bwdVec rep (m1 ++ (m1 ++ (m1 ++ (m2 ++ tail)))) p = FieldK.zero :=
    FieldK.triangular_right_annihilator_zero
      (fun i => fwdVec rep (u i)) (fun j => bwdVec rep (v j))
      (bwdVec rep (m1 ++ (m1 ++ (m1 ++ (m2 ++ tail)))))
      (fun i => by rw [← evalRep_split]; exact hcert.1 _ (hdiag i))
      (fun i j hij => by rw [← evalRep_split]; exact hcert.2 _ (hupper i j hij))
      (fun i => by rw [← evalRep_split]; exact hcert.2 _ (hann i))
  have hinj1 := theorem_triangular_factor_right_injective rep W B hcert m1 u1 v1 hdiag1 hupper1
  have hinj2 := theorem_triangular_factor_right_injective rep W B hcert m2 u2 v2 hdiag2 hupper2
  rw [bwdVec_append] at hb0
  have hb1 := hinj1 _ hb0
  rw [bwdVec_append] at hb1
  have hb2 := hinj1 _ hb1
  rw [bwdVec_append] at hb2
  have hb3 := hinj1 _ hb2
  rw [bwdVec_append] at hb3
  have htail0 := hinj2 _ hb3
  have hzero : evalRep rep (pre ++ tail) = FieldK.zero := by
    rw [evalRep_split]
    exact FieldK.dot_eq_zero_of_right_zero _ _ htail0
  exact hcert.1 _ hpre hzero



-- ============================================================================
-- SECTION 1B (NEW IN 55E): `UTerm.astSize`, 4 NEW ATLAS TERMS & `∀ m` PARAMETRIC TERMS
-- ============================================================================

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

def utCplXL5N4E2 : UTerm := .app utDrvXL5 utB4End2
def utCplL5R2N4E2 : UTerm := .app utDrvL5R2 utB4End2
def utNestLK4D6E1 : UTerm := .app (utDriverL 6) utB4End1
def utCplH7jK1N4E1 : UTerm := .app utDrvH7jK1 utB4End1

theorem utCplXL5N4E2_isClosed : utCplXL5N4E2.isClosed 0 = true := rfl
theorem utCplL5R2N4E2_isClosed : utCplL5R2N4E2.isClosed 0 = true := rfl
theorem utNestLK4D6E1_isClosed : utNestLK4D6E1.isClosed 0 = true := rfl
theorem utCplH7jK1N4E1_isClosed : utCplH7jK1N4E1.isClosed 0 = true := rfl

theorem utNestLK4D5E1_astSize : utNestLK4D5E1.astSize = 39 := rfl
theorem utNestLK4D5E2_astSize : utNestLK4D5E2.astSize = 39 := rfl
theorem utCplXL5N4E2_astSize : utCplXL5N4E2.astSize = 41 := rfl
theorem utCplL5R2N4E2_astSize : utCplL5R2N4E2.astSize = 43 := rfl
theorem utNestLK4D6E1_astSize : utNestLK4D6E1.astSize = 41 := rfl
theorem utCplH7jK1N4E1_astSize : utCplH7jK1N4E1.astSize = 47 := rfl

def utMC2 : UTerm := .app (.lam (.app (.var 0) (.var 0))) utChurch2

theorem utMC2_isClosed : utMC2.isClosed 0 = true := rfl
theorem utMC2_astSize : utMC2.astSize = 12 := rfl

def utTupleBody (t0 g : UTerm) : Nat → UTerm
  | 0 => .app (.var 0) t0
  | m + 1 => .app (utTupleBody t0 g m) g

def utTuple (t0 g : UTerm) (m : Nat) : UTerm := .lam (utTupleBody t0 g m)

def utParamSideA (m : Nat) : UTerm := utTuple utNestLK4D5E1 utMC2 m
def utParamSideB (m : Nat) : UTerm := utTuple utNestLK4D5E2 utMC2 m

theorem utIsClosed_mono : ∀ (t : UTerm) {d₁ d₂ : Nat}, d₁ ≤ d₂ → t.isClosed d₁ = true → t.isClosed d₂ = true
  | .var i, d₁, d₂, hle, h => by
      unfold UTerm.isClosed at h ⊢
      exact Nat.blt_eq.mpr (Nat.lt_of_lt_of_le (Nat.blt_eq.mp h) hle)
  | .lam b, d₁, d₂, hle, h => by
      unfold UTerm.isClosed at h ⊢
      exact utIsClosed_mono b (Nat.add_le_add_right hle 1) h
  | .app f a, d₁, d₂, hle, h => by
      unfold UTerm.isClosed at h ⊢
      cases hf : f.isClosed d₁ with
      | false => rw [hf] at h; cases h
      | true =>
        rw [hf] at h
        rw [utIsClosed_mono f hle hf]
        exact utIsClosed_mono a hle h

theorem utTupleBody_isClosed (t0 g : UTerm) (ht0 : t0.isClosed 0 = true) (hg : g.isClosed 0 = true) :
    ∀ m : Nat, (utTupleBody t0 g m).isClosed 1 = true
  | 0 => by
      unfold utTupleBody UTerm.isClosed
      change match Nat.blt 0 1 with | true => t0.isClosed 1 | false => false = true
      have h01 : Nat.blt 0 1 = true := by decide
      rw [h01]
      exact utIsClosed_mono t0 (Nat.zero_le 1) ht0
  | m + 1 => by
      unfold utTupleBody UTerm.isClosed
      rw [utTupleBody_isClosed t0 g ht0 hg m]
      exact utIsClosed_mono g (Nat.zero_le 1) hg

theorem utTuple_isClosed (t0 g : UTerm) (ht0 : t0.isClosed 0 = true) (hg : g.isClosed 0 = true) (m : Nat) :
    (utTuple t0 g m).isClosed 0 = true :=
  utTupleBody_isClosed t0 g ht0 hg m

theorem utTupleBody_astSize (t0 g : UTerm) :
    ∀ m : Nat, (utTupleBody t0 g m).astSize = 2 + t0.astSize + m * (1 + g.astSize)
  | 0 => by
      change 1 + 1 + t0.astSize = 2 + t0.astSize + 0 * (1 + g.astSize)
      omega
  | m + 1 => by
      change 1 + (utTupleBody t0 g m).astSize + g.astSize = 2 + t0.astSize + (m + 1) * (1 + g.astSize)
      rw [utTupleBody_astSize t0 g m]
      have hmul : (m + 1) * (1 + g.astSize) = m * (1 + g.astSize) + (1 + g.astSize) :=
        Nat.succ_mul m (1 + g.astSize)
      omega

theorem utTuple_astSize (t0 g : UTerm) (m : Nat) :
    (utTuple t0 g m).astSize = 3 + t0.astSize + m * (1 + g.astSize) := by
  change 1 + (utTupleBody t0 g m).astSize = 3 + t0.astSize + m * (1 + g.astSize)
  rw [utTupleBody_astSize]
  omega

theorem utParamSideA_isClosed (m : Nat) : (utParamSideA m).isClosed 0 = true :=
  utTuple_isClosed utNestLK4D5E1 utMC2 utNestLK4D5E1_isClosed utMC2_isClosed m

theorem utParamSideB_isClosed (m : Nat) : (utParamSideB m).isClosed 0 = true :=
  utTuple_isClosed utNestLK4D5E2 utMC2 utNestLK4D5E2_isClosed utMC2_isClosed m

theorem utParamSideA_astSize (m : Nat) : (utParamSideA m).astSize = 42 + 13 * m := by
  unfold utParamSideA
  rw [utTuple_astSize, utNestLK4D5E1_astSize, utMC2_astSize]
  omega

theorem utParamSideB_astSize (m : Nat) : (utParamSideB m).astSize = 42 + 13 * m := by
  unfold utParamSideB
  rw [utTuple_astSize, utNestLK4D5E2_astSize, utMC2_astSize]
  omega

theorem utParamSideA_astSize_strictMono {m₁ m₂ : Nat} (h : m₁ < m₂) :
    (utParamSideA m₁).astSize < (utParamSideA m₂).astSize := by
  rw [utParamSideA_astSize, utParamSideA_astSize]; omega

theorem utParamSideB_astSize_strictMono {m₁ m₂ : Nat} (h : m₁ < m₂) :
    (utParamSideB m₁).astSize < (utParamSideB m₂).astSize := by
  rw [utParamSideB_astSize, utParamSideB_astSize]; omega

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
def e2ObsU : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 30, .neg 21, .neg 25, .pos 1, .pos 21, .neg 24, .neg 35, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 43, .neg 21, .neg 25, .neg 28, .neg 33, .pos 1, .pos 28, .pos 25, .pos 21, .neg 32, .neg 47, .pos 1, .pos 32, .neg 21, .neg 25, .neg 28, .pos 1, .pos 25, .pos 21, .neg 30, .neg 38, .neg 62, .neg 73, .neg 1, .pos 8, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 30, .neg 21, .neg 25, .pos 1, .pos 21, .neg 24, .neg 35, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1]

def e2ObsUPre : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 30, .neg 21, .neg 25, .pos 1, .pos 21, .neg 24, .neg 35, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 43, .neg 21, .neg 25, .neg 28, .neg 33, .pos 1, .pos 28, .pos 25, .pos 21, .neg 32, .neg 47, .pos 1, .pos 32, .neg 21, .neg 25, .neg 28, .pos 1, .pos 25, .pos 21, .neg 30, .neg 38, .neg 62, .neg 73, .neg 1, .pos 8, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 30, .neg 21, .neg 25, .pos 1, .pos 21, .neg 24, .neg 35, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8]

def e2ObsV : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 21, .neg 24, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨1, _⟩ => [.pos 162, .pos 133, .pos 35, .pos 24, .neg 21, .neg 1, .pos 25, .pos 21, .neg 30, .neg 1, .pos 38, .pos 30, .neg 21, .neg 25, .neg 1, .pos 28, .pos 25, .pos 21, .neg 32, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 47, .pos 32, .neg 21, .neg 25, .neg 28, .neg 1, .pos 33, .pos 28, .pos 25, .pos 21, .neg 43, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 48, .pos 43, .neg 44, .neg 114]
  | ⟨2, _⟩ => [.pos 55, .pos 49, .pos 35, .pos 24, .neg 21, .neg 1, .pos 25, .pos 21, .neg 30, .neg 1, .pos 38, .pos 30, .neg 21, .neg 25, .neg 1, .pos 28, .pos 25, .pos 21, .neg 32, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]

def e2ObsM1 : Word := [.pos 1]
def e2ObsM2 : Word := [.pos 24, .neg 21]
def e2ObsMFull : Word := [.pos 1, .pos 1, .pos 1, .pos 24, .neg 21]
def e2ObsTail : Word := [.neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
def e2ObsPre : Word := [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 21, .neg 24]

def e2ObsP2 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 35]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 32, .neg 21, .neg 25, .neg 28, .pos 1, .pos 25, .pos 21, .neg 30, .neg 38, .pos 1, .pos 30, .neg 21, .neg 25, .pos 1, .pos 21, .neg 24, .neg 35, .neg 49, .pos 1, .pos 35]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 21, .neg 24, .neg 1, .pos 35]

def e2ObsQ2 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 1, .pos 25, .pos 21, .neg 30, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 38, .pos 30, .neg 21, .neg 25, .neg 1, .pos 28, .pos 25, .pos 21, .neg 32, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 47, .pos 32, .neg 21, .neg 25, .neg 28, .neg 1, .pos 33, .pos 28, .pos 25, .pos 21, .neg 43, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 48, .pos 43, .neg 44, .neg 135]
  | ⟨1, _⟩ => [.neg 1, .pos 25, .pos 21, .neg 30, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.neg 1, .pos 25, .pos 21, .neg 30, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 8, .pos 1, .pos 73, .pos 62, .pos 38, .pos 30, .neg 21, .neg 25, .neg 1, .pos 28, .pos 25, .pos 21, .neg 32, .neg 1, .pos 47, .pos 32, .neg 21, .neg 25, .neg 28, .neg 1, .pos 33, .pos 28, .pos 25, .pos 21, .neg 43, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]

def e2FullChunk_0 : List (List Nat) := [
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
  [6, 19, 23, 29, 35, 1, 16, 13],
]

def e2FullChunk_1 : List (List Nat) := [
  [6, 33, 39, 45, 51, 1, 8, 3],
  [50, 42, 53, 57, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69],
  [16, 3, 1, 10, 4, 2, 2, 50, 42, 61, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 50, 42, 61, 71],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75],
  [6, 25, 31, 37, 43, 1, 16, 13],
  [50, 42, 53, 57, 67, 79],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 50, 42, 61, 71, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15],
  [66, 56, 50, 42, 77, 1, 1, 1, 1, 8, 3],
  [66, 56, 50, 42, 77, 83],
  [6, 33, 39, 45, 51, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 50, 42, 61, 71, 81, 89],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69],
  [66, 56, 50, 42, 77, 83, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 8, 3],
  [50, 42, 53, 57, 67, 79, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15],
  [66, 56, 50, 42, 77, 83, 91, 99],
]

def e2FullChunk_2 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15],
  [96, 86, 87, 101],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 107],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 50, 42, 61, 71, 81, 89, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 97, 2, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 97, 109],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75],
  [96, 86, 87, 101, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 115],
  [4, 7, 2, 66, 56, 50, 42, 85, 95, 103, 117],
  [4, 7, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 1, 1, 1, 1, 8, 3],
  [50, 42, 53, 57, 67, 79, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 107, 1, 1, 3, 9, 2, 4, 15],
  [66, 56, 50, 42, 77, 83, 91, 99, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 102, 88, 85, 95],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 102, 88, 85, 95],
  [96, 86, 87, 101, 111, 125],
  [16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 115, 1, 1, 3, 9, 2, 4, 15],
  [94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 131],
  [14, 15, 2, 66, 56, 50, 42, 85, 95, 119, 135],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 107, 2, 74, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
]

def e2FullChunk_3 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 107, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 107, 121, 141],
  [16, 3, 1, 10, 4, 2, 2, 50, 42, 61, 71, 81, 89, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 97, 109, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 143],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 123, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 123, 145],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 128, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113],
  [114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 127, 147],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 116, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 115, 129, 153],
  [94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 131, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 159],
  [4, 7, 2, 66, 56, 50, 42, 85, 95, 103, 2, 96, 86, 87, 113, 133, 161],
  [4, 7, 2, 66, 56, 50, 42, 85, 95, 103, 117, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 165],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 97, 109, 1, 16, 3, 1, 10, 4, 2, 2, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 143, 1, 1, 3, 9, 2, 4, 15],
  [66, 56, 50, 42, 77, 83, 91, 99, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15],
  [96, 86, 87, 101, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 171],
  [96, 86, 87, 101, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 173],
]

def e2FullChunk_4 : List (List Nat) := [
  [96, 86, 87, 101, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 1, 1, 1, 1, 8, 3],
  [96, 86, 87, 101, 111, 125, 1, 8, 3],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 152, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 151, 175],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 132, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 132, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93],
  [94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 131, 155, 179],
  [16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 159, 1, 1, 3, 9, 2, 4, 15],
  [76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 185],
  [4, 7, 2, 66, 56, 50, 42, 85, 95, 103, 2, 96, 86, 87, 113, 133, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 187],
  [14, 15, 2, 66, 56, 50, 42, 85, 95, 119, 2, 96, 86, 87, 113, 163, 189],
  [14, 15, 2, 66, 56, 50, 42, 85, 95, 119, 135, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 193],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 107, 121, 141, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 97, 109, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 143, 2, 74, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 143, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 143, 167, 197],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 123, 145, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 169, 2, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 169, 199],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 8, 3],
  [96, 86, 87, 101, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 173, 1, 1, 3, 9, 2, 4, 15],
]

def e2FullChunk_5 : List (List Nat) := [
  [114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 127, 147, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 150, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 205],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 150, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 207],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 177, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 177, 209],
  [16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 115, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 213],
  [16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 115, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 215],
  [16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 115, 129, 153, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 182, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157],
  [158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 181, 217],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 160, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 160, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 159, 183, 223],
  [76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 185, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 229],
  [4, 7, 2, 66, 56, 50, 42, 85, 95, 103, 2, 96, 86, 87, 113, 133, 161, 1, 8, 3],
  [4, 7, 2, 66, 56, 50, 42, 85, 95, 103, 117, 1, 16, 13],
  [4, 7, 2, 66, 56, 50, 42, 85, 95, 103, 117, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 231],
  [14, 15, 2, 66, 56, 50, 42, 85, 95, 119, 2, 96, 86, 87, 113, 163, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 233],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 2, 96, 86, 87, 113, 191, 235],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 165, 2, 138, 96, 86, 41, 49, 55, 65, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 165, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 2, 96, 86, 87, 113, 195, 241],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 14, 15, 2, 110, 98, 70, 48, 41, 1, 50, 42, 59, 1, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 8, 3],
]

def e2FullChunk_6 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 123, 145, 1, 16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 8, 3],
  [96, 86, 87, 101, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 171, 2, 140, 96, 86, 41, 49, 55, 65, 1, 16, 13, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 8, 3],
  [96, 86, 87, 101, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 171, 1, 8, 3],
  [96, 86, 87, 101, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 173, 2, 106, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 8, 3],
  [96, 86, 87, 101, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 173, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 8, 3],
  [96, 86, 87, 101, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 173, 201, 245],
  [96, 86, 87, 101, 111, 125, 1, 16, 13],
  [114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 127, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 203, 247],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 148, 128, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 150, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 207, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 151, 175, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 212, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 115, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 215, 1, 1, 3, 9, 2, 4, 15],
  [94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 131, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 255],
  [94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 131, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 257],
  [94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 131, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 1, 1, 1, 1, 8, 3],
  [94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 131, 155, 179, 1, 8, 3],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 219, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 222, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 221, 259],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 186, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 186, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75],
  [76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 185, 225, 263],
  [16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 229, 1, 1, 3, 9, 2, 4, 15],
  [70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 269],
]

def e2FullChunk_7 : List (List Nat) := [
  [4, 7, 2, 66, 56, 50, 42, 85, 95, 103, 2, 96, 86, 87, 113, 133, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 187, 1, 8, 3],
  [4, 7, 2, 66, 56, 50, 42, 85, 95, 103, 117, 1, 16, 13, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93],
  [4, 7, 2, 66, 56, 50, 42, 85, 95, 103, 117, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 231, 1, 1, 3, 9, 2, 4, 15],
  [14, 15, 2, 66, 56, 50, 42, 85, 95, 119, 2, 96, 86, 87, 113, 163, 189, 1, 8, 3],
  [14, 15, 2, 66, 56, 50, 42, 85, 95, 119, 135, 1, 16, 13],
  [14, 15, 2, 66, 56, 50, 42, 85, 95, 119, 135, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 273],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 2, 96, 86, 87, 113, 191, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 275],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 2, 96, 86, 87, 113, 237, 277],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 193, 2, 138, 96, 86, 41, 49, 55, 65, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 193, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 2, 96, 86, 87, 113, 195, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 281],
  [96, 86, 87, 101, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 2, 96, 86, 87, 113, 243, 283],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 107, 121, 141, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 143, 167, 197, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 123, 145, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 169, 199, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 289],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 291],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 14, 15, 2, 126, 112, 102, 88, 85, 95],
  [114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 127, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 203, 2, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 219, 293],
  [114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 127, 147, 1, 16, 13],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 249, 295],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 150, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 205, 2, 140, 96, 86, 41, 49, 55, 65, 1, 16, 13, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 150, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 205, 1, 8, 3],
]

def e2FullChunk_8 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 150, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 207, 2, 106, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 150, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 207, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 151, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 251, 301],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 176, 152, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 177, 209, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 115, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 213, 2, 140, 96, 86, 41, 49, 55, 65, 1, 16, 13, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 115, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 213, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 115, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 215, 2, 106, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 115, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 215, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 115, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 215, 253, 305],
  [16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 115, 129, 153, 1, 16, 13],
  [94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 131, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 257, 1, 1, 3, 9, 2, 4, 15],
  [158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 181, 217, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 220, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 311],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 220, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 313],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 261, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 261, 315],
  [16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 159, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 319],
  [16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 159, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 321],
  [16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 159, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 159, 183, 223, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 266, 70, 48, 41, 1, 50, 42, 59, 1, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 227],
  [228, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 265, 323],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 230, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 230, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15],
]

def e2FullChunk_9 : List (List Nat) := [
  [16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 229, 267, 329],
  [70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 269, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 333],
  [16, 3, 1, 10, 4, 2, 2, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 335],
  [4, 7, 2, 66, 56, 50, 42, 85, 95, 103, 2, 96, 86, 87, 113, 133, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 187, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 66, 56, 50, 42, 85, 95, 103, 2, 96, 86, 87, 113, 133, 161, 1, 16, 13],
  [4, 7, 2, 66, 56, 50, 42, 85, 95, 103, 117, 1, 16, 13, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 66, 56, 50, 42, 85, 95, 103, 117, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 231, 271, 339],
  [14, 15, 2, 66, 56, 50, 42, 85, 95, 119, 2, 96, 86, 87, 113, 163, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 233, 1, 8, 3],
  [14, 15, 2, 66, 56, 50, 42, 85, 95, 119, 135, 1, 16, 13, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93],
  [14, 15, 2, 66, 56, 50, 42, 85, 95, 119, 135, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 273, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 2, 96, 86, 87, 113, 191, 235, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 2, 96, 86, 87, 113, 237, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 343],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 2, 96, 86, 87, 113, 279, 345],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 165, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 165, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 347],
  [4, 7, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 2, 96, 86, 87, 113, 195, 241, 1, 8, 3],
  [96, 86, 87, 101, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 2, 96, 86, 87, 113, 243, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 351],
  [16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 2, 96, 86, 87, 113, 287, 353],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 107, 121, 141, 1, 16, 13, 2, 2, 2, 2, 74, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 97, 109, 1, 16, 13, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 1, 166, 138, 96, 86, 41, 49, 55, 65, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 97, 109, 1, 16, 13, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 97, 109, 1, 16, 13, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 1, 108, 74, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 123, 145, 1, 16, 13, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 169, 199, 1, 16, 3, 1, 10, 4, 2, 2, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 8, 3],
]

def e2FullChunk_10 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 291, 1, 1, 3, 9, 2, 4, 15],
  [96, 86, 87, 101, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 171, 1, 16, 13],
  [96, 86, 87, 101, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 171, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 361],
  [96, 86, 87, 101, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 173, 201, 245, 1, 8, 3],
  [114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 127, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 203, 247, 1, 8, 3],
  [114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 127, 147, 1, 16, 13, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75],
  [114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 127, 147, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 363],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 249, 2, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 219, 365],
  [206, 140, 96, 86, 41, 49, 55, 65, 1, 16, 13, 2, 66, 56, 50, 42, 87, 1, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 297, 367],
  [208, 106, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 66, 56, 50, 42, 87, 1, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 299, 373],
  [16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 151, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 251, 2, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 219, 379],
  [16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 151, 175, 1, 16, 13],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 177, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 303, 381],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 177, 209, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 14, 15, 2, 154, 130, 116, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15],
  [94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 131, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 255, 2, 140, 96, 86, 41, 49, 55, 65, 1, 16, 13, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 8, 3],
  [94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 131, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 255, 1, 8, 3],
  [94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 131, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 257, 2, 106, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 8, 3],
  [94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 131, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 257, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 8, 3],
  [94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 131, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 257, 307, 385],
  [94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 131, 155, 179, 1, 16, 13],
  [158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 181, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 227, 309, 387],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 218, 182, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 220, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 313, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 221, 259, 1, 8, 3],
]

def e2FullChunk_11 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 318, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 159, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 321, 1, 1, 3, 9, 2, 4, 15],
  [76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 185, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 395],
  [76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 185, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 397],
  [76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 185, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 1, 1, 1, 1, 8, 3],
  [76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 185, 225, 263, 1, 8, 3],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 228, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 325, 2, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 328, 70, 48, 41, 1, 50, 42, 59, 1, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 227, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 228, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 327, 399],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 270, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 270, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69],
  [70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 269, 331, 403],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 333, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 335, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 407],
  [4, 7, 2, 66, 56, 50, 42, 85, 95, 103, 2, 96, 86, 87, 113, 133, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 187, 1, 16, 13],
  [4, 7, 2, 66, 56, 50, 42, 85, 95, 103, 2, 96, 86, 87, 113, 133, 161, 1, 16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 337, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 66, 56, 50, 42, 85, 95, 103, 2, 96, 86, 87, 113, 133, 161, 1, 16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 337, 409],
  [4, 7, 2, 66, 56, 50, 42, 85, 95, 103, 117, 1, 16, 13, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 128, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113],
  [4, 7, 2, 66, 56, 50, 42, 85, 95, 103, 117, 1, 16, 13, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75],
  [4, 7, 2, 66, 56, 50, 42, 85, 95, 103, 117, 1, 16, 13, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 148, 128, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113],
  [14, 15, 2, 66, 56, 50, 42, 85, 95, 119, 2, 96, 86, 87, 113, 163, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 233, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 66, 56, 50, 42, 85, 95, 119, 2, 96, 86, 87, 113, 163, 189, 1, 16, 13],
  [14, 15, 2, 66, 56, 50, 42, 85, 95, 119, 135, 1, 16, 13, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15],
  [14, 15, 2, 66, 56, 50, 42, 85, 95, 119, 135, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 273, 341, 415],
]

def e2FullChunk_12 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 2, 96, 86, 87, 113, 191, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 275, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 2, 96, 86, 87, 113, 237, 277, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 2, 96, 86, 87, 113, 279, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 417],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 165, 1, 16, 13, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 165, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 347, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 193, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 193, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 421],
  [4, 7, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 2, 96, 86, 87, 113, 195, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 281, 1, 8, 3],
  [96, 86, 87, 101, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 2, 96, 86, 87, 113, 243, 283, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 240, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 2, 96, 86, 87, 113, 285, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 425],
  [16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 2, 96, 86, 87, 113, 287, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 427],
  [94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 131, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 2, 96, 86, 87, 113, 355, 429],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 97, 109, 1, 16, 13, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 1, 1, 1, 1, 14, 15, 2, 142, 122, 108, 74, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 97, 109, 1, 16, 13, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 108, 74, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 143, 167, 197, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 123, 145, 1, 16, 13, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 169, 199, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 289, 2, 138, 96, 86, 41, 49, 55, 65, 1, 16, 13, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 289, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 291, 2, 74, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 291, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 291, 357, 437],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 2, 96, 86, 87, 113, 359, 439],
  [96, 86, 87, 101, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 171, 1, 16, 13, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93],
  [96, 86, 87, 101, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 171, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 361, 1, 1, 3, 9, 2, 4, 15],
]

def e2FullChunk_13 : List (List Nat) := [
  [96, 86, 87, 101, 111, 125, 1, 16, 13, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 219, 1, 294, 220, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 1, 204, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 128, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113],
  [114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 127, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 203, 2, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 219, 293, 1, 8, 3],
  [114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 127, 147, 1, 16, 13, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15],
  [114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 127, 147, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 363, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 249, 295, 1, 8, 3],
  [206, 140, 96, 86, 41, 49, 55, 65, 1, 16, 13, 2, 66, 56, 50, 42, 87, 1, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 297, 2, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 219, 445],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 150, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 205, 2, 140, 96, 86, 41, 49, 55, 65, 1, 16, 13, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 239, 447],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 150, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 205, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 150, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 205, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 451],
  [208, 106, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 66, 56, 50, 42, 87, 1, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 299, 2, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 219, 453],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 150, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 207, 2, 106, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 211, 455],
  [16, 3, 1, 10, 4, 2, 2, 208, 106, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 66, 56, 50, 42, 87, 1, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 377, 457],
  [16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 151, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 251, 301, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 151, 175, 1, 16, 13, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75],
  [16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 151, 175, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 461],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 177, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 303, 2, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 219, 463],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 177, 209, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 106, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 211, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 383, 465],
  [16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 115, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 213, 1, 16, 13],
  [16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 115, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 213, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 467],
  [16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 115, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 215, 253, 305, 1, 8, 3],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 14, 15, 2, 180, 156, 132, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93],
  [158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 181, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 227, 309, 2, 228, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 325, 469],
  [158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 181, 217, 1, 16, 13],
]

def e2FullChunk_14 : List (List Nat) := [
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 219, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 227, 389, 471],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 220, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 311, 2, 140, 96, 86, 41, 49, 55, 65, 1, 16, 13, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 220, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 311, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 220, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 313, 2, 106, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 220, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 313, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 221, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 227, 391, 477],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 260, 222, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 261, 315, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 159, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 319, 2, 140, 96, 86, 41, 49, 55, 65, 1, 16, 13, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 159, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 319, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 159, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 321, 2, 106, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 159, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 321, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 159, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 321, 393, 481],
  [16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 159, 183, 223, 1, 16, 13],
  [76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 185, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 397, 1, 1, 3, 9, 2, 4, 15],
  [228, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 265, 323, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 326, 70, 48, 41, 1, 50, 42, 59, 1, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 227, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 487],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 326, 70, 48, 41, 1, 50, 42, 59, 1, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 227, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 489],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 228, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 401, 2, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 228, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 401, 491],
  [16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 229, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 495],
  [16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 229, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 497],
  [16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 229, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 229, 267, 329, 1, 8, 3],
  [334, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 499],
]

def e2FullChunk_15 : List (List Nat) := [
  [334, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 501],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 336, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 336, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 335, 405, 503],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 407, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 74, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 509],
  [4, 7, 2, 66, 56, 50, 42, 85, 95, 103, 2, 96, 86, 87, 113, 133, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 187, 1, 16, 13, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75],
  [4, 7, 2, 66, 56, 50, 42, 85, 95, 103, 2, 96, 86, 87, 113, 133, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 187, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 511],
  [4, 7, 2, 66, 56, 50, 42, 85, 95, 103, 117, 1, 16, 13, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 152, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 66, 56, 50, 42, 85, 95, 103, 117, 1, 16, 13, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 66, 56, 50, 42, 85, 95, 103, 117, 1, 16, 13, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 176, 152, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 66, 56, 50, 42, 85, 95, 103, 117, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 231, 271, 339, 1, 8, 3],
  [14, 15, 2, 66, 56, 50, 42, 85, 95, 119, 2, 96, 86, 87, 113, 163, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 233, 2, 150, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 207, 411, 2, 208, 106, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 66, 56, 50, 42, 87, 1, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 66, 56, 50, 42, 85, 95, 119, 2, 96, 86, 87, 113, 163, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 233, 2, 150, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 207, 411, 515],
  [14, 15, 2, 66, 56, 50, 42, 85, 95, 119, 2, 96, 86, 87, 113, 163, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 233, 1, 16, 13],
  [14, 15, 2, 66, 56, 50, 42, 85, 95, 119, 2, 96, 86, 87, 113, 163, 189, 1, 16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 413, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 66, 56, 50, 42, 85, 95, 119, 2, 96, 86, 87, 113, 163, 189, 1, 16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 413, 517],
  [14, 15, 2, 66, 56, 50, 42, 85, 95, 119, 135, 1, 16, 13, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 128, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113],
  [14, 15, 2, 66, 56, 50, 42, 85, 95, 119, 135, 1, 16, 13, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75],
  [14, 15, 2, 66, 56, 50, 42, 85, 95, 119, 135, 1, 16, 13, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 148, 128, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113],
  [14, 15, 2, 66, 56, 50, 42, 85, 95, 119, 135, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 273, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 519],
  [14, 15, 2, 66, 56, 50, 42, 85, 95, 119, 135, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 273, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 2, 96, 86, 87, 113, 191, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 275, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 2, 96, 86, 87, 113, 191, 235, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 2, 96, 86, 87, 113, 237, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 343, 1, 8, 3],
]

def e2FullChunk_16 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 2, 96, 86, 87, 113, 279, 345, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 165, 1, 16, 13, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 165, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 347, 419, 525],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 193, 1, 16, 13, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 193, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 421, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 2, 96, 86, 87, 113, 195, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 281, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 2, 96, 86, 87, 113, 195, 241, 1, 16, 13],
  [96, 86, 87, 101, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 2, 96, 86, 87, 113, 243, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 351, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 2, 96, 86, 87, 113, 287, 353, 1, 8, 3],
  [94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 131, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 2, 96, 86, 87, 113, 355, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 537],
  [16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 159, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 2, 96, 86, 87, 113, 433, 539],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 97, 109, 1, 16, 13, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 2, 96, 86, 87, 113, 435, 543],
  [4, 7, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 2, 48, 41, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 73, 143, 167, 197, 1, 16, 13, 2, 2, 2, 2, 74, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 14, 15, 2, 146, 124, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 123, 145, 1, 16, 13, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 98, 70, 48, 41, 1, 50, 42, 59, 1, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 14, 15, 2, 146, 124, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 123, 145, 1, 16, 13, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15, 2, 110, 98, 70, 48, 41, 1, 50, 42, 59, 1, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 1, 1, 1, 14, 15, 2, 200, 170, 70, 48, 41, 1, 50, 42, 59, 1, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 48, 41, 1, 1, 1, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 137, 2, 96, 86, 87, 113, 359, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 545],
  [96, 86, 87, 101, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 171, 1, 16, 13, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15],
  [96, 86, 87, 101, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 171, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 361, 441, 547],
  [96, 86, 87, 101, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 173, 201, 245, 1, 16, 13],
  [114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 127, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 203, 2, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 219, 293, 1, 16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 8, 3],
  [114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 127, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 203, 247, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 123, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 14, 15, 2, 148, 128, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113],
]

def e2FullChunk_17 : List (List Nat) := [
  [114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 127, 147, 1, 16, 13, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 123, 145, 1, 16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 14, 15, 2, 148, 128, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 364, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 148, 128, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 364, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 148, 128, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113],
  [114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 127, 147, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 363, 443, 553],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 249, 2, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 219, 365, 1, 8, 3],
  [206, 140, 96, 86, 41, 49, 55, 65, 1, 16, 13, 2, 66, 56, 50, 42, 87, 1, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 297, 367, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 1, 206, 140, 96, 86, 41, 49, 55, 65, 1, 16, 13, 2, 66, 56, 50, 42, 87, 1, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 369, 2, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 219, 557],
  [450, 370, 371, 559],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 150, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 205, 1, 16, 13, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93],
  [4, 7, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 150, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 205, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 451, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 206, 140, 96, 86, 41, 49, 55, 65, 1, 16, 13, 2, 66, 56, 50, 42, 87, 1, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 371, 2, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 219, 565],
  [208, 106, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 66, 56, 50, 42, 87, 1, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 299, 373, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 1, 208, 106, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 66, 56, 50, 42, 87, 1, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 375, 2, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 219, 569],
  [16, 3, 1, 10, 4, 2, 2, 208, 106, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 66, 56, 50, 42, 87, 1, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 377, 2, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 219, 571],
  [4, 7, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 208, 106, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 66, 56, 50, 42, 87, 1, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 149, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 459, 573],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 219, 1, 380, 220, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 1, 252, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 152, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 96, 86, 87, 113, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 151, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 251, 2, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 219, 379, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 151, 175, 1, 16, 13, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 151, 175, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 461, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 177, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 303, 381, 1, 8, 3],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 177, 209, 1, 16, 13, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 177, 209, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 579],
  [4, 7, 2, 2, 2, 2, 106, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 88, 85, 95, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 211, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 157, 383, 2, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 219, 581],
  [16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 115, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 213, 1, 16, 13, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93],
]

def e2FullChunk_18 : List (List Nat) := [
  [16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 115, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 213, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 467, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 115, 129, 153, 1, 16, 13, 2, 2, 2, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 1, 1, 1, 1, 8, 3],
  [94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 131, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 255, 1, 16, 13],
  [94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 131, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 255, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 585],
  [94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 131, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 257, 307, 385, 1, 8, 3],
  [158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 181, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 227, 309, 387, 1, 8, 3],
  [158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 181, 217, 1, 16, 13, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69],
  [158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 181, 217, 1, 16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 587],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 219, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 227, 389, 2, 228, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 325, 589],
  [312, 140, 96, 86, 41, 49, 55, 65, 1, 16, 13, 2, 66, 56, 50, 42, 87, 1, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 219, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 227, 473, 591],
  [314, 106, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 66, 56, 50, 42, 87, 1, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 219, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 227, 475, 597],
  [16, 3, 1, 10, 4, 2, 2, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 221, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 227, 391, 2, 228, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 325, 603],
  [16, 3, 1, 10, 4, 2, 2, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 221, 259, 1, 16, 13],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 261, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 227, 479, 605],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 158, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 261, 315, 1, 16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 14, 15, 2, 224, 184, 160, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15],
  [76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 185, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 395, 2, 140, 96, 86, 41, 49, 55, 65, 1, 16, 13, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 8, 3],
  [76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 185, 2, 88, 41, 49, 55, 65, 1, 14, 15, 2, 66, 56, 50, 42, 85, 95, 139, 395, 1, 8, 3],
  [76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 185, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 397, 2, 106, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 8, 3],
  [76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 185, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 397, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 41, 49, 1, 1, 3, 9, 2, 4, 15, 2, 66, 56, 50, 42, 87, 1, 1, 1, 1, 8, 3],
  [76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 185, 2, 88, 41, 49, 55, 65, 1, 16, 3, 1, 10, 4, 2, 2, 50, 42, 105, 397, 483, 609],
  [76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 185, 225, 263, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 42, 47, 1, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 333, 1, 486, 334, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 266, 70, 48, 41, 1, 50, 42, 59, 1, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 227],
  [228, 88, 85, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 41, 49, 55, 65, 2, 56, 50, 42, 63, 93, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 64, 41, 49, 55, 2, 50, 42, 59, 75, 2, 60, 41, 49, 2, 42, 47, 69, 265, 2, 70, 48, 41, 1, 50, 42, 59, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 333, 485, 611],
  [4, 7, 2, 2, 2, 2, 60, 41, 49, 2, 42, 47, 69, 1, 1, 3, 9, 2, 4, 15, 2, 324, 266, 70, 48, 41, 1, 50, 42, 59, 1, 76, 60, 41, 49, 1, 56, 50, 42, 63, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 94, 64, 41, 49, 55, 1, 66, 56, 50, 42, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 86, 87, 227],
]

def e2FullChunk : Fin 19 → List (List Nat)
  | ⟨0, _⟩ => e2FullChunk_0
  | ⟨1, _⟩ => e2FullChunk_1
  | ⟨2, _⟩ => e2FullChunk_2
  | ⟨3, _⟩ => e2FullChunk_3
  | ⟨4, _⟩ => e2FullChunk_4
  | ⟨5, _⟩ => e2FullChunk_5
  | ⟨6, _⟩ => e2FullChunk_6
  | ⟨7, _⟩ => e2FullChunk_7
  | ⟨8, _⟩ => e2FullChunk_8
  | ⟨9, _⟩ => e2FullChunk_9
  | ⟨10, _⟩ => e2FullChunk_10
  | ⟨11, _⟩ => e2FullChunk_11
  | ⟨12, _⟩ => e2FullChunk_12
  | ⟨13, _⟩ => e2FullChunk_13
  | ⟨14, _⟩ => e2FullChunk_14
  | ⟨15, _⟩ => e2FullChunk_15
  | ⟨16, _⟩ => e2FullChunk_16
  | ⟨17, _⟩ => e2FullChunk_17
  | ⟨_ + 18, _⟩ => e2FullChunk_18

def W_E2_Full1681 (w : Word) : Prop := ∃ c : Fin 19, ∃ ns ∈ e2FullChunk c, w = decWord ns
def B_E2_Full1681 (w : Word) : Prop := ∃ c : Fin 19, ∃ ns ∈ e2FullChunk c, w = invWord (decWord ns)

theorem E2_Full1681_inv_iff (w : Word) : B_E2_Full1681 w ↔ W_E2_Full1681 (invWord w) := by
  constructor
  · rintro ⟨c, ns, hmem, rfl⟩; exact ⟨c, ns, hmem, invWord_invWord _⟩
  · rintro ⟨c, ns, hmem, h⟩; exact ⟨c, ns, hmem, by rw [← invWord_invWord w, h]⟩

section
set_option maxRecDepth 16384
private theorem e2FullChunk_0_pd_ok : e2FullChunk_0.all checkPdNatWord = true := by rfl
private theorem e2FullChunk_1_pd_ok : e2FullChunk_1.all checkPdNatWord = true := by rfl
private theorem e2FullChunk_2_pd_ok : e2FullChunk_2.all checkPdNatWord = true := by rfl
private theorem e2FullChunk_3_pd_ok : e2FullChunk_3.all checkPdNatWord = true := by rfl
private theorem e2FullChunk_4_pd_ok : e2FullChunk_4.all checkPdNatWord = true := by rfl
private theorem e2FullChunk_5_pd_ok : e2FullChunk_5.all checkPdNatWord = true := by rfl
private theorem e2FullChunk_6_pd_ok : e2FullChunk_6.all checkPdNatWord = true := by rfl
private theorem e2FullChunk_7_pd_ok : e2FullChunk_7.all checkPdNatWord = true := by rfl
private theorem e2FullChunk_8_pd_ok : e2FullChunk_8.all checkPdNatWord = true := by rfl
private theorem e2FullChunk_9_pd_ok : e2FullChunk_9.all checkPdNatWord = true := by rfl
private theorem e2FullChunk_10_pd_ok : e2FullChunk_10.all checkPdNatWord = true := by rfl
private theorem e2FullChunk_11_pd_ok : e2FullChunk_11.all checkPdNatWord = true := by rfl
private theorem e2FullChunk_12_pd_ok : e2FullChunk_12.all checkPdNatWord = true := by rfl
private theorem e2FullChunk_13_pd_ok : e2FullChunk_13.all checkPdNatWord = true := by rfl
private theorem e2FullChunk_14_pd_ok : e2FullChunk_14.all checkPdNatWord = true := by rfl
private theorem e2FullChunk_15_pd_ok : e2FullChunk_15.all checkPdNatWord = true := by rfl
private theorem e2FullChunk_16_pd_ok : e2FullChunk_16.all checkPdNatWord = true := by rfl
private theorem e2FullChunk_17_pd_ok : e2FullChunk_17.all checkPdNatWord = true := by rfl
private theorem e2FullChunk_18_pd_ok : e2FullChunk_18.all checkPdNatWord = true := by rfl

private theorem e2FullChunk_all_pd_ok : ∀ c : Fin 19, (e2FullChunk c).all checkPdNatWord = true
  | ⟨0, _⟩ => e2FullChunk_0_pd_ok
  | ⟨1, _⟩ => e2FullChunk_1_pd_ok
  | ⟨2, _⟩ => e2FullChunk_2_pd_ok
  | ⟨3, _⟩ => e2FullChunk_3_pd_ok
  | ⟨4, _⟩ => e2FullChunk_4_pd_ok
  | ⟨5, _⟩ => e2FullChunk_5_pd_ok
  | ⟨6, _⟩ => e2FullChunk_6_pd_ok
  | ⟨7, _⟩ => e2FullChunk_7_pd_ok
  | ⟨8, _⟩ => e2FullChunk_8_pd_ok
  | ⟨9, _⟩ => e2FullChunk_9_pd_ok
  | ⟨10, _⟩ => e2FullChunk_10_pd_ok
  | ⟨11, _⟩ => e2FullChunk_11_pd_ok
  | ⟨12, _⟩ => e2FullChunk_12_pd_ok
  | ⟨13, _⟩ => e2FullChunk_13_pd_ok
  | ⟨14, _⟩ => e2FullChunk_14_pd_ok
  | ⟨15, _⟩ => e2FullChunk_15_pd_ok
  | ⟨16, _⟩ => e2FullChunk_16_pd_ok
  | ⟨17, _⟩ => e2FullChunk_17_pd_ok
  | ⟨_ + 18, _⟩ => e2FullChunk_18_pd_ok

private theorem e2_W_in_Full1681 : ∀ i : Fin 7, W_E2_Full1681 (e2U i ++ e2V i)
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, e2FullChunk_0[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨1, by decide⟩, e2FullChunk_1[10]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨3, by decide⟩, e2FullChunk_3[3]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨3, _⟩ => ⟨⟨3, by decide⟩, e2FullChunk_3[19]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨4, _⟩ => ⟨⟨9, by decide⟩, e2FullChunk_9[22]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨5, _⟩ => ⟨⟨14, by decide⟩, e2FullChunk_14[15]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨6, _⟩ => ⟨⟨16, by decide⟩, e2FullChunk_16[15]'(by decide), List.getElem_mem (by decide), by rfl⟩

private theorem e2_B_in_Full1681 : ∀ i j : Fin 7, H7E2Edge i j → B_E2_Full1681 (e2U i ++ e2V j) := by
  intro i j h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨0, by decide⟩, e2FullChunk_0[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨1, by decide⟩, e2FullChunk_1[8]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨0, by decide⟩, e2FullChunk_0[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨12, by decide⟩, e2FullChunk_12[15]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨0, by decide⟩, e2FullChunk_0[19]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨2, by decide⟩, e2FullChunk_2[24]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨0, by decide⟩, e2FullChunk_0[19]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨16, by decide⟩, e2FullChunk_16[16]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨16, by decide⟩, e2FullChunk_16[16]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨5, by decide⟩, e2FullChunk_5[24]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨5, by decide⟩, e2FullChunk_5[24]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨18, by decide⟩, e2FullChunk_18[24]'(by decide), List.getElem_mem (by decide), by rfl⟩

private theorem e2Full_obs_diag : ∀ i : Fin 3, W_E2_Full1681 (e2ObsU i ++ e2ObsV i)
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, e2FullChunk_0[19]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨18, by decide⟩, e2FullChunk_18[24]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨16, by decide⟩, e2FullChunk_16[16]'(by decide), List.getElem_mem (by decide), by rfl⟩

private theorem e2Full_obs_upper : ∀ i j : Fin 3, i.val < j.val → B_E2_Full1681 (e2ObsU i ++ e2ObsV j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨14, by decide⟩, e2FullChunk_14[15]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨3, by decide⟩, e2FullChunk_3[3]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨3, by decide⟩, e2FullChunk_3[19]'(by decide), List.getElem_mem (by decide), by rfl⟩

private theorem e2Full_obs_ann :
    ∀ i : Fin 3, B_E2_Full1681 (e2ObsU i ++ (e2ObsM1 ++ (e2ObsM1 ++ (e2ObsM1 ++ (e2ObsM2 ++ e2ObsTail)))))
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, e2FullChunk_0[19]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨1, by decide⟩, e2FullChunk_1[16]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨16, by decide⟩, e2FullChunk_16[15]'(by decide), List.getElem_mem (by decide), by rfl⟩

private theorem e2Full_obs_pre : W_E2_Full1681 (e2ObsPre ++ e2ObsTail) :=
  ⟨⟨0, by decide⟩, e2FullChunk_0[19]'(by decide), List.getElem_mem (by decide), by rfl⟩

private theorem e2Full_obs_m1_eq : ∀ i : Fin 3, e2ObsUPre i ++ e2ObsM1 = e2ObsU i
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

private theorem e2Full_obs_p2_diag : ∀ i : Fin 3, W_E2_Full1681 ((e2ObsP2 i ++ e2ObsM2) ++ e2ObsQ2 i)
  | ⟨0, _⟩ => ⟨⟨6, by decide⟩, e2FullChunk_6[24]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨2, by decide⟩, e2FullChunk_2[5]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨16, by decide⟩, e2FullChunk_16[13]'(by decide), List.getElem_mem (by decide), by rfl⟩

private theorem e2Full_obs_p2_upper :
    ∀ i j : Fin 3, i.val < j.val → B_E2_Full1681 ((e2ObsP2 i ++ e2ObsM2) ++ e2ObsQ2 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨1, by decide⟩, e2FullChunk_1[2]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨9, by decide⟩, e2FullChunk_9[23]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨16, by decide⟩, e2FullChunk_16[14]'(by decide), List.getElem_mem (by decide), by rfl⟩
end

/-- `[机证]` `[证伪]` ENTIRE UNFILTERED `E2_Full_1681` (`950` WORDS) HAS `4 <= r_K` OVER EVERY `[FieldK K]`:
    Refutes `r_K(E2_Full_1681) = 3` via our 15-word semigroup-invertibility obstruction over EVERY field
    (even arbitrary finite fields!), giving the FIRST-EVER real closed-UTLC global unfiltered separation
    `omega = 3 < 4 <= r_K`! -/
theorem theorem_E2_Full1681_rK_ge_4_every_field (K : Type) [FieldK K] :
    utNestLK4D5E2.isClosed 0 = true ∧
    (∀ w, B_E2_Full1681 w ↔ W_E2_Full1681 (invWord w)) ∧
    (∀ w, W_E2_Full1681 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_E2_Full1681 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_E2_Full1681 B_E2_Full1681) := by
  have htri3 := (theorem_triangular_Km_rank_ge_m K 3 W_E2_Full1681 B_E2_Full1681 e2ObsU e2ObsV
    e2Full_obs_diag e2Full_obs_upper).1
  have hno3 : ∀ rep : LinearRep K 3, ¬ SignedPromiseCertifies rep W_E2_Full1681 B_E2_Full1681 :=
    theorem_semigroup_invertibility_rank_gt K W_E2_Full1681 B_E2_Full1681
      e2ObsU e2ObsV e2Full_obs_diag e2Full_obs_upper
      e2ObsM1 e2ObsM2 e2ObsPre e2ObsTail e2Full_obs_ann e2Full_obs_pre
      e2ObsUPre e2ObsV
      (fun i => by rw [e2Full_obs_m1_eq i]; exact e2Full_obs_diag i)
      (fun i j hij => by rw [e2Full_obs_m1_eq i]; exact e2Full_obs_upper i j hij)
      e2ObsP2 e2ObsQ2 e2Full_obs_p2_diag e2Full_obs_p2_upper
  refine ⟨utNestLK4D5E2_isClosed, E2_Full1681_inv_iff, ?_, ?_, ?_⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hpd := pd_of_checkPdNatWord (List.all_eq_true.mp (e2FullChunk_all_pd_ok c) ns hmem)
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hpd := pd_of_checkPdNatWord (List.all_eq_true.mp (e2FullChunk_all_pd_ok c) ns hmem)
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩
  · intro r hr rep hcert
    by_cases hr3 : r < 3
    · exact htri3 r hr3 rep hcert
    · have heq : r = 3 := by omega
      subst heq
      exact hno3 rep hcert

theorem theorem_E2_Full1681_ordered_bounds (K : Type) [OrderedFieldK K] :
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_E2_Full1681 B_E2_Full1681) ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_E2_Full1681 B_E2_Full1681) ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_E2_Full1681 B_E2_Full1681) := by
  have h4 := (theorem_E2_Full1681_rK_ge_4_every_field K).2.2.2.2
  have hlb := theorem_H7E2_universal_lower_bounds K W_E2_Full1681 B_E2_Full1681 e2U e2V e2_W_in_Full1681 e2_B_in_Full1681
  exact ⟨h4, hlb.2.1, hlb.2.2⟩


-- NEW IN 55E: EXPLICIT 54-CUSTOM-LETTER 4-STATE NFA CERTIFYING ENTIRE UNFILTERED `E2_Full_1681` (`950` WORDS)!
def e2Full1681Nfa4OpNat (k : Nat) : Nfa4Op :=
  if Nat.ble k 284 then
    if Nat.ble k 119 then
      if Nat.ble k 65 then
        if Nat.ble k 36 then
          if Nat.ble k 20 then
            if Nat.ble k 12 then
              if Nat.ble k 6 then
                if Nat.ble k 5 then
                  if Nat.ble k 3 then
                    if Nat.beq k 3 then .mat m4_1 m4_2 m4_12 m4_8 else .id
                  else
                    if Nat.beq k 5 then .zero else .id
                else
                  if Nat.beq k 6 then .full else .id
              else
                if Nat.ble k 8 then
                  if Nat.beq k 8 then .mat m4_0 m4_9 m4_0 m4_14 else .id
                else
                  if Nat.beq k 12 then .zero else .id
            else
              if Nat.ble k 14 then
                if Nat.ble k 13 then
                  if Nat.beq k 13 then .mat m4_1 m4_10 m4_4 m4_8 else .id
                else
                  if Nat.beq k 14 then .mat m4_2 m4_0 m4_12 m4_1 else .id
              else
                if Nat.ble k 18 then
                  if Nat.beq k 18 then .zero else .id
                else
                  if Nat.beq k 20 then .zero else .id
          else
            if Nat.ble k 28 then
              if Nat.ble k 24 then
                if Nat.ble k 22 then
                  if Nat.beq k 22 then .zero else .id
                else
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
          if Nat.ble k 53 then
            if Nat.ble k 46 then
              if Nat.ble k 40 then
                if Nat.ble k 38 then
                  if Nat.beq k 38 then .zero else .id
                else
                  if Nat.beq k 40 then .zero else .id
              else
                if Nat.ble k 44 then
                  if Nat.beq k 44 then .zero else .id
                else
                  if Nat.beq k 46 then .zero else .id
            else
              if Nat.ble k 48 then
                if Nat.ble k 47 then
                  if Nat.beq k 47 then .mat m4_7 m4_1 m4_0 m4_11 else .id
                else
                  if Nat.beq k 48 then .mat m4_1 m4_5 m4_7 m4_4 else .id
              else
                if Nat.ble k 52 then
                  if Nat.beq k 52 then .zero else .id
                else
                  if Nat.beq k 53 then .full else .id
          else
            if Nat.ble k 59 then
              if Nat.ble k 55 then
                if Nat.ble k 54 then
                  if Nat.beq k 54 then .zero else .id
                else
                  if Nat.beq k 55 then .mat m4_9 m4_2 m4_12 m4_8 else .id
              else
                if Nat.ble k 58 then
                  if Nat.beq k 58 then .zero else .id
                else
                  if Nat.beq k 59 then .mat m4_1 m4_6 m4_2 m4_8 else .id
            else
              if Nat.ble k 62 then
                if Nat.ble k 61 then
                  if Nat.beq k 61 then .full else .id
                else
                  if Nat.beq k 62 then .zero else .id
              else
                if Nat.ble k 63 then
                  if Nat.beq k 63 then .mat m4_1 m4_2 m4_1 m4_5 else .id
                else
                  if Nat.beq k 65 then .mat m4_1 m4_2 m4_4 m4_0 else .id
      else
        if Nat.ble k 87 then
          if Nat.ble k 75 then
            if Nat.ble k 70 then
              if Nat.ble k 68 then
                if Nat.ble k 66 then
                  if Nat.beq k 66 then .mat m4_1 m4_2 m4_4 m4_0 else .id
                else
                  if Nat.beq k 68 then .zero else .id
              else
                if Nat.ble k 69 then
                  if Nat.beq k 69 then .mat m4_1 m4_2 m4_0 m4_10 else .id
                else
                  if Nat.beq k 70 then .mat m4_1 m4_1 m4_14 m4_11 else .id
            else
              if Nat.ble k 73 then
                if Nat.ble k 72 then
                  if Nat.beq k 72 then .zero else .id
                else
                  if Nat.beq k 73 then .mat m4_2 m4_2 m4_4 m4_8 else .id
              else
                if Nat.ble k 74 then
                  if Nat.beq k 74 then .mat m4_2 m4_2 m4_4 m4_8 else .id
                else
                  if Nat.beq k 75 then .mat m4_0 m4_11 m4_13 m4_8 else .id
          else
            if Nat.ble k 80 then
              if Nat.ble k 77 then
                if Nat.ble k 76 then
                  if Nat.beq k 76 then .mat m4_5 m4_3 m4_9 m4_1 else .id
                else
                  if Nat.beq k 77 then .full else .id
              else
                if Nat.ble k 78 then
                  if Nat.beq k 78 then .zero else .id
                else
                  if Nat.beq k 80 then .zero else .id
            else
              if Nat.ble k 84 then
                if Nat.ble k 82 then
                  if Nat.beq k 82 then .zero else .id
                else
                  if Nat.beq k 84 then .zero else .id
              else
                if Nat.ble k 85 then
                  if Nat.beq k 85 then .mat m4_1 m4_2 m4_4 m4_10 else .id
                else
                  if Nat.beq k 87 then .mat m4_13 m4_2 m4_1 m4_8 else .id
        else
          if Nat.ble k 102 then
            if Nat.ble k 93 then
              if Nat.ble k 90 then
                if Nat.ble k 88 then
                  if Nat.beq k 88 then .mat m4_1 m4_0 m4_4 m4_8 else .id
                else
                  if Nat.beq k 90 then .zero else .id
              else
                if Nat.ble k 92 then
                  if Nat.beq k 92 then .zero else .id
                else
                  if Nat.beq k 93 then .mat m4_8 m4_2 m4_3 m4_3 else .id
            else
              if Nat.ble k 96 then
                if Nat.ble k 94 then
                  if Nat.beq k 94 then .mat m4_1 m4_15 m4_11 m4_5 else .id
                else
                  if Nat.beq k 96 then .mat m4_12 m4_10 m4_5 m4_8 else .id
              else
                if Nat.ble k 100 then
                  if Nat.beq k 100 then .zero else .id
                else
                  if Nat.beq k 102 then .mat m4_6 m4_2 m4_4 m4_8 else .id
          else
            if Nat.ble k 106 then
              if Nat.ble k 104 then
                if Nat.ble k 103 then
                  if Nat.beq k 103 then .full else .id
                else
                  if Nat.beq k 104 then .zero else .id
              else
                if Nat.ble k 105 then
                  if Nat.beq k 105 then .mat m4_10 m4_2 m4_4 m4_8 else .id
                else
                  if Nat.beq k 106 then .mat m4_4 m4_2 m4_15 m4_8 else .id
            else
              if Nat.ble k 116 then
                if Nat.ble k 114 then
                  if Nat.beq k 114 then .mat m4_1 m4_4 m4_9 m4_11 else .id
                else
                  if Nat.beq k 116 then .mat m4_0 m4_2 m4_4 m4_8 else .id
              else
                if Nat.ble k 118 then
                  if Nat.beq k 118 then .zero else .id
                else
                  if Nat.beq k 119 then .full else .id
    else
      if Nat.ble k 202 then
        if Nat.ble k 162 then
          if Nat.ble k 137 then
            if Nat.ble k 130 then
              if Nat.ble k 123 then
                if Nat.ble k 120 then
                  if Nat.beq k 120 then .zero else .id
                else
                  if Nat.beq k 123 then .mat m4_1 m4_2 m4_4 m4_14 else .id
              else
                if Nat.ble k 128 then
                  if Nat.beq k 128 then .mat m4_1 m4_0 m4_15 m4_8 else .id
                else
                  if Nat.beq k 130 then .mat m4_1 m4_2 m4_4 m4_1 else .id
            else
              if Nat.ble k 134 then
                if Nat.ble k 132 then
                  if Nat.beq k 132 then .mat m4_0 m4_2 m4_4 m4_8 else .id
                else
                  if Nat.beq k 134 then .zero else .id
              else
                if Nat.ble k 136 then
                  if Nat.beq k 136 then .zero else .id
                else
                  if Nat.beq k 137 then .mat m4_1 m4_2 m4_10 m4_8 else .id
          else
            if Nat.ble k 148 then
              if Nat.ble k 144 then
                if Nat.ble k 140 then
                  if Nat.beq k 140 then .mat m4_2 m4_2 m4_4 m4_8 else .id
                else
                  if Nat.beq k 144 then .zero else .id
              else
                if Nat.ble k 146 then
                  if Nat.beq k 146 then .mat m4_0 m4_0 m4_4 m4_8 else .id
                else
                  if Nat.beq k 148 then .mat m4_0 m4_2 m4_4 m4_8 else .id
            else
              if Nat.ble k 158 then
                if Nat.ble k 152 then
                  if Nat.beq k 152 then .mat m4_0 m4_0 m4_4 m4_8 else .id
                else
                  if Nat.beq k 158 then .mat m4_10 m4_4 m4_14 m4_2 else .id
              else
                if Nat.ble k 160 then
                  if Nat.beq k 160 then .mat m4_0 m4_2 m4_4 m4_8 else .id
                else
                  if Nat.beq k 162 then .zero else .id
        else
          if Nat.ble k 182 then
            if Nat.ble k 172 then
              if Nat.ble k 166 then
                if Nat.ble k 164 then
                  if Nat.beq k 164 then .zero else .id
                else
                  if Nat.beq k 166 then .mat m4_1 m4_9 m4_4 m4_13 else .id
              else
                if Nat.ble k 168 then
                  if Nat.beq k 168 then .zero else .id
                else
                  if Nat.beq k 172 then .zero else .id
            else
              if Nat.ble k 178 then
                if Nat.ble k 174 then
                  if Nat.beq k 174 then .zero else .id
                else
                  if Nat.beq k 178 then .zero else .id
              else
                if Nat.ble k 181 then
                  if Nat.beq k 181 then .mat m4_1 m4_8 m4_4 m4_8 else .id
                else
                  if Nat.beq k 182 then .mat m4_0 m4_2 m4_4 m4_8 else .id
          else
            if Nat.ble k 192 then
              if Nat.ble k 188 then
                if Nat.ble k 186 then
                  if Nat.beq k 186 then .mat m4_0 m4_2 m4_4 m4_8 else .id
                else
                  if Nat.beq k 188 then .zero else .id
              else
                if Nat.ble k 190 then
                  if Nat.beq k 190 then .zero else .id
                else
                  if Nat.beq k 192 then .zero else .id
            else
              if Nat.ble k 196 then
                if Nat.ble k 194 then
                  if Nat.beq k 194 then .zero else .id
                else
                  if Nat.beq k 196 then .zero else .id
              else
                if Nat.ble k 198 then
                  if Nat.beq k 198 then .zero else .id
                else
                  if Nat.beq k 202 then .zero else .id
      else
        if Nat.ble k 248 then
          if Nat.ble k 230 then
            if Nat.ble k 218 then
              if Nat.ble k 214 then
                if Nat.ble k 210 then
                  if Nat.beq k 210 then .zero else .id
                else
                  if Nat.beq k 214 then .zero else .id
              else
                if Nat.ble k 216 then
                  if Nat.beq k 216 then .zero else .id
                else
                  if Nat.beq k 218 then .mat m4_1 m4_0 m4_4 m4_8 else .id
            else
              if Nat.ble k 222 then
                if Nat.ble k 221 then
                  if Nat.beq k 221 then .mat m4_1 m4_1 m4_4 m4_8 else .id
                else
                  if Nat.beq k 222 then .mat m4_0 m4_0 m4_4 m4_8 else .id
              else
                if Nat.ble k 226 then
                  if Nat.beq k 226 then .zero else .id
                else
                  if Nat.beq k 230 then .mat m4_2 m4_2 m4_4 m4_8 else .id
          else
            if Nat.ble k 238 then
              if Nat.ble k 234 then
                if Nat.ble k 232 then
                  if Nat.beq k 232 then .zero else .id
                else
                  if Nat.beq k 234 then .zero else .id
              else
                if Nat.ble k 236 then
                  if Nat.beq k 236 then .zero else .id
                else
                  if Nat.beq k 238 then .zero else .id
            else
              if Nat.ble k 244 then
                if Nat.ble k 242 then
                  if Nat.beq k 242 then .zero else .id
                else
                  if Nat.beq k 244 then .zero else .id
              else
                if Nat.ble k 246 then
                  if Nat.beq k 246 then .zero else .id
                else
                  if Nat.beq k 248 then .zero else .id
        else
          if Nat.ble k 268 then
            if Nat.ble k 258 then
              if Nat.ble k 254 then
                if Nat.ble k 250 then
                  if Nat.beq k 250 then .zero else .id
                else
                  if Nat.beq k 254 then .zero else .id
              else
                if Nat.ble k 256 then
                  if Nat.beq k 256 then .zero else .id
                else
                  if Nat.beq k 258 then .zero else .id
            else
              if Nat.ble k 264 then
                if Nat.ble k 262 then
                  if Nat.beq k 262 then .zero else .id
                else
                  if Nat.beq k 264 then .zero else .id
              else
                if Nat.ble k 265 then
                  if Nat.beq k 265 then .mat m4_1 m4_2 m4_4 m4_3 else .id
                else
                  if Nat.beq k 268 then .zero else .id
          else
            if Nat.ble k 276 then
              if Nat.ble k 272 then
                if Nat.ble k 270 then
                  if Nat.beq k 270 then .mat m4_0 m4_2 m4_4 m4_8 else .id
                else
                  if Nat.beq k 272 then .zero else .id
              else
                if Nat.ble k 274 then
                  if Nat.beq k 274 then .zero else .id
                else
                  if Nat.beq k 276 then .zero else .id
            else
              if Nat.ble k 280 then
                if Nat.ble k 278 then
                  if Nat.beq k 278 then .zero else .id
                else
                  if Nat.beq k 280 then .zero else .id
              else
                if Nat.ble k 282 then
                  if Nat.beq k 282 then .zero else .id
                else
                  if Nat.beq k 284 then .zero else .id
  else
    if Nat.ble k 428 then
      if Nat.ble k 358 then
        if Nat.ble k 320 then
          if Nat.ble k 302 then
            if Nat.ble k 292 then
              if Nat.ble k 288 then
                if Nat.ble k 286 then
                  if Nat.beq k 286 then .zero else .id
                else
                  if Nat.beq k 288 then .zero else .id
              else
                if Nat.ble k 290 then
                  if Nat.beq k 290 then .zero else .id
                else
                  if Nat.beq k 292 then .zero else .id
            else
              if Nat.ble k 298 then
                if Nat.ble k 296 then
                  if Nat.beq k 296 then .zero else .id
                else
                  if Nat.beq k 298 then .zero else .id
              else
                if Nat.ble k 300 then
                  if Nat.beq k 300 then .zero else .id
                else
                  if Nat.beq k 302 then .zero else .id
          else
            if Nat.ble k 310 then
              if Nat.ble k 306 then
                if Nat.ble k 304 then
                  if Nat.beq k 304 then .zero else .id
                else
                  if Nat.beq k 306 then .zero else .id
              else
                if Nat.ble k 308 then
                  if Nat.beq k 308 then .zero else .id
                else
                  if Nat.beq k 310 then .zero else .id
            else
              if Nat.ble k 316 then
                if Nat.ble k 314 then
                  if Nat.beq k 314 then .mat m4_10 m4_2 m4_4 m4_8 else .id
                else
                  if Nat.beq k 316 then .zero else .id
              else
                if Nat.ble k 317 then
                  if Nat.beq k 317 then .zero else .id
                else
                  if Nat.beq k 320 then .zero else .id
        else
          if Nat.ble k 340 then
            if Nat.ble k 330 then
              if Nat.ble k 324 then
                if Nat.ble k 322 then
                  if Nat.beq k 322 then .zero else .id
                else
                  if Nat.beq k 324 then .mat m4_0 m4_8 m4_4 m4_8 else .id
              else
                if Nat.ble k 327 then
                  if Nat.beq k 327 then .mat m4_1 m4_2 m4_4 m4_0 else .id
                else
                  if Nat.beq k 330 then .zero else .id
            else
              if Nat.ble k 336 then
                if Nat.ble k 332 then
                  if Nat.beq k 332 then .zero else .id
                else
                  if Nat.beq k 336 then .mat m4_0 m4_2 m4_4 m4_8 else .id
              else
                if Nat.ble k 338 then
                  if Nat.beq k 338 then .zero else .id
                else
                  if Nat.beq k 340 then .zero else .id
          else
            if Nat.ble k 348 then
              if Nat.ble k 344 then
                if Nat.ble k 342 then
                  if Nat.beq k 342 then .zero else .id
                else
                  if Nat.beq k 344 then .zero else .id
              else
                if Nat.ble k 346 then
                  if Nat.beq k 346 then .zero else .id
                else
                  if Nat.beq k 348 then .zero else .id
            else
              if Nat.ble k 354 then
                if Nat.ble k 352 then
                  if Nat.beq k 352 then .zero else .id
                else
                  if Nat.beq k 354 then .zero else .id
              else
                if Nat.ble k 356 then
                  if Nat.beq k 356 then .zero else .id
                else
                  if Nat.beq k 358 then .zero else .id
      else
        if Nat.ble k 394 then
          if Nat.ble k 376 then
            if Nat.ble k 366 then
              if Nat.ble k 362 then
                if Nat.ble k 360 then
                  if Nat.beq k 360 then .zero else .id
                else
                  if Nat.beq k 362 then .zero else .id
              else
                if Nat.ble k 364 then
                  if Nat.beq k 364 then .mat m4_10 m4_2 m4_4 m4_8 else .id
                else
                  if Nat.beq k 366 then .zero else .id
            else
              if Nat.ble k 372 then
                if Nat.ble k 368 then
                  if Nat.beq k 368 then .zero else .id
                else
                  if Nat.beq k 372 then .zero else .id
              else
                if Nat.ble k 374 then
                  if Nat.beq k 374 then .zero else .id
                else
                  if Nat.beq k 376 then .zero else .id
          else
            if Nat.ble k 386 then
              if Nat.ble k 382 then
                if Nat.ble k 378 then
                  if Nat.beq k 378 then .zero else .id
                else
                  if Nat.beq k 382 then .zero else .id
              else
                if Nat.ble k 384 then
                  if Nat.beq k 384 then .zero else .id
                else
                  if Nat.beq k 386 then .zero else .id
            else
              if Nat.ble k 390 then
                if Nat.ble k 388 then
                  if Nat.beq k 388 then .zero else .id
                else
                  if Nat.beq k 390 then .zero else .id
              else
                if Nat.ble k 392 then
                  if Nat.beq k 392 then .zero else .id
                else
                  if Nat.beq k 394 then .zero else .id
        else
          if Nat.ble k 410 then
            if Nat.ble k 402 then
              if Nat.ble k 398 then
                if Nat.ble k 396 then
                  if Nat.beq k 396 then .zero else .id
                else
                  if Nat.beq k 398 then .zero else .id
              else
                if Nat.ble k 400 then
                  if Nat.beq k 400 then .zero else .id
                else
                  if Nat.beq k 402 then .zero else .id
            else
              if Nat.ble k 406 then
                if Nat.ble k 404 then
                  if Nat.beq k 404 then .zero else .id
                else
                  if Nat.beq k 406 then .zero else .id
              else
                if Nat.ble k 408 then
                  if Nat.beq k 408 then .zero else .id
                else
                  if Nat.beq k 410 then .zero else .id
          else
            if Nat.ble k 418 then
              if Nat.ble k 414 then
                if Nat.ble k 412 then
                  if Nat.beq k 412 then .zero else .id
                else
                  if Nat.beq k 414 then .zero else .id
              else
                if Nat.ble k 416 then
                  if Nat.beq k 416 then .zero else .id
                else
                  if Nat.beq k 418 then .zero else .id
            else
              if Nat.ble k 422 then
                if Nat.ble k 420 then
                  if Nat.beq k 420 then .zero else .id
                else
                  if Nat.beq k 422 then .zero else .id
              else
                if Nat.ble k 426 then
                  if Nat.beq k 426 then .zero else .id
                else
                  if Nat.beq k 428 then .zero else .id
    else
      if Nat.ble k 498 then
        if Nat.ble k 462 then
          if Nat.ble k 446 then
            if Nat.ble k 438 then
              if Nat.ble k 434 then
                if Nat.ble k 430 then
                  if Nat.beq k 430 then .zero else .id
                else
                  if Nat.beq k 434 then .zero else .id
              else
                if Nat.ble k 436 then
                  if Nat.beq k 436 then .zero else .id
                else
                  if Nat.beq k 438 then .zero else .id
            else
              if Nat.ble k 442 then
                if Nat.ble k 440 then
                  if Nat.beq k 440 then .zero else .id
                else
                  if Nat.beq k 442 then .zero else .id
              else
                if Nat.ble k 444 then
                  if Nat.beq k 444 then .zero else .id
                else
                  if Nat.beq k 446 then .zero else .id
          else
            if Nat.ble k 454 then
              if Nat.ble k 449 then
                if Nat.ble k 448 then
                  if Nat.beq k 448 then .zero else .id
                else
                  if Nat.beq k 449 then .zero else .id
              else
                if Nat.ble k 452 then
                  if Nat.beq k 452 then .zero else .id
                else
                  if Nat.beq k 454 then .zero else .id
            else
              if Nat.ble k 458 then
                if Nat.ble k 456 then
                  if Nat.beq k 456 then .zero else .id
                else
                  if Nat.beq k 458 then .zero else .id
              else
                if Nat.ble k 460 then
                  if Nat.beq k 460 then .zero else .id
                else
                  if Nat.beq k 462 then .zero else .id
        else
          if Nat.ble k 478 then
            if Nat.ble k 470 then
              if Nat.ble k 466 then
                if Nat.ble k 464 then
                  if Nat.beq k 464 then .zero else .id
                else
                  if Nat.beq k 466 then .zero else .id
              else
                if Nat.ble k 468 then
                  if Nat.beq k 468 then .zero else .id
                else
                  if Nat.beq k 470 then .zero else .id
            else
              if Nat.ble k 474 then
                if Nat.ble k 472 then
                  if Nat.beq k 472 then .zero else .id
                else
                  if Nat.beq k 474 then .zero else .id
              else
                if Nat.ble k 476 then
                  if Nat.beq k 476 then .zero else .id
                else
                  if Nat.beq k 478 then .zero else .id
          else
            if Nat.ble k 488 then
              if Nat.ble k 482 then
                if Nat.ble k 480 then
                  if Nat.beq k 480 then .zero else .id
                else
                  if Nat.beq k 482 then .zero else .id
              else
                if Nat.ble k 484 then
                  if Nat.beq k 484 then .zero else .id
                else
                  if Nat.beq k 488 then .zero else .id
            else
              if Nat.ble k 492 then
                if Nat.ble k 490 then
                  if Nat.beq k 490 then .zero else .id
                else
                  if Nat.beq k 492 then .zero else .id
              else
                if Nat.ble k 496 then
                  if Nat.beq k 496 then .zero else .id
                else
                  if Nat.beq k 498 then .zero else .id
      else
        if Nat.ble k 558 then
          if Nat.ble k 520 then
            if Nat.ble k 510 then
              if Nat.ble k 502 then
                if Nat.ble k 500 then
                  if Nat.beq k 500 then .zero else .id
                else
                  if Nat.beq k 502 then .zero else .id
              else
                if Nat.ble k 504 then
                  if Nat.beq k 504 then .zero else .id
                else
                  if Nat.beq k 510 then .zero else .id
            else
              if Nat.ble k 516 then
                if Nat.ble k 512 then
                  if Nat.beq k 512 then .zero else .id
                else
                  if Nat.beq k 516 then .zero else .id
              else
                if Nat.ble k 518 then
                  if Nat.beq k 518 then .zero else .id
                else
                  if Nat.beq k 520 then .zero else .id
          else
            if Nat.ble k 544 then
              if Nat.ble k 538 then
                if Nat.ble k 526 then
                  if Nat.beq k 526 then .zero else .id
                else
                  if Nat.beq k 538 then .zero else .id
              else
                if Nat.ble k 540 then
                  if Nat.beq k 540 then .zero else .id
                else
                  if Nat.beq k 544 then .zero else .id
            else
              if Nat.ble k 548 then
                if Nat.ble k 546 then
                  if Nat.beq k 546 then .zero else .id
                else
                  if Nat.beq k 548 then .zero else .id
              else
                if Nat.ble k 554 then
                  if Nat.beq k 554 then .zero else .id
                else
                  if Nat.beq k 558 then .zero else .id
        else
          if Nat.ble k 586 then
            if Nat.ble k 572 then
              if Nat.ble k 566 then
                if Nat.ble k 560 then
                  if Nat.beq k 560 then .zero else .id
                else
                  if Nat.beq k 566 then .zero else .id
              else
                if Nat.ble k 570 then
                  if Nat.beq k 570 then .zero else .id
                else
                  if Nat.beq k 572 then .zero else .id
            else
              if Nat.ble k 580 then
                if Nat.ble k 574 then
                  if Nat.beq k 574 then .zero else .id
                else
                  if Nat.beq k 580 then .zero else .id
              else
                if Nat.ble k 582 then
                  if Nat.beq k 582 then .zero else .id
                else
                  if Nat.beq k 586 then .zero else .id
          else
            if Nat.ble k 598 then
              if Nat.ble k 590 then
                if Nat.ble k 588 then
                  if Nat.beq k 588 then .zero else .id
                else
                  if Nat.beq k 590 then .zero else .id
              else
                if Nat.ble k 592 then
                  if Nat.beq k 592 then .zero else .id
                else
                  if Nat.beq k 598 then .zero else .id
            else
              if Nat.ble k 606 then
                if Nat.ble k 604 then
                  if Nat.beq k 604 then .zero else .id
                else
                  if Nat.beq k 606 then .zero else .id
              else
                if Nat.ble k 610 then
                  if Nat.beq k 610 then .zero else .id
                else
                  if Nat.beq k 612 then .zero else .id

def e2Full1681NFA4 : PromiseSafeNFA 4 := nfa4OfOp (fun l => e2Full1681Nfa4OpNat (encLetter l))

def checkE2Full1681Nfa4Nat (ns : List Nat) : Bool :=
  evalNfa4Nat e2Full1681Nfa4OpNat ns && !(evalNfa4Nat e2Full1681Nfa4OpNat (invWordNat ns))

section
set_option maxRecDepth 16384
private theorem e2FullChunk_0_nfa4_ok : e2FullChunk_0.all checkE2Full1681Nfa4Nat = true := by rfl
private theorem e2FullChunk_1_nfa4_ok : e2FullChunk_1.all checkE2Full1681Nfa4Nat = true := by rfl
private theorem e2FullChunk_2_nfa4_ok : e2FullChunk_2.all checkE2Full1681Nfa4Nat = true := by rfl
private theorem e2FullChunk_3_nfa4_ok : e2FullChunk_3.all checkE2Full1681Nfa4Nat = true := by rfl
private theorem e2FullChunk_4_nfa4_ok : e2FullChunk_4.all checkE2Full1681Nfa4Nat = true := by rfl
private theorem e2FullChunk_5_nfa4_ok : e2FullChunk_5.all checkE2Full1681Nfa4Nat = true := by rfl
private theorem e2FullChunk_6_nfa4_ok : e2FullChunk_6.all checkE2Full1681Nfa4Nat = true := by rfl
private theorem e2FullChunk_7_nfa4_ok : e2FullChunk_7.all checkE2Full1681Nfa4Nat = true := by rfl
private theorem e2FullChunk_8_nfa4_ok : e2FullChunk_8.all checkE2Full1681Nfa4Nat = true := by rfl
private theorem e2FullChunk_9_nfa4_ok : e2FullChunk_9.all checkE2Full1681Nfa4Nat = true := by rfl
private theorem e2FullChunk_10_nfa4_ok : e2FullChunk_10.all checkE2Full1681Nfa4Nat = true := by rfl
private theorem e2FullChunk_11_nfa4_ok : e2FullChunk_11.all checkE2Full1681Nfa4Nat = true := by rfl
private theorem e2FullChunk_12_nfa4_ok : e2FullChunk_12.all checkE2Full1681Nfa4Nat = true := by rfl
private theorem e2FullChunk_13_nfa4_ok : e2FullChunk_13.all checkE2Full1681Nfa4Nat = true := by rfl
private theorem e2FullChunk_14_nfa4_ok : e2FullChunk_14.all checkE2Full1681Nfa4Nat = true := by rfl
private theorem e2FullChunk_15_nfa4_ok : e2FullChunk_15.all checkE2Full1681Nfa4Nat = true := by rfl
private theorem e2FullChunk_16_nfa4_ok : e2FullChunk_16.all checkE2Full1681Nfa4Nat = true := by rfl
private theorem e2FullChunk_17_nfa4_ok : e2FullChunk_17.all checkE2Full1681Nfa4Nat = true := by rfl
private theorem e2FullChunk_18_nfa4_ok : e2FullChunk_18.all checkE2Full1681Nfa4Nat = true := by rfl

private theorem e2FullChunk_all_nfa4_ok : ∀ c : Fin 19, (e2FullChunk c).all checkE2Full1681Nfa4Nat = true
  | ⟨0, _⟩ => e2FullChunk_0_nfa4_ok
  | ⟨1, _⟩ => e2FullChunk_1_nfa4_ok
  | ⟨2, _⟩ => e2FullChunk_2_nfa4_ok
  | ⟨3, _⟩ => e2FullChunk_3_nfa4_ok
  | ⟨4, _⟩ => e2FullChunk_4_nfa4_ok
  | ⟨5, _⟩ => e2FullChunk_5_nfa4_ok
  | ⟨6, _⟩ => e2FullChunk_6_nfa4_ok
  | ⟨7, _⟩ => e2FullChunk_7_nfa4_ok
  | ⟨8, _⟩ => e2FullChunk_8_nfa4_ok
  | ⟨9, _⟩ => e2FullChunk_9_nfa4_ok
  | ⟨10, _⟩ => e2FullChunk_10_nfa4_ok
  | ⟨11, _⟩ => e2FullChunk_11_nfa4_ok
  | ⟨12, _⟩ => e2FullChunk_12_nfa4_ok
  | ⟨13, _⟩ => e2FullChunk_13_nfa4_ok
  | ⟨14, _⟩ => e2FullChunk_14_nfa4_ok
  | ⟨15, _⟩ => e2FullChunk_15_nfa4_ok
  | ⟨16, _⟩ => e2FullChunk_16_nfa4_ok
  | ⟨17, _⟩ => e2FullChunk_17_nfa4_ok
  | ⟨_ + 18, _⟩ => e2FullChunk_18_nfa4_ok
end

/-- `[机证]` PILLAR 1 CROWN JEWEL — FIRST-EVER EXACT CLOSED-UTLC GLOBAL UNFILTERED
    `ω = 3 < 4 = r_K = r_+ = r_NFA` CLOSURE ON ENTIRE UNFILTERED `E2_Full_1681` (`950` WORDS)!
    Combines:
      * `4 <= r_K` over EVERY `[FieldK K]` via the 15-word semigroup-invertibility obstruction,
      * `4 <= r_+` & `4 <= r_NFA` via 4-chromatic `H_7^(E2)` embedding, AND
      * `r_NFA <= 4` (hence `r_+ <= 4` and `r_K <= 4` over every `[OrderedFieldK K]`!)
        via explicit `54`-custom-letter 4-state `e2Full1681NFA4` (`475/475` pos, `475/475` neg)! -/
theorem theorem_E2_Full1681_exact_rK_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utNestLK4D5E2.isClosed 0 = true ∧
    (∀ w, B_E2_Full1681 w ↔ W_E2_Full1681 (invWord w)) ∧
    (∀ w, W_E2_Full1681 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_E2_Full1681 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_E2_Full1681 B_E2_Full1681) ∧
    SignedPromiseCertifies (nfaToNonNeg K e2Full1681NFA4).rep W_E2_Full1681 B_E2_Full1681 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_E2_Full1681 B_E2_Full1681) ∧
    NonNegPromiseCertifies (nfaToNonNeg K e2Full1681NFA4) W_E2_Full1681 B_E2_Full1681 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_E2_Full1681 B_E2_Full1681) ∧
    NFAPromiseCertifies e2Full1681NFA4 W_E2_Full1681 B_E2_Full1681 := by
  have hbase := theorem_E2_Full1681_rK_ge_4_every_field K
  have hord := theorem_E2_Full1681_ordered_bounds K
  have hnfa : NFAPromiseCertifies e2Full1681NFA4 W_E2_Full1681 B_E2_Full1681 := by
    constructor
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hpd := pd_of_checkPdNatWord (List.all_eq_true.mp (e2FullChunk_all_pd_ok c) ns hmem)
      have hc := List.all_eq_true.mp (e2FullChunk_all_nfa4_ok c) ns hmem
      simp only [checkE2Full1681Nfa4Nat, Bool.and_eq_true] at hc
      exact (evalNfa4Nat_iff e2Full1681Nfa4OpNat ns hpd.1).mp hc.1
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hpd := pd_of_checkPdNatWord (List.all_eq_true.mp (e2FullChunk_all_pd_ok c) ns hmem)
      have hc := List.all_eq_true.mp (e2FullChunk_all_nfa4_ok c) ns hmem
      simp only [checkE2Full1681Nfa4Nat, Bool.and_eq_true, Bool.not_eq_true'] at hc
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff e2Full1681Nfa4OpNat (invWordNat ns) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2] at ht; cases ht
  have hnn := theorem_nfa_compiles_to_nonneg K e2Full1681NFA4 W_E2_Full1681 B_E2_Full1681 hnfa
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2, hnn, hord.2.1, hnn, hord.2.2, hnfa⟩

-- ============================================================================
-- SECTION 3 (PILLAR 2A): 3-FAMILY SIDE B EXACT CLOSURE ATLAS + SIDE A `Full_1464`
-- ============================================================================
-- 3A. SECOND INDEPENDENT SIDE B EXACT CLOSURE: `Cpl_xL5_n4e2(1784)` (`491 + 491 = 982` UNFILTERED WORDS!)
def CplXL5N4E2Chunk_0 : List (List Nat) := [
  [4, 7],
  [6, 11, 1, 1, 1, 1, 8, 3],
  [6, 11, 17],
  [6, 11, 17, 1, 1, 3, 9, 2, 4, 15],
  [6, 21, 1, 1, 1, 1, 8, 3],
  [6, 21, 25],
  [6, 11, 17, 23, 29],
  [6, 21, 25, 1, 1, 3, 9, 2, 4, 15],
  [6, 27, 1, 1, 1, 1, 8, 3],
  [6, 27, 33],
  [6, 21, 25, 31, 37],
  [6, 27, 33, 1, 1, 3, 9, 2, 4, 15],
  [6, 35, 1, 1, 1, 1, 8, 3],
  [6, 35, 41],
  [6, 11, 17, 23, 29, 1, 8, 3],
  [6, 27, 33, 39, 45],
  [6, 35, 41, 1, 1, 3, 9, 2, 4, 15],
  [6, 43, 1, 1, 1, 1, 8, 3],
  [6, 43, 49],
  [6, 21, 25, 31, 37, 1, 8, 3],
  [6, 35, 41, 47, 53],
  [6, 43, 49, 1, 1, 3, 9, 2, 4, 15],
  [6, 11, 17, 23, 29, 1, 16, 13],
  [6, 27, 33, 39, 45, 1, 8, 3],
  [6, 43, 49, 55, 61],
]

def CplXL5N4E2Chunk_1 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 52, 57, 1, 1, 1, 1, 8, 3],
  [6, 21, 25, 31, 37, 1, 16, 13],
  [6, 35, 41, 47, 53, 1, 8, 3],
  [60, 52, 63, 1, 1, 1, 1, 8, 3],
  [60, 52, 63, 67],
  [6, 27, 33, 39, 45, 1, 16, 13],
  [6, 43, 49, 55, 61, 1, 8, 3],
  [60, 52, 63, 67, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79],
  [16, 3, 1, 10, 4, 2, 2, 60, 52, 71, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 60, 52, 71, 81],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85],
  [6, 35, 41, 47, 53, 1, 16, 13],
  [60, 52, 63, 67, 77, 89],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 60, 52, 71, 81, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15],
  [76, 66, 60, 52, 87, 1, 1, 1, 1, 8, 3],
  [76, 66, 60, 52, 87, 93],
  [6, 43, 49, 55, 61, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 52, 57, 1, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 52, 57, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 60, 52, 71, 81, 91, 99],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79],
]

def CplXL5N4E2Chunk_2 : List (List Nat) := [
  [76, 66, 60, 52, 87, 93, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 8, 3],
  [60, 52, 63, 67, 77, 89, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 1, 1, 3, 9, 2, 4, 15],
  [76, 66, 60, 52, 87, 93, 101, 109],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15],
  [106, 96, 97, 111],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 117],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 60, 52, 71, 81, 91, 99, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 2, 70, 51, 59, 2, 52, 57, 79, 107, 2, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 2, 70, 51, 59, 2, 52, 57, 79, 107, 119],
  [4, 7, 2, 2, 2, 2, 52, 57, 1, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 52, 57, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85],
  [106, 96, 97, 111, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 125],
  [4, 7, 2, 76, 66, 60, 52, 95, 105, 113, 127],
  [4, 7, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 1, 1, 1, 1, 8, 3],
  [60, 52, 63, 67, 77, 89, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 117, 1, 1, 3, 9, 2, 4, 15],
  [76, 66, 60, 52, 87, 93, 101, 109, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 112, 98, 95, 105],
]

def CplXL5N4E2Chunk_3 : List (List Nat) := [
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 112, 98, 95, 105],
  [106, 96, 97, 111, 121, 137],
  [16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 125, 1, 1, 3, 9, 2, 4, 15],
  [104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 143],
  [14, 15, 2, 76, 66, 60, 52, 95, 105, 131, 147],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 117, 2, 84, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 52, 57, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 117, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 52, 57, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 117, 133, 153],
  [16, 3, 1, 10, 4, 2, 2, 60, 52, 71, 81, 91, 99, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 2, 70, 51, 59, 2, 52, 57, 79, 107, 119, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 155],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 135, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 135, 157],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 140, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123],
  [124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 139, 159],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 126, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 126, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 125, 141, 165],
  [104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 143, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 171],
  [4, 7, 2, 76, 66, 60, 52, 95, 105, 113, 2, 106, 96, 97, 123, 145, 173],
  [4, 7, 2, 76, 66, 60, 52, 95, 105, 113, 127, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 179],
]

def CplXL5N4E2Chunk_4 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 2, 70, 51, 59, 2, 52, 57, 79, 107, 119, 1, 16, 3, 1, 10, 4, 2, 2, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 155, 1, 1, 3, 9, 2, 4, 15],
  [76, 66, 60, 52, 87, 93, 101, 109, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 1, 1, 3, 9, 2, 4, 15],
  [106, 96, 97, 111, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 185],
  [106, 96, 97, 111, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 187],
  [106, 96, 97, 111, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 1, 1, 1, 1, 8, 3],
  [106, 96, 97, 111, 121, 137, 1, 8, 3],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 164, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 163, 189],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 144, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 144, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103],
  [104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 143, 167, 193],
  [16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 171, 1, 1, 3, 9, 2, 4, 15],
  [86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 199],
  [4, 7, 2, 76, 66, 60, 52, 95, 105, 113, 2, 106, 96, 97, 123, 145, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 201],
  [4, 7, 2, 2, 2, 2, 20, 51, 59, 65, 75, 3, 9, 2, 4, 13, 2, 76, 66, 60, 52, 95, 105, 129, 2, 106, 96, 97, 123, 175, 203],
  [14, 15, 2, 76, 66, 60, 52, 95, 105, 131, 2, 106, 96, 97, 123, 177, 205],
  [14, 15, 2, 76, 66, 60, 52, 95, 105, 131, 147, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 209],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 117, 133, 153, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 2, 70, 51, 59, 2, 52, 57, 79, 107, 119, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 155, 2, 84, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 52, 57, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 155, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 52, 57, 1, 1, 1, 1, 8, 3],
]

def CplXL5N4E2Chunk_5 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 155, 181, 213],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 135, 157, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 2, 70, 51, 59, 2, 52, 57, 79, 183, 2, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 2, 70, 51, 59, 2, 52, 57, 79, 183, 215],
  [4, 7, 2, 2, 2, 2, 52, 57, 1, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 52, 57, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 8, 3],
  [106, 96, 97, 111, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 187, 1, 1, 3, 9, 2, 4, 15],
  [124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 139, 159, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 162, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 221],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 162, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 223],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 191, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 191, 225],
  [16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 125, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 229],
  [16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 125, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 231],
  [16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 125, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 125, 141, 165, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 196, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169],
  [170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 195, 233],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 172, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 172, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 171, 197, 239],
  [86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 199, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 245],
  [4, 7, 2, 76, 66, 60, 52, 95, 105, 113, 2, 106, 96, 97, 123, 145, 173, 1, 8, 3],
  [4, 7, 2, 76, 66, 60, 52, 95, 105, 113, 127, 1, 16, 13],
]

def CplXL5N4E2Chunk_6 : List (List Nat) := [
  [4, 7, 2, 76, 66, 60, 52, 95, 105, 113, 127, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 247],
  [4, 7, 2, 2, 2, 2, 20, 51, 59, 65, 75, 3, 9, 2, 4, 13, 2, 76, 66, 60, 52, 95, 105, 129, 2, 106, 96, 97, 123, 175, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 249],
  [14, 15, 2, 76, 66, 60, 52, 95, 105, 131, 2, 106, 96, 97, 123, 177, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 251],
  [4, 7, 2, 2, 2, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 2, 106, 96, 97, 123, 207, 253],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 179, 2, 150, 106, 96, 51, 59, 65, 75, 1, 16, 13, 2, 2, 2, 2, 52, 57, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 179, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 2, 106, 96, 97, 123, 211, 259],
  [4, 7, 2, 2, 2, 2, 52, 57, 1, 1, 1, 1, 14, 15, 2, 120, 108, 80, 58, 51, 1, 60, 52, 69, 1, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 135, 157, 1, 16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 8, 3],
  [106, 96, 97, 111, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 185, 2, 152, 106, 96, 51, 59, 65, 75, 1, 16, 13, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 8, 3],
  [106, 96, 97, 111, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 185, 1, 8, 3],
  [106, 96, 97, 111, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 187, 2, 116, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 8, 3],
  [106, 96, 97, 111, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 187, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 116, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 8, 3],
  [106, 96, 97, 111, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 187, 217, 263],
  [106, 96, 97, 111, 121, 137, 1, 16, 13],
  [124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 139, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 219, 265],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 160, 140, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 162, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 223, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 163, 189, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 228, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 125, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 231, 1, 1, 3, 9, 2, 4, 15],
  [104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 143, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 273],
  [104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 143, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 275],
  [104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 143, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 1, 1, 1, 1, 8, 3],
  [104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 143, 167, 193, 1, 8, 3],
]

def CplXL5N4E2Chunk_7 : List (List Nat) := [
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 235, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 238, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 237, 277],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 200, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 200, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85],
  [86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 199, 241, 281],
  [16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 245, 1, 1, 3, 9, 2, 4, 15],
  [80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 287],
  [4, 7, 2, 76, 66, 60, 52, 95, 105, 113, 2, 106, 96, 97, 123, 145, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 201, 1, 8, 3],
  [4, 7, 2, 76, 66, 60, 52, 95, 105, 113, 127, 1, 16, 13, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103],
  [4, 7, 2, 76, 66, 60, 52, 95, 105, 113, 127, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 247, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 20, 51, 59, 65, 75, 3, 9, 2, 4, 13, 2, 76, 66, 60, 52, 95, 105, 129, 2, 106, 96, 97, 123, 175, 203, 1, 8, 3],
  [14, 15, 2, 76, 66, 60, 52, 95, 105, 131, 2, 106, 96, 97, 123, 177, 205, 1, 8, 3],
  [14, 15, 2, 76, 66, 60, 52, 95, 105, 131, 147, 1, 16, 13],
  [14, 15, 2, 76, 66, 60, 52, 95, 105, 131, 147, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 291],
  [4, 7, 2, 2, 2, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 2, 106, 96, 97, 123, 207, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 293],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 2, 106, 96, 97, 123, 255, 295],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 209, 2, 150, 106, 96, 51, 59, 65, 75, 1, 16, 13, 2, 2, 2, 2, 52, 57, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 209, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 2, 106, 96, 97, 123, 211, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 299],
  [106, 96, 97, 111, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 2, 106, 96, 97, 123, 261, 301],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 117, 133, 153, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 155, 181, 213, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 135, 157, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 2, 70, 51, 59, 2, 52, 57, 79, 183, 215, 1, 8, 3],
]

def CplXL5N4E2Chunk_8 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 307],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 309],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 14, 15, 2, 138, 122, 112, 98, 95, 105],
  [124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 139, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 219, 2, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 235, 311],
  [124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 139, 159, 1, 16, 13],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 267, 313],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 162, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 221, 2, 152, 106, 96, 51, 59, 65, 75, 1, 16, 13, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 162, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 221, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 162, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 223, 2, 116, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 162, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 223, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 116, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 163, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 269, 319],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 190, 164, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 191, 225, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 125, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 229, 2, 152, 106, 96, 51, 59, 65, 75, 1, 16, 13, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 125, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 229, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 125, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 231, 2, 116, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 125, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 231, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 116, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 125, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 231, 271, 323],
  [16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 125, 141, 165, 1, 16, 13],
  [104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 143, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 275, 1, 1, 3, 9, 2, 4, 15],
  [170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 195, 233, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 236, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 329],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 236, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 331],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 279, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 8, 3],
]

def CplXL5N4E2Chunk_9 : List (List Nat) := [
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 279, 333],
  [16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 171, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 337],
  [16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 171, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 339],
  [16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 171, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 171, 197, 239, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 1, 284, 80, 58, 51, 1, 60, 52, 69, 1, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 243],
  [244, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 2, 70, 51, 59, 2, 52, 57, 79, 283, 341],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 246, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 246, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 245, 285, 347],
  [80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 287, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 52, 57, 1, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 351],
  [16, 3, 1, 10, 4, 2, 2, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 353],
  [4, 7, 2, 76, 66, 60, 52, 95, 105, 113, 2, 106, 96, 97, 123, 145, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 201, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 76, 66, 60, 52, 95, 105, 113, 2, 106, 96, 97, 123, 145, 173, 1, 16, 13],
  [4, 7, 2, 76, 66, 60, 52, 95, 105, 113, 127, 1, 16, 13, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 76, 66, 60, 52, 95, 105, 113, 127, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 247, 289, 357],
  [4, 7, 2, 2, 2, 2, 20, 51, 59, 65, 75, 3, 9, 2, 4, 13, 2, 76, 66, 60, 52, 95, 105, 129, 2, 106, 96, 97, 123, 175, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 249, 1, 8, 3],
  [14, 15, 2, 76, 66, 60, 52, 95, 105, 131, 2, 106, 96, 97, 123, 177, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 251, 1, 8, 3],
  [14, 15, 2, 76, 66, 60, 52, 95, 105, 131, 147, 1, 16, 13, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103],
  [14, 15, 2, 76, 66, 60, 52, 95, 105, 131, 147, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 291, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 2, 106, 96, 97, 123, 207, 253, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 2, 106, 96, 97, 123, 255, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 361],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 2, 106, 96, 97, 123, 297, 363],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 179, 1, 16, 13],
]

def CplXL5N4E2Chunk_10 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 179, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 365],
  [4, 7, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 2, 106, 96, 97, 123, 211, 259, 1, 8, 3],
  [106, 96, 97, 111, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 2, 106, 96, 97, 123, 261, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 369],
  [16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 125, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 2, 106, 96, 97, 123, 305, 371],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 117, 133, 153, 1, 16, 13, 2, 2, 2, 2, 84, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 52, 57, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 2, 70, 51, 59, 2, 52, 57, 79, 107, 119, 1, 16, 13, 2, 2, 2, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 1, 180, 150, 106, 96, 51, 59, 65, 75, 1, 16, 13, 2, 2, 2, 2, 52, 57, 1, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 2, 70, 51, 59, 2, 52, 57, 79, 107, 119, 1, 16, 13, 2, 2, 2, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 2, 70, 51, 59, 2, 52, 57, 79, 107, 119, 1, 16, 13, 2, 2, 2, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 1, 118, 84, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 52, 57, 1, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 135, 157, 1, 16, 13, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 2, 70, 51, 59, 2, 52, 57, 79, 183, 215, 1, 16, 3, 1, 10, 4, 2, 2, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 309, 1, 1, 3, 9, 2, 4, 15],
  [106, 96, 97, 111, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 185, 1, 16, 13],
  [106, 96, 97, 111, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 185, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 379],
  [106, 96, 97, 111, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 187, 217, 263, 1, 8, 3],
  [124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 139, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 219, 265, 1, 8, 3],
  [124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 139, 159, 1, 16, 13, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85],
  [124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 139, 159, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 381],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 267, 2, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 235, 383],
  [222, 152, 106, 96, 51, 59, 65, 75, 1, 16, 13, 2, 76, 66, 60, 52, 97, 1, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 315, 385],
  [224, 116, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 76, 66, 60, 52, 97, 1, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 317, 391],
  [16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 163, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 269, 2, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 235, 397],
  [16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 163, 189, 1, 16, 13],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 191, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 321, 399],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 191, 225, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 14, 15, 2, 166, 142, 126, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15],
]

def CplXL5N4E2Chunk_11 : List (List Nat) := [
  [104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 143, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 273, 2, 152, 106, 96, 51, 59, 65, 75, 1, 16, 13, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 8, 3],
  [104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 143, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 273, 1, 8, 3],
  [104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 143, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 275, 2, 116, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 8, 3],
  [104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 143, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 275, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 116, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 8, 3],
  [104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 143, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 275, 325, 403],
  [104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 143, 167, 193, 1, 16, 13],
  [170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 195, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 243, 327, 405],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 234, 196, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 236, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 331, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 237, 277, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 336, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 171, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 339, 1, 1, 3, 9, 2, 4, 15],
  [86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 199, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 413],
  [86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 199, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 415],
  [86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 199, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 1, 1, 1, 1, 8, 3],
  [86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 199, 241, 281, 1, 8, 3],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 244, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 2, 70, 51, 59, 2, 52, 57, 79, 343, 2, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 1, 346, 80, 58, 51, 1, 60, 52, 69, 1, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 243, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 244, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 2, 70, 51, 59, 2, 52, 57, 79, 345, 417],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 288, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 288, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79],
  [80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 287, 349, 421],
  [4, 7, 2, 2, 2, 2, 52, 57, 1, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 351, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 353, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 52, 57, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 425],
]

def CplXL5N4E2Chunk_12 : List (List Nat) := [
  [4, 7, 2, 76, 66, 60, 52, 95, 105, 113, 2, 106, 96, 97, 123, 145, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 201, 1, 16, 13],
  [4, 7, 2, 76, 66, 60, 52, 95, 105, 113, 2, 106, 96, 97, 123, 145, 173, 1, 16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 355, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 76, 66, 60, 52, 95, 105, 113, 2, 106, 96, 97, 123, 145, 173, 1, 16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 355, 427],
  [4, 7, 2, 76, 66, 60, 52, 95, 105, 113, 127, 1, 16, 13, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 140, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123],
  [4, 7, 2, 76, 66, 60, 52, 95, 105, 113, 127, 1, 16, 13, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85],
  [4, 7, 2, 76, 66, 60, 52, 95, 105, 113, 127, 1, 16, 13, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 160, 140, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123],
  [4, 7, 2, 2, 2, 2, 20, 51, 59, 65, 75, 3, 9, 2, 4, 13, 2, 76, 66, 60, 52, 95, 105, 129, 2, 106, 96, 97, 123, 175, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 249, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 20, 51, 59, 65, 75, 3, 9, 2, 4, 13, 2, 76, 66, 60, 52, 95, 105, 129, 2, 106, 96, 97, 123, 175, 203, 1, 16, 13],
  [14, 15, 2, 76, 66, 60, 52, 95, 105, 131, 2, 106, 96, 97, 123, 177, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 251, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 76, 66, 60, 52, 95, 105, 131, 2, 106, 96, 97, 123, 177, 205, 1, 16, 13],
  [14, 15, 2, 76, 66, 60, 52, 95, 105, 131, 147, 1, 16, 13, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15],
  [14, 15, 2, 76, 66, 60, 52, 95, 105, 131, 147, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 291, 359, 435],
  [4, 7, 2, 2, 2, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 2, 106, 96, 97, 123, 207, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 293, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 2, 106, 96, 97, 123, 255, 295, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 2, 106, 96, 97, 123, 297, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 437],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 179, 1, 16, 13, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 179, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 365, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 209, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 209, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 441],
  [4, 7, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 2, 106, 96, 97, 123, 211, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 299, 1, 8, 3],
  [106, 96, 97, 111, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 2, 106, 96, 97, 123, 261, 301, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 258, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 2, 106, 96, 97, 123, 303, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 445],
  [16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 125, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 2, 106, 96, 97, 123, 305, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 447],
  [104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 143, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 2, 106, 96, 97, 123, 373, 449],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 2, 70, 51, 59, 2, 52, 57, 79, 107, 119, 1, 16, 13, 2, 2, 2, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 1, 1, 1, 1, 14, 15, 2, 154, 134, 118, 84, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 52, 57, 1, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 8, 3],
]

def CplXL5N4E2Chunk_13 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 2, 70, 51, 59, 2, 52, 57, 79, 107, 119, 1, 16, 13, 2, 2, 2, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 118, 84, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 52, 57, 1, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 155, 181, 213, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 135, 157, 1, 16, 13, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 2, 70, 51, 59, 2, 52, 57, 79, 183, 215, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 307, 2, 150, 106, 96, 51, 59, 65, 75, 1, 16, 13, 2, 2, 2, 2, 52, 57, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 307, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 309, 2, 84, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 52, 57, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 309, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 52, 57, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 309, 375, 457],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 2, 106, 96, 97, 123, 377, 459],
  [106, 96, 97, 111, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 185, 1, 16, 13, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103],
  [106, 96, 97, 111, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 185, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 379, 1, 1, 3, 9, 2, 4, 15],
  [106, 96, 97, 111, 121, 137, 1, 16, 13, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 235, 1, 312, 236, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 1, 220, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 140, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123],
  [124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 139, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 219, 2, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 235, 311, 1, 8, 3],
  [124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 139, 159, 1, 16, 13, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15],
  [124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 139, 159, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 381, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 267, 313, 1, 8, 3],
  [222, 152, 106, 96, 51, 59, 65, 75, 1, 16, 13, 2, 76, 66, 60, 52, 97, 1, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 315, 2, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 235, 465],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 162, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 221, 2, 152, 106, 96, 51, 59, 65, 75, 1, 16, 13, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 257, 467],
  [4, 7, 2, 2, 2, 2, 20, 51, 59, 65, 75, 3, 9, 2, 4, 13, 2, 76, 66, 60, 52, 95, 105, 129, 2, 106, 96, 97, 123, 175, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 249, 2, 162, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 221, 3, 9, 2, 4, 13, 2, 222, 152, 106, 96, 51, 59, 65, 75, 1, 16, 13, 2, 76, 66, 60, 52, 97, 1, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 162, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 221, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 162, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 221, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 471],
  [224, 116, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 76, 66, 60, 52, 97, 1, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 317, 2, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 235, 473],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 162, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 223, 2, 116, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 227, 475],
]

def CplXL5N4E2Chunk_14 : List (List Nat) := [
  [16, 3, 1, 10, 4, 2, 2, 224, 116, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 76, 66, 60, 52, 97, 1, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 395, 477],
  [16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 163, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 269, 319, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 163, 189, 1, 16, 13, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85],
  [16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 163, 189, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 481],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 191, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 321, 2, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 235, 483],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 191, 225, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 116, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 227, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 401, 485],
  [16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 125, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 229, 1, 16, 13],
  [16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 125, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 229, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 487],
  [16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 125, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 231, 271, 323, 1, 8, 3],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 14, 15, 2, 194, 168, 144, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103],
  [170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 195, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 243, 327, 2, 244, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 2, 70, 51, 59, 2, 52, 57, 79, 343, 489],
  [170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 195, 233, 1, 16, 13],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 235, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 243, 407, 491],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 236, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 329, 2, 152, 106, 96, 51, 59, 65, 75, 1, 16, 13, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 236, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 329, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 236, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 331, 2, 116, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 236, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 331, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 116, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 237, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 243, 409, 497],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 278, 238, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 279, 333, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 171, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 337, 2, 152, 106, 96, 51, 59, 65, 75, 1, 16, 13, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 171, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 337, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 171, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 339, 2, 116, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 171, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 339, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 116, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 8, 3],
]

def CplXL5N4E2Chunk_15 : List (List Nat) := [
  [16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 171, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 339, 411, 501],
  [16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 171, 197, 239, 1, 16, 13],
  [86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 199, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 415, 1, 1, 3, 9, 2, 4, 15],
  [244, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 2, 70, 51, 59, 2, 52, 57, 79, 283, 341, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 1, 344, 80, 58, 51, 1, 60, 52, 69, 1, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 243, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 507],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 1, 344, 80, 58, 51, 1, 60, 52, 69, 1, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 243, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 509],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 244, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 2, 70, 51, 59, 2, 52, 57, 79, 419, 2, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 244, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 2, 70, 51, 59, 2, 52, 57, 79, 419, 511],
  [16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 245, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 515],
  [16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 245, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 517],
  [16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 245, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 245, 285, 347, 1, 8, 3],
  [352, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 519],
  [352, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 521],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 354, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 354, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 353, 423, 523],
  [4, 7, 2, 2, 2, 2, 52, 57, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 425, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 84, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 52, 57, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 529],
  [4, 7, 2, 76, 66, 60, 52, 95, 105, 113, 2, 106, 96, 97, 123, 145, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 201, 1, 16, 13, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85],
  [4, 7, 2, 76, 66, 60, 52, 95, 105, 113, 2, 106, 96, 97, 123, 145, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 201, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 531],
  [4, 7, 2, 76, 66, 60, 52, 95, 105, 113, 127, 1, 16, 13, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 164, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 76, 66, 60, 52, 95, 105, 113, 127, 1, 16, 13, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 76, 66, 60, 52, 95, 105, 113, 127, 1, 16, 13, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 190, 164, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 76, 66, 60, 52, 95, 105, 113, 127, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 247, 289, 357, 1, 8, 3],
]

def CplXL5N4E2Chunk_16 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 20, 51, 59, 65, 75, 3, 9, 2, 4, 13, 2, 76, 66, 60, 52, 95, 105, 129, 2, 106, 96, 97, 123, 175, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 249, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 20, 51, 59, 65, 75, 3, 9, 2, 4, 13, 2, 76, 66, 60, 52, 95, 105, 129, 2, 106, 96, 97, 123, 175, 203, 1, 16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 429, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 20, 51, 59, 65, 75, 3, 9, 2, 4, 13, 2, 76, 66, 60, 52, 95, 105, 129, 2, 106, 96, 97, 123, 175, 203, 1, 16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 429, 535],
  [14, 15, 2, 76, 66, 60, 52, 95, 105, 131, 2, 106, 96, 97, 123, 177, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 251, 2, 162, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 223, 431, 2, 224, 116, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 76, 66, 60, 52, 97, 1, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 76, 66, 60, 52, 95, 105, 131, 2, 106, 96, 97, 123, 177, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 251, 2, 162, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 223, 431, 537],
  [14, 15, 2, 76, 66, 60, 52, 95, 105, 131, 2, 106, 96, 97, 123, 177, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 251, 1, 16, 13],
  [14, 15, 2, 76, 66, 60, 52, 95, 105, 131, 2, 106, 96, 97, 123, 177, 205, 1, 16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 433, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 76, 66, 60, 52, 95, 105, 131, 2, 106, 96, 97, 123, 177, 205, 1, 16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 433, 539],
  [14, 15, 2, 76, 66, 60, 52, 95, 105, 131, 147, 1, 16, 13, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 140, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123],
  [14, 15, 2, 76, 66, 60, 52, 95, 105, 131, 147, 1, 16, 13, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85],
  [14, 15, 2, 76, 66, 60, 52, 95, 105, 131, 147, 1, 16, 13, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 160, 140, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123],
  [14, 15, 2, 76, 66, 60, 52, 95, 105, 131, 147, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 291, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 541],
  [14, 15, 2, 76, 66, 60, 52, 95, 105, 131, 147, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 291, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 2, 106, 96, 97, 123, 207, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 293, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 2, 106, 96, 97, 123, 207, 253, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 2, 106, 96, 97, 123, 255, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 361, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 2, 106, 96, 97, 123, 297, 363, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 179, 1, 16, 13, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 179, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 365, 439, 547],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 209, 1, 16, 13, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 209, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 441, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 2, 106, 96, 97, 123, 211, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 299, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 2, 106, 96, 97, 123, 211, 259, 1, 16, 13],
  [106, 96, 97, 111, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 2, 106, 96, 97, 123, 261, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 369, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 125, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 2, 106, 96, 97, 123, 305, 371, 1, 8, 3],
]

def CplXL5N4E2Chunk_17 : List (List Nat) := [
  [104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 143, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 2, 106, 96, 97, 123, 373, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 559],
  [16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 171, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 2, 106, 96, 97, 123, 453, 561],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 2, 70, 51, 59, 2, 52, 57, 79, 107, 119, 1, 16, 13, 2, 2, 2, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 2, 106, 96, 97, 123, 455, 565],
  [4, 7, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 2, 58, 51, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 83, 155, 181, 213, 1, 16, 13, 2, 2, 2, 2, 84, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 52, 57, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 52, 57, 1, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 14, 15, 2, 158, 136, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 135, 157, 1, 16, 13, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 1, 108, 80, 58, 51, 1, 60, 52, 69, 1, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 52, 57, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 14, 15, 2, 158, 136, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 135, 157, 1, 16, 13, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 1, 1, 3, 9, 2, 4, 15, 2, 120, 108, 80, 58, 51, 1, 60, 52, 69, 1, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 52, 57, 1, 1, 1, 1, 14, 15, 2, 216, 184, 80, 58, 51, 1, 60, 52, 69, 1, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 58, 51, 1, 1, 1, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 149, 2, 106, 96, 97, 123, 377, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 567],
  [106, 96, 97, 111, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 185, 1, 16, 13, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15],
  [106, 96, 97, 111, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 185, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 379, 461, 569],
  [106, 96, 97, 111, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 187, 217, 263, 1, 16, 13],
  [124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 139, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 219, 2, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 235, 311, 1, 16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 8, 3],
  [124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 139, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 219, 265, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 135, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 14, 15, 2, 160, 140, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123],
  [124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 139, 159, 1, 16, 13, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 135, 157, 1, 16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 14, 15, 2, 160, 140, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 382, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 160, 140, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 382, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 160, 140, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123],
  [124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 139, 159, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 381, 463, 575],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 267, 2, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 235, 383, 1, 8, 3],
  [222, 152, 106, 96, 51, 59, 65, 75, 1, 16, 13, 2, 76, 66, 60, 52, 97, 1, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 315, 385, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 1, 222, 152, 106, 96, 51, 59, 65, 75, 1, 16, 13, 2, 76, 66, 60, 52, 97, 1, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 387, 2, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 235, 579],
  [470, 388, 389, 581],
]

def CplXL5N4E2Chunk_18 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 162, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 221, 1, 16, 13, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103],
  [4, 7, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 162, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 221, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 471, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 222, 152, 106, 96, 51, 59, 65, 75, 1, 16, 13, 2, 76, 66, 60, 52, 97, 1, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 389, 2, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 235, 587],
  [224, 116, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 76, 66, 60, 52, 97, 1, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 317, 391, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 1, 224, 116, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 76, 66, 60, 52, 97, 1, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 393, 2, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 235, 591],
  [16, 3, 1, 10, 4, 2, 2, 224, 116, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 76, 66, 60, 52, 97, 1, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 395, 2, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 235, 593],
  [4, 7, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 224, 116, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 76, 66, 60, 52, 97, 1, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 161, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 479, 595],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 235, 1, 398, 236, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 1, 270, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 164, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 106, 96, 97, 123, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 163, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 269, 2, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 235, 397, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 163, 189, 1, 16, 13, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 163, 189, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 481, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 191, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 321, 399, 1, 8, 3],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 191, 225, 1, 16, 13, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 191, 225, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 601],
  [4, 7, 2, 2, 2, 2, 116, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 124, 98, 95, 105, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 227, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 169, 401, 2, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 235, 603],
  [16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 125, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 229, 1, 16, 13, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103],
  [16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 125, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 229, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 487, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 125, 141, 165, 1, 16, 13, 2, 2, 2, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 1, 1, 1, 1, 8, 3],
  [104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 143, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 273, 1, 16, 13],
  [104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 143, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 273, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 607],
  [104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 143, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 275, 325, 403, 1, 8, 3],
  [170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 195, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 243, 327, 405, 1, 8, 3],
  [170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 195, 233, 1, 16, 13, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79],
  [170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 195, 233, 1, 16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 609],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 235, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 243, 407, 2, 244, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 2, 70, 51, 59, 2, 52, 57, 79, 343, 611],
]

def CplXL5N4E2Chunk_19 : List (List Nat) := [
  [330, 152, 106, 96, 51, 59, 65, 75, 1, 16, 13, 2, 76, 66, 60, 52, 97, 1, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 235, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 243, 493, 613],
  [332, 116, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 76, 66, 60, 52, 97, 1, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 235, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 243, 495, 619],
  [16, 3, 1, 10, 4, 2, 2, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 237, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 243, 409, 2, 244, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 2, 70, 51, 59, 2, 52, 57, 79, 343, 625],
  [16, 3, 1, 10, 4, 2, 2, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 237, 277, 1, 16, 13],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 279, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 243, 499, 627],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 170, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 279, 333, 1, 16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 14, 15, 2, 240, 198, 172, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15],
  [86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 199, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 413, 2, 152, 106, 96, 51, 59, 65, 75, 1, 16, 13, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 8, 3],
  [86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 199, 2, 98, 51, 59, 65, 75, 1, 14, 15, 2, 76, 66, 60, 52, 95, 105, 151, 413, 1, 8, 3],
  [86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 199, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 415, 2, 116, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 8, 3],
  [86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 199, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 415, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 116, 51, 59, 1, 1, 3, 9, 2, 4, 15, 2, 76, 66, 60, 52, 97, 1, 1, 1, 1, 8, 3],
  [86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 199, 2, 98, 51, 59, 65, 75, 1, 16, 3, 1, 10, 4, 2, 2, 60, 52, 115, 415, 503, 631],
  [86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 199, 241, 281, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 52, 57, 1, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 351, 1, 506, 352, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 1, 284, 80, 58, 51, 1, 60, 52, 69, 1, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 243],
  [244, 98, 95, 105, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 96, 51, 59, 65, 75, 2, 66, 60, 52, 73, 103, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 74, 51, 59, 65, 2, 60, 52, 69, 85, 2, 70, 51, 59, 2, 52, 57, 79, 283, 2, 80, 58, 51, 1, 60, 52, 69, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 351, 505, 633],
  [4, 7, 2, 2, 2, 2, 70, 51, 59, 2, 52, 57, 79, 1, 1, 3, 9, 2, 4, 15, 2, 342, 284, 80, 58, 51, 1, 60, 52, 69, 1, 86, 70, 51, 59, 1, 66, 60, 52, 73, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 104, 74, 51, 59, 65, 1, 76, 66, 60, 52, 95, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 106, 96, 97, 243],
]

def CplXL5N4E2Chunk : Fin 20 → List (List Nat)
  | ⟨0, _⟩ => CplXL5N4E2Chunk_0
  | ⟨1, _⟩ => CplXL5N4E2Chunk_1
  | ⟨2, _⟩ => CplXL5N4E2Chunk_2
  | ⟨3, _⟩ => CplXL5N4E2Chunk_3
  | ⟨4, _⟩ => CplXL5N4E2Chunk_4
  | ⟨5, _⟩ => CplXL5N4E2Chunk_5
  | ⟨6, _⟩ => CplXL5N4E2Chunk_6
  | ⟨7, _⟩ => CplXL5N4E2Chunk_7
  | ⟨8, _⟩ => CplXL5N4E2Chunk_8
  | ⟨9, _⟩ => CplXL5N4E2Chunk_9
  | ⟨10, _⟩ => CplXL5N4E2Chunk_10
  | ⟨11, _⟩ => CplXL5N4E2Chunk_11
  | ⟨12, _⟩ => CplXL5N4E2Chunk_12
  | ⟨13, _⟩ => CplXL5N4E2Chunk_13
  | ⟨14, _⟩ => CplXL5N4E2Chunk_14
  | ⟨15, _⟩ => CplXL5N4E2Chunk_15
  | ⟨16, _⟩ => CplXL5N4E2Chunk_16
  | ⟨17, _⟩ => CplXL5N4E2Chunk_17
  | ⟨18, _⟩ => CplXL5N4E2Chunk_18
  | ⟨_ + 19, _⟩ => CplXL5N4E2Chunk_19

def W_CplXL5N4E2 (w : Word) : Prop := ∃ c : Fin 20, ∃ ns ∈ CplXL5N4E2Chunk c, w = decWord ns
def B_CplXL5N4E2 (w : Word) : Prop := ∃ c : Fin 20, ∃ ns ∈ CplXL5N4E2Chunk c, w = invWord (decWord ns)

theorem CplXL5N4E2_inv_iff (w : Word) : B_CplXL5N4E2 w ↔ W_CplXL5N4E2 (invWord w) := by
  constructor
  · rintro ⟨c, ns, hmem, rfl⟩; exact ⟨c, ns, hmem, invWord_invWord _⟩
  · rintro ⟨c, ns, hmem, h⟩; exact ⟨c, ns, hmem, by rw [← invWord_invWord w, h]⟩

def CplXL5N4E2H7U : Fin 7 → Word
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 29, .neg 26, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 37, .neg 26, .neg 30, .neg 33, .pos 1, .pos 30, .pos 26, .neg 35, .neg 43, .pos 1, .pos 35, .neg 26, .neg 30, .pos 1, .pos 26, .neg 29, .neg 40, .neg 54, .neg 60, .neg 1]
  | ⟨3, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 37, .neg 26, .neg 30, .neg 33, .pos 1, .pos 30, .pos 26, .neg 35, .neg 43, .pos 1, .pos 35, .neg 26, .neg 30, .pos 1, .pos 26, .neg 29, .neg 40, .neg 54, .neg 60, .neg 1]
  | ⟨4, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 37, .neg 26, .neg 30, .neg 33, .pos 1, .pos 30, .pos 26, .neg 35, .neg 43, .pos 1, .pos 35, .neg 26, .neg 30, .pos 1, .pos 26, .neg 29, .neg 40, .neg 54, .neg 60, .neg 1, .pos 8, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 29, .neg 26, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨5, _⟩ => [.pos 122, .pos 49, .neg 48, .neg 53, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 48, .neg 26, .neg 30, .neg 33, .neg 38, .pos 1, .pos 33, .pos 30, .pos 26, .neg 37, .neg 52, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 37, .neg 26, .neg 30, .neg 33, .pos 1, .pos 30, .pos 26, .neg 35, .neg 43, .pos 1, .pos 35, .neg 26, .neg 30, .pos 1, .pos 26, .neg 29, .neg 40, .neg 142, .neg 171, .neg 1]
  | ⟨_ + 6, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 26, .neg 29, .neg 1, .neg 1, .neg 1, .neg 1]

def CplXL5N4E2H7V : Fin 7 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4]
  | ⟨1, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 30, .pos 26, .neg 42, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.pos 4, .neg 2]
  | ⟨3, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 40, .pos 29, .neg 26, .neg 1, .pos 30, .pos 26, .neg 35, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨4, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 30, .pos 26, .neg 42, .neg 1, .pos 59, .pos 42, .neg 26, .neg 30, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 26, .neg 29, .neg 1, .pos 40, .pos 29, .neg 26, .neg 1, .pos 30, .pos 26, .neg 35, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨5, _⟩ => [.pos 4, .neg 2]
  | ⟨_ + 6, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 40, .pos 29, .neg 26, .neg 1, .pos 30, .pos 26, .neg 35, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 8, .pos 1, .pos 79, .pos 68, .pos 43, .pos 35, .neg 26, .neg 30, .neg 1, .pos 33, .pos 30, .pos 26, .neg 37, .neg 1, .pos 52, .pos 37, .neg 26, .neg 30, .neg 33, .neg 1, .pos 38, .pos 33, .pos 30, .pos 26, .neg 48, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]

def CplXL5N4E2ObsU : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 35, .neg 26, .neg 30, .pos 1, .pos 26, .neg 29, .neg 40, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1]
  | ⟨_ + 2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 48, .neg 26, .neg 30, .neg 33, .neg 38, .pos 1, .pos 33, .pos 30, .pos 26, .neg 37, .neg 52, .pos 1, .pos 37, .neg 26, .neg 30, .neg 33, .pos 1, .pos 30, .pos 26, .neg 35, .neg 43, .neg 68, .neg 79, .neg 1, .pos 8, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 35, .neg 26, .neg 30, .pos 1, .pos 26, .neg 29, .neg 40, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1]
def CplXL5N4E2ObsUPre : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 35, .neg 26, .neg 30, .pos 1, .pos 26, .neg 29, .neg 40, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8]
  | ⟨_ + 2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 48, .neg 26, .neg 30, .neg 33, .neg 38, .pos 1, .pos 33, .pos 30, .pos 26, .neg 37, .neg 52, .pos 1, .pos 37, .neg 26, .neg 30, .neg 33, .pos 1, .pos 30, .pos 26, .neg 35, .neg 43, .neg 68, .neg 79, .neg 1, .pos 8, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 35, .neg 26, .neg 30, .pos 1, .pos 26, .neg 29, .neg 40, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8]
def CplXL5N4E2ObsV : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 37, .neg 26, .neg 30, .neg 33, .pos 1, .pos 30, .pos 26, .neg 35, .neg 43, .pos 1, .pos 35, .neg 26, .neg 30, .pos 1, .pos 26, .neg 29, .neg 40, .neg 54, .neg 60, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 40, .pos 29, .neg 26, .neg 1, .pos 30, .pos 26, .neg 35, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨1, _⟩ => [.pos 171, .pos 142, .pos 40, .pos 29, .neg 26, .neg 1, .pos 30, .pos 26, .neg 35, .neg 1, .pos 43, .pos 35, .neg 26, .neg 30, .neg 1, .pos 33, .pos 30, .pos 26, .neg 37, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 52, .pos 37, .neg 26, .neg 30, .neg 33, .neg 1, .pos 38, .pos 33, .pos 30, .pos 26, .neg 48, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 53, .pos 48, .neg 49, .neg 122]
  | ⟨_ + 2, _⟩ => [.pos 60, .pos 54, .pos 40, .pos 29, .neg 26, .neg 1, .pos 30, .pos 26, .neg 35, .neg 1, .pos 43, .pos 35, .neg 26, .neg 30, .neg 1, .pos 33, .pos 30, .pos 26, .neg 37, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
def CplXL5N4E2ObsM1 : Word := [.pos 1]
def CplXL5N4E2ObsM2 : Word := [.pos 29, .neg 26]
def CplXL5N4E2ObsTail : Word := [.neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
def CplXL5N4E2ObsPre : Word := [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 37, .neg 26, .neg 30, .neg 33, .pos 1, .pos 30, .pos 26, .neg 35, .neg 43, .pos 1, .pos 35, .neg 26, .neg 30, .pos 1, .pos 26, .neg 29, .neg 40, .neg 54, .neg 60, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 40, .pos 29, .neg 26, .neg 1, .pos 30, .pos 26, .neg 35]
def CplXL5N4E2ObsP2 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 40]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 37, .neg 26, .neg 30, .neg 33, .pos 1, .pos 30, .pos 26, .neg 35, .neg 43, .pos 1, .pos 35, .neg 26, .neg 30, .pos 1, .pos 26, .neg 29, .neg 40, .neg 54, .pos 1, .pos 40]
  | ⟨_ + 2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 26, .neg 29, .neg 1, .pos 40]
def CplXL5N4E2ObsQ2 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 1, .pos 30, .pos 26, .neg 35, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 43, .pos 35, .neg 26, .neg 30, .neg 1, .pos 33, .pos 30, .pos 26, .neg 37, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 52, .pos 37, .neg 26, .neg 30, .neg 33, .neg 1, .pos 38, .pos 33, .pos 30, .pos 26, .neg 48, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 53, .pos 48, .neg 49, .neg 144]
  | ⟨1, _⟩ => [.neg 1, .pos 30, .pos 26, .neg 35, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 2, _⟩ => [.neg 1, .pos 30, .pos 26, .neg 35, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 8, .pos 1, .pos 79, .pos 68, .pos 43, .pos 35, .neg 26, .neg 30, .neg 1, .pos 33, .pos 30, .pos 26, .neg 37, .neg 1, .pos 52, .pos 37, .neg 26, .neg 30, .neg 33, .neg 1, .pos 38, .pos 33, .pos 30, .pos 26, .neg 48, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]

def CplXL5N4E2Nfa4OpNat (k : Nat) : Nfa4Op :=
  if Nat.ble k 296 then
    if Nat.ble k 124 then
      if Nat.ble k 69 then
        if Nat.ble k 36 then
          if Nat.ble k 19 then
            if Nat.ble k 12 then
              if Nat.ble k 6 then
                if Nat.ble k 5 then
                  if Nat.ble k 3 then
                    if Nat.beq k 3 then .mat m4_1 m4_2 m4_12 m4_8 else .id
                  else
                    if Nat.beq k 5 then .zero else .id
                else
                  if Nat.beq k 6 then .full else .id
              else
                if Nat.ble k 8 then
                  if Nat.beq k 8 then .mat m4_0 m4_9 m4_0 m4_14 else .id
                else
                  if Nat.beq k 12 then .zero else .id
            else
              if Nat.ble k 14 then
                if Nat.ble k 13 then
                  if Nat.beq k 13 then .mat m4_1 m4_10 m4_4 m4_8 else .id
                else
                  if Nat.beq k 14 then .mat m4_2 m4_0 m4_12 m4_1 else .id
              else
                if Nat.ble k 18 then
                  if Nat.beq k 18 then .zero else .id
                else
                  if Nat.beq k 19 then .zero else .id
          else
            if Nat.ble k 28 then
              if Nat.ble k 24 then
                if Nat.ble k 22 then
                  if Nat.beq k 22 then .zero else .id
                else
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
          if Nat.ble k 56 then
            if Nat.ble k 46 then
              if Nat.ble k 42 then
                if Nat.ble k 40 then
                  if Nat.ble k 38 then
                    if Nat.beq k 38 then .zero else .id
                  else
                    if Nat.beq k 40 then .zero else .id
                else
                  if Nat.beq k 42 then .zero else .id
              else
                if Nat.ble k 44 then
                  if Nat.beq k 44 then .zero else .id
                else
                  if Nat.beq k 46 then .zero else .id
            else
              if Nat.ble k 50 then
                if Nat.ble k 48 then
                  if Nat.beq k 48 then .zero else .id
                else
                  if Nat.beq k 50 then .zero else .id
              else
                if Nat.ble k 54 then
                  if Nat.beq k 54 then .zero else .id
                else
                  if Nat.beq k 56 then .zero else .id
          else
            if Nat.ble k 63 then
              if Nat.ble k 58 then
                if Nat.ble k 57 then
                  if Nat.beq k 57 then .mat m4_7 m4_1 m4_0 m4_11 else .id
                else
                  if Nat.beq k 58 then .mat m4_1 m4_5 m4_7 m4_4 else .id
              else
                if Nat.ble k 62 then
                  if Nat.beq k 62 then .zero else .id
                else
                  if Nat.beq k 63 then .full else .id
            else
              if Nat.ble k 65 then
                if Nat.ble k 64 then
                  if Nat.beq k 64 then .zero else .id
                else
                  if Nat.beq k 65 then .mat m4_9 m4_2 m4_12 m4_8 else .id
              else
                if Nat.ble k 68 then
                  if Nat.beq k 68 then .zero else .id
                else
                  if Nat.beq k 69 then .mat m4_1 m4_6 m4_2 m4_8 else .id
      else
        if Nat.ble k 92 then
          if Nat.ble k 82 then
            if Nat.ble k 76 then
              if Nat.ble k 73 then
                if Nat.ble k 72 then
                  if Nat.ble k 71 then
                    if Nat.beq k 71 then .full else .id
                  else
                    if Nat.beq k 72 then .zero else .id
                else
                  if Nat.beq k 73 then .mat m4_1 m4_2 m4_1 m4_5 else .id
              else
                if Nat.ble k 75 then
                  if Nat.beq k 75 then .mat m4_1 m4_2 m4_4 m4_0 else .id
                else
                  if Nat.beq k 76 then .mat m4_1 m4_2 m4_4 m4_0 else .id
            else
              if Nat.ble k 79 then
                if Nat.ble k 78 then
                  if Nat.beq k 78 then .zero else .id
                else
                  if Nat.beq k 79 then .mat m4_1 m4_2 m4_0 m4_10 else .id
              else
                if Nat.ble k 80 then
                  if Nat.beq k 80 then .mat m4_1 m4_1 m4_14 m4_11 else .id
                else
                  if Nat.beq k 82 then .zero else .id
          else
            if Nat.ble k 86 then
              if Nat.ble k 84 then
                if Nat.ble k 83 then
                  if Nat.beq k 83 then .mat m4_2 m4_2 m4_4 m4_8 else .id
                else
                  if Nat.beq k 84 then .mat m4_2 m4_2 m4_4 m4_8 else .id
              else
                if Nat.ble k 85 then
                  if Nat.beq k 85 then .mat m4_0 m4_11 m4_13 m4_8 else .id
                else
                  if Nat.beq k 86 then .mat m4_5 m4_3 m4_9 m4_1 else .id
            else
              if Nat.ble k 88 then
                if Nat.ble k 87 then
                  if Nat.beq k 87 then .full else .id
                else
                  if Nat.beq k 88 then .zero else .id
              else
                if Nat.ble k 90 then
                  if Nat.beq k 90 then .zero else .id
                else
                  if Nat.beq k 92 then .zero else .id
        else
          if Nat.ble k 104 then
            if Nat.ble k 98 then
              if Nat.ble k 95 then
                if Nat.ble k 94 then
                  if Nat.beq k 94 then .zero else .id
                else
                  if Nat.beq k 95 then .mat m4_1 m4_2 m4_4 m4_10 else .id
              else
                if Nat.ble k 97 then
                  if Nat.beq k 97 then .mat m4_13 m4_2 m4_1 m4_8 else .id
                else
                  if Nat.beq k 98 then .mat m4_1 m4_0 m4_4 m4_8 else .id
            else
              if Nat.ble k 102 then
                if Nat.ble k 100 then
                  if Nat.beq k 100 then .zero else .id
                else
                  if Nat.beq k 102 then .zero else .id
              else
                if Nat.ble k 103 then
                  if Nat.beq k 103 then .mat m4_8 m4_2 m4_3 m4_3 else .id
                else
                  if Nat.beq k 104 then .mat m4_1 m4_15 m4_11 m4_5 else .id
          else
            if Nat.ble k 113 then
              if Nat.ble k 110 then
                if Nat.ble k 106 then
                  if Nat.beq k 106 then .mat m4_12 m4_10 m4_5 m4_8 else .id
                else
                  if Nat.beq k 110 then .zero else .id
              else
                if Nat.ble k 112 then
                  if Nat.beq k 112 then .mat m4_6 m4_2 m4_4 m4_8 else .id
                else
                  if Nat.beq k 113 then .full else .id
            else
              if Nat.ble k 115 then
                if Nat.ble k 114 then
                  if Nat.beq k 114 then .zero else .id
                else
                  if Nat.beq k 115 then .mat m4_10 m4_2 m4_4 m4_8 else .id
              else
                if Nat.ble k 116 then
                  if Nat.beq k 116 then .mat m4_4 m4_2 m4_15 m4_8 else .id
                else
                  if Nat.beq k 124 then .mat m4_1 m4_4 m4_9 m4_11 else .id
    else
      if Nat.ble k 210 then
        if Nat.ble k 170 then
          if Nat.ble k 146 then
            if Nat.ble k 132 then
              if Nat.ble k 130 then
                if Nat.ble k 128 then
                  if Nat.ble k 126 then
                    if Nat.beq k 126 then .mat m4_0 m4_2 m4_4 m4_8 else .id
                  else
                    if Nat.beq k 128 then .zero else .id
                else
                  if Nat.beq k 130 then .zero else .id
              else
                if Nat.ble k 131 then
                  if Nat.beq k 131 then .full else .id
                else
                  if Nat.beq k 132 then .zero else .id
            else
              if Nat.ble k 140 then
                if Nat.ble k 135 then
                  if Nat.beq k 135 then .mat m4_1 m4_2 m4_4 m4_14 else .id
                else
                  if Nat.beq k 140 then .mat m4_1 m4_0 m4_15 m4_8 else .id
              else
                if Nat.ble k 144 then
                  if Nat.beq k 144 then .mat m4_0 m4_2 m4_4 m4_8 else .id
                else
                  if Nat.beq k 146 then .zero else .id
          else
            if Nat.ble k 156 then
              if Nat.ble k 149 then
                if Nat.ble k 148 then
                  if Nat.beq k 148 then .zero else .id
                else
                  if Nat.beq k 149 then .mat m4_1 m4_2 m4_10 m4_8 else .id
              else
                if Nat.ble k 152 then
                  if Nat.beq k 152 then .mat m4_2 m4_2 m4_4 m4_8 else .id
                else
                  if Nat.beq k 156 then .zero else .id
            else
              if Nat.ble k 160 then
                if Nat.ble k 158 then
                  if Nat.beq k 158 then .mat m4_0 m4_0 m4_4 m4_8 else .id
                else
                  if Nat.beq k 160 then .mat m4_0 m4_2 m4_4 m4_8 else .id
              else
                if Nat.ble k 164 then
                  if Nat.beq k 164 then .mat m4_0 m4_0 m4_4 m4_8 else .id
                else
                  if Nat.beq k 170 then .mat m4_10 m4_4 m4_14 m4_2 else .id
        else
          if Nat.ble k 192 then
            if Nat.ble k 180 then
              if Nat.ble k 176 then
                if Nat.ble k 174 then
                  if Nat.ble k 172 then
                    if Nat.beq k 172 then .mat m4_0 m4_2 m4_4 m4_8 else .id
                  else
                    if Nat.beq k 174 then .zero else .id
                else
                  if Nat.beq k 176 then .zero else .id
              else
                if Nat.ble k 178 then
                  if Nat.beq k 178 then .zero else .id
                else
                  if Nat.beq k 180 then .mat m4_1 m4_9 m4_4 m4_13 else .id
            else
              if Nat.ble k 186 then
                if Nat.ble k 182 then
                  if Nat.beq k 182 then .zero else .id
                else
                  if Nat.beq k 186 then .zero else .id
              else
                if Nat.ble k 188 then
                  if Nat.beq k 188 then .zero else .id
                else
                  if Nat.beq k 192 then .zero else .id
          else
            if Nat.ble k 202 then
              if Nat.ble k 196 then
                if Nat.ble k 195 then
                  if Nat.beq k 195 then .mat m4_1 m4_8 m4_4 m4_8 else .id
                else
                  if Nat.beq k 196 then .mat m4_0 m4_2 m4_4 m4_8 else .id
              else
                if Nat.ble k 200 then
                  if Nat.beq k 200 then .mat m4_0 m4_2 m4_4 m4_8 else .id
                else
                  if Nat.beq k 202 then .zero else .id
            else
              if Nat.ble k 206 then
                if Nat.ble k 204 then
                  if Nat.beq k 204 then .zero else .id
                else
                  if Nat.beq k 206 then .zero else .id
              else
                if Nat.ble k 208 then
                  if Nat.beq k 208 then .zero else .id
                else
                  if Nat.beq k 210 then .zero else .id
      else
        if Nat.ble k 260 then
          if Nat.ble k 238 then
            if Nat.ble k 230 then
              if Nat.ble k 218 then
                if Nat.ble k 214 then
                  if Nat.ble k 212 then
                    if Nat.beq k 212 then .zero else .id
                  else
                    if Nat.beq k 214 then .zero else .id
                else
                  if Nat.beq k 218 then .zero else .id
              else
                if Nat.ble k 226 then
                  if Nat.beq k 226 then .zero else .id
                else
                  if Nat.beq k 230 then .zero else .id
            else
              if Nat.ble k 234 then
                if Nat.ble k 232 then
                  if Nat.beq k 232 then .zero else .id
                else
                  if Nat.beq k 234 then .mat m4_1 m4_0 m4_4 m4_8 else .id
              else
                if Nat.ble k 237 then
                  if Nat.beq k 237 then .mat m4_1 m4_1 m4_4 m4_8 else .id
                else
                  if Nat.beq k 238 then .mat m4_0 m4_0 m4_4 m4_8 else .id
          else
            if Nat.ble k 250 then
              if Nat.ble k 246 then
                if Nat.ble k 242 then
                  if Nat.beq k 242 then .zero else .id
                else
                  if Nat.beq k 246 then .mat m4_2 m4_2 m4_4 m4_8 else .id
              else
                if Nat.ble k 248 then
                  if Nat.beq k 248 then .zero else .id
                else
                  if Nat.beq k 250 then .zero else .id
            else
              if Nat.ble k 254 then
                if Nat.ble k 252 then
                  if Nat.beq k 252 then .zero else .id
                else
                  if Nat.beq k 254 then .zero else .id
              else
                if Nat.ble k 256 then
                  if Nat.beq k 256 then .zero else .id
                else
                  if Nat.beq k 260 then .zero else .id
        else
          if Nat.ble k 280 then
            if Nat.ble k 268 then
              if Nat.ble k 264 then
                if Nat.ble k 262 then
                  if Nat.beq k 262 then .zero else .id
                else
                  if Nat.beq k 264 then .zero else .id
              else
                if Nat.ble k 266 then
                  if Nat.beq k 266 then .zero else .id
                else
                  if Nat.beq k 268 then .zero else .id
            else
              if Nat.ble k 274 then
                if Nat.ble k 272 then
                  if Nat.beq k 272 then .zero else .id
                else
                  if Nat.beq k 274 then .zero else .id
              else
                if Nat.ble k 276 then
                  if Nat.beq k 276 then .zero else .id
                else
                  if Nat.beq k 280 then .zero else .id
          else
            if Nat.ble k 288 then
              if Nat.ble k 283 then
                if Nat.ble k 282 then
                  if Nat.beq k 282 then .zero else .id
                else
                  if Nat.beq k 283 then .mat m4_1 m4_2 m4_4 m4_3 else .id
              else
                if Nat.ble k 286 then
                  if Nat.beq k 286 then .zero else .id
                else
                  if Nat.beq k 288 then .mat m4_0 m4_2 m4_4 m4_8 else .id
            else
              if Nat.ble k 292 then
                if Nat.ble k 290 then
                  if Nat.beq k 290 then .zero else .id
                else
                  if Nat.beq k 292 then .zero else .id
              else
                if Nat.ble k 294 then
                  if Nat.beq k 294 then .zero else .id
                else
                  if Nat.beq k 296 then .zero else .id
  else
    if Nat.ble k 446 then
      if Nat.ble k 374 then
        if Nat.ble k 334 then
          if Nat.ble k 316 then
            if Nat.ble k 306 then
              if Nat.ble k 302 then
                if Nat.ble k 300 then
                  if Nat.ble k 298 then
                    if Nat.beq k 298 then .zero else .id
                  else
                    if Nat.beq k 300 then .zero else .id
                else
                  if Nat.beq k 302 then .zero else .id
              else
                if Nat.ble k 304 then
                  if Nat.beq k 304 then .zero else .id
                else
                  if Nat.beq k 306 then .zero else .id
            else
              if Nat.ble k 310 then
                if Nat.ble k 308 then
                  if Nat.beq k 308 then .zero else .id
                else
                  if Nat.beq k 310 then .zero else .id
              else
                if Nat.ble k 314 then
                  if Nat.beq k 314 then .zero else .id
                else
                  if Nat.beq k 316 then .zero else .id
          else
            if Nat.ble k 324 then
              if Nat.ble k 320 then
                if Nat.ble k 318 then
                  if Nat.beq k 318 then .zero else .id
                else
                  if Nat.beq k 320 then .zero else .id
              else
                if Nat.ble k 322 then
                  if Nat.beq k 322 then .zero else .id
                else
                  if Nat.beq k 324 then .zero else .id
            else
              if Nat.ble k 328 then
                if Nat.ble k 326 then
                  if Nat.beq k 326 then .zero else .id
                else
                  if Nat.beq k 328 then .zero else .id
              else
                if Nat.ble k 332 then
                  if Nat.beq k 332 then .mat m4_10 m4_2 m4_4 m4_8 else .id
                else
                  if Nat.beq k 334 then .zero else .id
        else
          if Nat.ble k 356 then
            if Nat.ble k 345 then
              if Nat.ble k 340 then
                if Nat.ble k 338 then
                  if Nat.ble k 335 then
                    if Nat.beq k 335 then .zero else .id
                  else
                    if Nat.beq k 338 then .zero else .id
                else
                  if Nat.beq k 340 then .zero else .id
              else
                if Nat.ble k 342 then
                  if Nat.beq k 342 then .mat m4_0 m4_8 m4_4 m4_8 else .id
                else
                  if Nat.beq k 345 then .mat m4_1 m4_2 m4_4 m4_0 else .id
            else
              if Nat.ble k 350 then
                if Nat.ble k 348 then
                  if Nat.beq k 348 then .zero else .id
                else
                  if Nat.beq k 350 then .zero else .id
              else
                if Nat.ble k 354 then
                  if Nat.beq k 354 then .mat m4_0 m4_2 m4_4 m4_8 else .id
                else
                  if Nat.beq k 356 then .zero else .id
          else
            if Nat.ble k 364 then
              if Nat.ble k 360 then
                if Nat.ble k 358 then
                  if Nat.beq k 358 then .zero else .id
                else
                  if Nat.beq k 360 then .zero else .id
              else
                if Nat.ble k 362 then
                  if Nat.beq k 362 then .zero else .id
                else
                  if Nat.beq k 364 then .zero else .id
            else
              if Nat.ble k 370 then
                if Nat.ble k 366 then
                  if Nat.beq k 366 then .zero else .id
                else
                  if Nat.beq k 370 then .zero else .id
              else
                if Nat.ble k 372 then
                  if Nat.beq k 372 then .zero else .id
                else
                  if Nat.beq k 374 then .zero else .id
      else
        if Nat.ble k 412 then
          if Nat.ble k 394 then
            if Nat.ble k 384 then
              if Nat.ble k 380 then
                if Nat.ble k 378 then
                  if Nat.ble k 376 then
                    if Nat.beq k 376 then .zero else .id
                  else
                    if Nat.beq k 378 then .zero else .id
                else
                  if Nat.beq k 380 then .zero else .id
              else
                if Nat.ble k 382 then
                  if Nat.beq k 382 then .mat m4_10 m4_2 m4_4 m4_8 else .id
                else
                  if Nat.beq k 384 then .zero else .id
            else
              if Nat.ble k 390 then
                if Nat.ble k 386 then
                  if Nat.beq k 386 then .zero else .id
                else
                  if Nat.beq k 390 then .zero else .id
              else
                if Nat.ble k 392 then
                  if Nat.beq k 392 then .zero else .id
                else
                  if Nat.beq k 394 then .zero else .id
          else
            if Nat.ble k 404 then
              if Nat.ble k 400 then
                if Nat.ble k 396 then
                  if Nat.beq k 396 then .zero else .id
                else
                  if Nat.beq k 400 then .zero else .id
              else
                if Nat.ble k 402 then
                  if Nat.beq k 402 then .zero else .id
                else
                  if Nat.beq k 404 then .zero else .id
            else
              if Nat.ble k 408 then
                if Nat.ble k 406 then
                  if Nat.beq k 406 then .zero else .id
                else
                  if Nat.beq k 408 then .zero else .id
              else
                if Nat.ble k 410 then
                  if Nat.beq k 410 then .zero else .id
                else
                  if Nat.beq k 412 then .zero else .id
        else
          if Nat.ble k 428 then
            if Nat.ble k 420 then
              if Nat.ble k 416 then
                if Nat.ble k 414 then
                  if Nat.beq k 414 then .zero else .id
                else
                  if Nat.beq k 416 then .zero else .id
              else
                if Nat.ble k 418 then
                  if Nat.beq k 418 then .zero else .id
                else
                  if Nat.beq k 420 then .zero else .id
            else
              if Nat.ble k 424 then
                if Nat.ble k 422 then
                  if Nat.beq k 422 then .zero else .id
                else
                  if Nat.beq k 424 then .zero else .id
              else
                if Nat.ble k 426 then
                  if Nat.beq k 426 then .zero else .id
                else
                  if Nat.beq k 428 then .zero else .id
          else
            if Nat.ble k 436 then
              if Nat.ble k 432 then
                if Nat.ble k 430 then
                  if Nat.beq k 430 then .zero else .id
                else
                  if Nat.beq k 432 then .zero else .id
              else
                if Nat.ble k 434 then
                  if Nat.beq k 434 then .zero else .id
                else
                  if Nat.beq k 436 then .zero else .id
            else
              if Nat.ble k 440 then
                if Nat.ble k 438 then
                  if Nat.beq k 438 then .zero else .id
                else
                  if Nat.beq k 440 then .zero else .id
              else
                if Nat.ble k 442 then
                  if Nat.beq k 442 then .zero else .id
                else
                  if Nat.beq k 446 then .zero else .id
    else
      if Nat.ble k 518 then
        if Nat.ble k 482 then
          if Nat.ble k 466 then
            if Nat.ble k 458 then
              if Nat.ble k 454 then
                if Nat.ble k 450 then
                  if Nat.ble k 448 then
                    if Nat.beq k 448 then .zero else .id
                  else
                    if Nat.beq k 450 then .zero else .id
                else
                  if Nat.beq k 454 then .zero else .id
              else
                if Nat.ble k 456 then
                  if Nat.beq k 456 then .zero else .id
                else
                  if Nat.beq k 458 then .zero else .id
            else
              if Nat.ble k 462 then
                if Nat.ble k 460 then
                  if Nat.beq k 460 then .zero else .id
                else
                  if Nat.beq k 462 then .zero else .id
              else
                if Nat.ble k 464 then
                  if Nat.beq k 464 then .zero else .id
                else
                  if Nat.beq k 466 then .zero else .id
          else
            if Nat.ble k 474 then
              if Nat.ble k 469 then
                if Nat.ble k 468 then
                  if Nat.beq k 468 then .zero else .id
                else
                  if Nat.beq k 469 then .zero else .id
              else
                if Nat.ble k 472 then
                  if Nat.beq k 472 then .zero else .id
                else
                  if Nat.beq k 474 then .zero else .id
            else
              if Nat.ble k 478 then
                if Nat.ble k 476 then
                  if Nat.beq k 476 then .zero else .id
                else
                  if Nat.beq k 478 then .zero else .id
              else
                if Nat.ble k 480 then
                  if Nat.beq k 480 then .zero else .id
                else
                  if Nat.beq k 482 then .zero else .id
        else
          if Nat.ble k 498 then
            if Nat.ble k 490 then
              if Nat.ble k 486 then
                if Nat.ble k 484 then
                  if Nat.beq k 484 then .zero else .id
                else
                  if Nat.beq k 486 then .zero else .id
              else
                if Nat.ble k 488 then
                  if Nat.beq k 488 then .zero else .id
                else
                  if Nat.beq k 490 then .zero else .id
            else
              if Nat.ble k 494 then
                if Nat.ble k 492 then
                  if Nat.beq k 492 then .zero else .id
                else
                  if Nat.beq k 494 then .zero else .id
              else
                if Nat.ble k 496 then
                  if Nat.beq k 496 then .zero else .id
                else
                  if Nat.beq k 498 then .zero else .id
          else
            if Nat.ble k 508 then
              if Nat.ble k 502 then
                if Nat.ble k 500 then
                  if Nat.beq k 500 then .zero else .id
                else
                  if Nat.beq k 502 then .zero else .id
              else
                if Nat.ble k 504 then
                  if Nat.beq k 504 then .zero else .id
                else
                  if Nat.beq k 508 then .zero else .id
            else
              if Nat.ble k 512 then
                if Nat.ble k 510 then
                  if Nat.beq k 510 then .zero else .id
                else
                  if Nat.beq k 512 then .zero else .id
              else
                if Nat.ble k 516 then
                  if Nat.beq k 516 then .zero else .id
                else
                  if Nat.beq k 518 then .zero else .id
      else
        if Nat.ble k 580 then
          if Nat.ble k 542 then
            if Nat.ble k 532 then
              if Nat.ble k 524 then
                if Nat.ble k 522 then
                  if Nat.ble k 520 then
                    if Nat.beq k 520 then .zero else .id
                  else
                    if Nat.beq k 522 then .zero else .id
                else
                  if Nat.beq k 524 then .zero else .id
              else
                if Nat.ble k 530 then
                  if Nat.beq k 530 then .zero else .id
                else
                  if Nat.beq k 532 then .zero else .id
            else
              if Nat.ble k 538 then
                if Nat.ble k 536 then
                  if Nat.beq k 536 then .zero else .id
                else
                  if Nat.beq k 538 then .zero else .id
              else
                if Nat.ble k 540 then
                  if Nat.beq k 540 then .zero else .id
                else
                  if Nat.beq k 542 then .zero else .id
          else
            if Nat.ble k 566 then
              if Nat.ble k 560 then
                if Nat.ble k 548 then
                  if Nat.beq k 548 then .zero else .id
                else
                  if Nat.beq k 560 then .zero else .id
              else
                if Nat.ble k 562 then
                  if Nat.beq k 562 then .zero else .id
                else
                  if Nat.beq k 566 then .zero else .id
            else
              if Nat.ble k 570 then
                if Nat.ble k 568 then
                  if Nat.beq k 568 then .zero else .id
                else
                  if Nat.beq k 570 then .zero else .id
              else
                if Nat.ble k 576 then
                  if Nat.beq k 576 then .zero else .id
                else
                  if Nat.beq k 580 then .zero else .id
        else
          if Nat.ble k 608 then
            if Nat.ble k 594 then
              if Nat.ble k 588 then
                if Nat.ble k 582 then
                  if Nat.beq k 582 then .zero else .id
                else
                  if Nat.beq k 588 then .zero else .id
              else
                if Nat.ble k 592 then
                  if Nat.beq k 592 then .zero else .id
                else
                  if Nat.beq k 594 then .zero else .id
            else
              if Nat.ble k 602 then
                if Nat.ble k 596 then
                  if Nat.beq k 596 then .zero else .id
                else
                  if Nat.beq k 602 then .zero else .id
              else
                if Nat.ble k 604 then
                  if Nat.beq k 604 then .zero else .id
                else
                  if Nat.beq k 608 then .zero else .id
          else
            if Nat.ble k 620 then
              if Nat.ble k 612 then
                if Nat.ble k 610 then
                  if Nat.beq k 610 then .zero else .id
                else
                  if Nat.beq k 612 then .zero else .id
              else
                if Nat.ble k 614 then
                  if Nat.beq k 614 then .zero else .id
                else
                  if Nat.beq k 620 then .zero else .id
            else
              if Nat.ble k 628 then
                if Nat.ble k 626 then
                  if Nat.beq k 626 then .zero else .id
                else
                  if Nat.beq k 628 then .zero else .id
              else
                if Nat.ble k 632 then
                  if Nat.beq k 632 then .zero else .id
                else
                  if Nat.beq k 634 then .zero else .id

def CplXL5N4E2NFA4 : PromiseSafeNFA 4 := nfa4OfOp (fun l => CplXL5N4E2Nfa4OpNat (encLetter l))

def checkCplXL5N4E2WordNat (ns : List Nat) : Bool :=
  checkPdNatWord ns && evalNfa4Nat CplXL5N4E2Nfa4OpNat ns && !(evalNfa4Nat CplXL5N4E2Nfa4OpNat (invWordNat ns))

section
set_option maxRecDepth 16384
private theorem CplXL5N4E2Chunk_0_ok : CplXL5N4E2Chunk_0.all checkCplXL5N4E2WordNat = true := by rfl
private theorem CplXL5N4E2Chunk_1_ok : CplXL5N4E2Chunk_1.all checkCplXL5N4E2WordNat = true := by rfl
private theorem CplXL5N4E2Chunk_2_ok : CplXL5N4E2Chunk_2.all checkCplXL5N4E2WordNat = true := by rfl
private theorem CplXL5N4E2Chunk_3_ok : CplXL5N4E2Chunk_3.all checkCplXL5N4E2WordNat = true := by rfl
private theorem CplXL5N4E2Chunk_4_ok : CplXL5N4E2Chunk_4.all checkCplXL5N4E2WordNat = true := by rfl
private theorem CplXL5N4E2Chunk_5_ok : CplXL5N4E2Chunk_5.all checkCplXL5N4E2WordNat = true := by rfl
private theorem CplXL5N4E2Chunk_6_ok : CplXL5N4E2Chunk_6.all checkCplXL5N4E2WordNat = true := by rfl
private theorem CplXL5N4E2Chunk_7_ok : CplXL5N4E2Chunk_7.all checkCplXL5N4E2WordNat = true := by rfl
private theorem CplXL5N4E2Chunk_8_ok : CplXL5N4E2Chunk_8.all checkCplXL5N4E2WordNat = true := by rfl
private theorem CplXL5N4E2Chunk_9_ok : CplXL5N4E2Chunk_9.all checkCplXL5N4E2WordNat = true := by rfl
private theorem CplXL5N4E2Chunk_10_ok : CplXL5N4E2Chunk_10.all checkCplXL5N4E2WordNat = true := by rfl
private theorem CplXL5N4E2Chunk_11_ok : CplXL5N4E2Chunk_11.all checkCplXL5N4E2WordNat = true := by rfl
private theorem CplXL5N4E2Chunk_12_ok : CplXL5N4E2Chunk_12.all checkCplXL5N4E2WordNat = true := by rfl
private theorem CplXL5N4E2Chunk_13_ok : CplXL5N4E2Chunk_13.all checkCplXL5N4E2WordNat = true := by rfl
private theorem CplXL5N4E2Chunk_14_ok : CplXL5N4E2Chunk_14.all checkCplXL5N4E2WordNat = true := by rfl
private theorem CplXL5N4E2Chunk_15_ok : CplXL5N4E2Chunk_15.all checkCplXL5N4E2WordNat = true := by rfl
private theorem CplXL5N4E2Chunk_16_ok : CplXL5N4E2Chunk_16.all checkCplXL5N4E2WordNat = true := by rfl
private theorem CplXL5N4E2Chunk_17_ok : CplXL5N4E2Chunk_17.all checkCplXL5N4E2WordNat = true := by rfl
private theorem CplXL5N4E2Chunk_18_ok : CplXL5N4E2Chunk_18.all checkCplXL5N4E2WordNat = true := by rfl
private theorem CplXL5N4E2Chunk_19_ok : CplXL5N4E2Chunk_19.all checkCplXL5N4E2WordNat = true := by rfl

private theorem CplXL5N4E2Chunk_all_ok : ∀ c : Fin 20, (CplXL5N4E2Chunk c).all checkCplXL5N4E2WordNat = true
  | ⟨0, _⟩ => CplXL5N4E2Chunk_0_ok
  | ⟨1, _⟩ => CplXL5N4E2Chunk_1_ok
  | ⟨2, _⟩ => CplXL5N4E2Chunk_2_ok
  | ⟨3, _⟩ => CplXL5N4E2Chunk_3_ok
  | ⟨4, _⟩ => CplXL5N4E2Chunk_4_ok
  | ⟨5, _⟩ => CplXL5N4E2Chunk_5_ok
  | ⟨6, _⟩ => CplXL5N4E2Chunk_6_ok
  | ⟨7, _⟩ => CplXL5N4E2Chunk_7_ok
  | ⟨8, _⟩ => CplXL5N4E2Chunk_8_ok
  | ⟨9, _⟩ => CplXL5N4E2Chunk_9_ok
  | ⟨10, _⟩ => CplXL5N4E2Chunk_10_ok
  | ⟨11, _⟩ => CplXL5N4E2Chunk_11_ok
  | ⟨12, _⟩ => CplXL5N4E2Chunk_12_ok
  | ⟨13, _⟩ => CplXL5N4E2Chunk_13_ok
  | ⟨14, _⟩ => CplXL5N4E2Chunk_14_ok
  | ⟨15, _⟩ => CplXL5N4E2Chunk_15_ok
  | ⟨16, _⟩ => CplXL5N4E2Chunk_16_ok
  | ⟨17, _⟩ => CplXL5N4E2Chunk_17_ok
  | ⟨18, _⟩ => CplXL5N4E2Chunk_18_ok
  | ⟨_ + 19, _⟩ => CplXL5N4E2Chunk_19_ok

private theorem CplXL5N4E2_h7_W : ∀ i : Fin 7, W_CplXL5N4E2 (CplXL5N4E2H7U i ++ CplXL5N4E2H7V i)
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, CplXL5N4E2Chunk_0[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨1, by decide⟩, CplXL5N4E2Chunk_1[16]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨3, by decide⟩, CplXL5N4E2Chunk_3[9]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨3, _⟩ => ⟨⟨4, by decide⟩, CplXL5N4E2Chunk_4[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨4, _⟩ => ⟨⟨10, by decide⟩, CplXL5N4E2Chunk_10[7]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨5, _⟩ => ⟨⟨15, by decide⟩, CplXL5N4E2Chunk_15[3]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨_ + 6, _⟩ => ⟨⟨17, by decide⟩, CplXL5N4E2Chunk_17[6]'(by decide), List.getElem_mem (by decide), by rfl⟩

private theorem CplXL5N4E2_h7_B : ∀ i j : Fin 7, H7E2Edge i j → B_CplXL5N4E2 (CplXL5N4E2H7U i ++ CplXL5N4E2H7V j) := by
  intro i j h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨0, by decide⟩, CplXL5N4E2Chunk_0[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨1, by decide⟩, CplXL5N4E2Chunk_1[14]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨0, by decide⟩, CplXL5N4E2Chunk_0[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨13, by decide⟩, CplXL5N4E2Chunk_13[2]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨1, by decide⟩, CplXL5N4E2Chunk_1[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨3, by decide⟩, CplXL5N4E2Chunk_3[5]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨1, by decide⟩, CplXL5N4E2Chunk_1[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨17, by decide⟩, CplXL5N4E2Chunk_17[7]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨17, by decide⟩, CplXL5N4E2Chunk_17[7]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨6, by decide⟩, CplXL5N4E2Chunk_6[7]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨6, by decide⟩, CplXL5N4E2Chunk_6[7]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨19, by decide⟩, CplXL5N4E2Chunk_19[15]'(by decide), List.getElem_mem (by decide), by rfl⟩

private theorem CplXL5N4E2_obs_diag : ∀ i : Fin 3, W_CplXL5N4E2 (CplXL5N4E2ObsU i ++ CplXL5N4E2ObsV i)
  | ⟨0, _⟩ => ⟨⟨4, by decide⟩, CplXL5N4E2Chunk_4[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨19, by decide⟩, CplXL5N4E2Chunk_19[15]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨_ + 2, _⟩ => ⟨⟨17, by decide⟩, CplXL5N4E2Chunk_17[7]'(by decide), List.getElem_mem (by decide), by rfl⟩

private theorem CplXL5N4E2_obs_upper : ∀ i j : Fin 3, i.val < j.val → B_CplXL5N4E2 (CplXL5N4E2ObsU i ++ CplXL5N4E2ObsV j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨15, by decide⟩, CplXL5N4E2Chunk_15[3]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨3, by decide⟩, CplXL5N4E2Chunk_3[9]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨4, by decide⟩, CplXL5N4E2Chunk_4[0]'(by decide), List.getElem_mem (by decide), by rfl⟩

private theorem CplXL5N4E2_obs_ann : ∀ i : Fin 3, B_CplXL5N4E2 (CplXL5N4E2ObsU i ++ (CplXL5N4E2ObsM1 ++ (CplXL5N4E2ObsM1 ++ (CplXL5N4E2ObsM1 ++ (CplXL5N4E2ObsM2 ++ CplXL5N4E2ObsTail)))))
  | ⟨0, _⟩ => ⟨⟨1, by decide⟩, CplXL5N4E2Chunk_1[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨1, by decide⟩, CplXL5N4E2Chunk_1[22]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨_ + 2, _⟩ => ⟨⟨17, by decide⟩, CplXL5N4E2Chunk_17[6]'(by decide), List.getElem_mem (by decide), by rfl⟩

private theorem CplXL5N4E2_obs_pre : W_CplXL5N4E2 (CplXL5N4E2ObsPre ++ CplXL5N4E2ObsTail) :=
  ⟨⟨4, by decide⟩, CplXL5N4E2Chunk_4[0]'(by decide), List.getElem_mem (by decide), by rfl⟩

private theorem CplXL5N4E2_obs_m1_eq : ∀ i : Fin 3, CplXL5N4E2ObsUPre i ++ CplXL5N4E2ObsM1 = CplXL5N4E2ObsU i
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨_ + 2, _⟩ => rfl

private theorem CplXL5N4E2_obs_p2_diag : ∀ i : Fin 3, W_CplXL5N4E2 ((CplXL5N4E2ObsP2 i ++ CplXL5N4E2ObsM2) ++ CplXL5N4E2ObsQ2 i)
  | ⟨0, _⟩ => ⟨⟨7, by decide⟩, CplXL5N4E2Chunk_7[7]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨2, by decide⟩, CplXL5N4E2Chunk_2[11]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨_ + 2, _⟩ => ⟨⟨17, by decide⟩, CplXL5N4E2Chunk_17[4]'(by decide), List.getElem_mem (by decide), by rfl⟩

private theorem CplXL5N4E2_obs_p2_upper : ∀ i j : Fin 3, i.val < j.val → B_CplXL5N4E2 ((CplXL5N4E2ObsP2 i ++ CplXL5N4E2ObsM2) ++ CplXL5N4E2ObsQ2 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨1, by decide⟩, CplXL5N4E2Chunk_1[8]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨10, by decide⟩, CplXL5N4E2Chunk_10[8]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨17, by decide⟩, CplXL5N4E2Chunk_17[5]'(by decide), List.getElem_mem (by decide), by rfl⟩
end

theorem theorem_CplXL5N4E2_rK_ge_4_every_field (K : Type) [FieldK K] :
    utCplXL5N4E2.isClosed 0 = true ∧
    (∀ w, B_CplXL5N4E2 w ↔ W_CplXL5N4E2 (invWord w)) ∧
    (∀ w, W_CplXL5N4E2 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_CplXL5N4E2 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_CplXL5N4E2 B_CplXL5N4E2) := by
  have htri3 := (theorem_triangular_Km_rank_ge_m K 3 W_CplXL5N4E2 B_CplXL5N4E2 CplXL5N4E2ObsU CplXL5N4E2ObsV
    CplXL5N4E2_obs_diag CplXL5N4E2_obs_upper).1
  have hno3 : ∀ rep : LinearRep K 3, ¬ SignedPromiseCertifies rep W_CplXL5N4E2 B_CplXL5N4E2 :=
    theorem_semigroup_invertibility_rank_gt K W_CplXL5N4E2 B_CplXL5N4E2
      CplXL5N4E2ObsU CplXL5N4E2ObsV CplXL5N4E2_obs_diag CplXL5N4E2_obs_upper
      CplXL5N4E2ObsM1 CplXL5N4E2ObsM2 CplXL5N4E2ObsPre CplXL5N4E2ObsTail CplXL5N4E2_obs_ann CplXL5N4E2_obs_pre
      CplXL5N4E2ObsUPre CplXL5N4E2ObsV
      (fun i => by rw [CplXL5N4E2_obs_m1_eq i]; exact CplXL5N4E2_obs_diag i)
      (fun i j hij => by rw [CplXL5N4E2_obs_m1_eq i]; exact CplXL5N4E2_obs_upper i j hij)
      CplXL5N4E2ObsP2 CplXL5N4E2ObsQ2 CplXL5N4E2_obs_p2_diag CplXL5N4E2_obs_p2_upper
  refine ⟨utCplXL5N4E2_isClosed, CplXL5N4E2_inv_iff, ?_, ?_, ?_⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := List.all_eq_true.mp (CplXL5N4E2Chunk_all_ok c) ns hmem
    simp only [checkCplXL5N4E2WordNat, Bool.and_eq_true] at hc
    have hpd := pd_of_checkPdNatWord hc.1.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := List.all_eq_true.mp (CplXL5N4E2Chunk_all_ok c) ns hmem
    simp only [checkCplXL5N4E2WordNat, Bool.and_eq_true] at hc
    have hpd := pd_of_checkPdNatWord hc.1.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩
  · intro r hr rep hcert
    by_cases hr3 : r < 3
    · exact htri3 r hr3 rep hcert
    · have heq : r = 3 := by omega
      subst heq
      exact hno3 rep hcert

theorem theorem_CplXL5N4E2_exact_rK_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utCplXL5N4E2.isClosed 0 = true ∧
    (∀ w, B_CplXL5N4E2 w ↔ W_CplXL5N4E2 (invWord w)) ∧
    (∀ w, W_CplXL5N4E2 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_CplXL5N4E2 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_CplXL5N4E2 B_CplXL5N4E2) ∧
    SignedPromiseCertifies (nfaToNonNeg K CplXL5N4E2NFA4).rep W_CplXL5N4E2 B_CplXL5N4E2 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_CplXL5N4E2 B_CplXL5N4E2) ∧
    NonNegPromiseCertifies (nfaToNonNeg K CplXL5N4E2NFA4) W_CplXL5N4E2 B_CplXL5N4E2 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_CplXL5N4E2 B_CplXL5N4E2) ∧
    NFAPromiseCertifies CplXL5N4E2NFA4 W_CplXL5N4E2 B_CplXL5N4E2 := by
  have hbase := theorem_CplXL5N4E2_rK_ge_4_every_field K
  have hlb := theorem_H7E2_universal_lower_bounds K W_CplXL5N4E2 B_CplXL5N4E2 CplXL5N4E2H7U CplXL5N4E2H7V CplXL5N4E2_h7_W CplXL5N4E2_h7_B
  have hnfa : NFAPromiseCertifies CplXL5N4E2NFA4 W_CplXL5N4E2 B_CplXL5N4E2 := by
    constructor
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := List.all_eq_true.mp (CplXL5N4E2Chunk_all_ok c) ns hmem
      simp only [checkCplXL5N4E2WordNat, Bool.and_eq_true] at hc
      have hpd := pd_of_checkPdNatWord hc.1.1
      exact (evalNfa4Nat_iff CplXL5N4E2Nfa4OpNat ns hpd.1).mp hc.1.2
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := List.all_eq_true.mp (CplXL5N4E2Chunk_all_ok c) ns hmem
      simp only [checkCplXL5N4E2WordNat, Bool.and_eq_true, Bool.not_eq_true'] at hc
      have hpd := pd_of_checkPdNatWord hc.1.1
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff CplXL5N4E2Nfa4OpNat (invWordNat ns) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2] at ht; cases ht
  have hnn := theorem_nfa_compiles_to_nonneg K CplXL5N4E2NFA4 W_CplXL5N4E2 B_CplXL5N4E2 hnfa
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2, hnn, hlb.2.1, hnn, hlb.2.2, hnfa⟩

-- 3B. THIRD INDEPENDENT SIDE B EXACT CLOSURE: `Cpl_L5R2_n4e2(1823)` (`517 + 517 = 1,034` UNFILTERED WORDS!)
def CplL5R2N4E2Chunk_0 : List (List Nat) := [
  [4, 7],
  [6, 11, 1, 1, 1, 1, 8, 3],
  [6, 11, 17],
  [6, 11, 17, 1, 1, 3, 9, 2, 4, 15],
  [6, 19, 1, 1, 1, 1, 8, 3],
  [6, 19, 25],
  [6, 21, 1, 1, 1, 1, 8, 3],
  [6, 21, 29],
  [6, 11, 17, 23, 33],
  [6, 19, 25, 1, 1, 3, 9, 2, 4, 15],
  [6, 27, 1, 1, 1, 1, 8, 3],
  [6, 27, 37],
  [6, 21, 29, 1, 1, 3, 9, 2, 4, 15],
  [6, 19, 25, 35, 45],
  [6, 27, 37, 1, 1, 3, 9, 2, 4, 15],
  [6, 39, 1, 1, 1, 1, 8, 3],
  [6, 39, 49],
  [6, 21, 29, 41, 53],
  [4, 7, 2, 2, 2, 2, 32, 43, 1, 1, 1, 1, 8, 3],
  [6, 11, 17, 23, 33, 1, 8, 3],
  [6, 27, 37, 47, 55],
  [6, 39, 49, 1, 1, 3, 9, 2, 4, 15],
  [6, 51, 1, 1, 1, 1, 8, 3],
  [6, 51, 59],
  [6, 19, 25, 35, 45, 1, 8, 3],
]

def CplL5R2N4E2Chunk_1 : List (List Nat) := [
  [6, 39, 49, 57, 63],
  [6, 51, 59, 1, 1, 3, 9, 2, 4, 15],
  [6, 21, 29, 41, 53, 1, 8, 3],
  [6, 11, 17, 23, 33, 1, 16, 13],
  [6, 27, 37, 47, 55, 1, 8, 3],
  [6, 51, 59, 65, 71],
  [4, 7, 2, 2, 2, 2, 62, 67, 1, 1, 1, 1, 8, 3],
  [6, 19, 25, 35, 45, 1, 16, 13],
  [6, 39, 49, 57, 63, 1, 8, 3],
  [70, 62, 73, 1, 1, 1, 1, 8, 3],
  [70, 62, 73, 77],
  [6, 21, 29, 41, 53, 1, 16, 13],
  [6, 27, 37, 47, 55, 1, 16, 13],
  [6, 51, 59, 65, 71, 1, 8, 3],
  [70, 62, 73, 77, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89],
  [16, 3, 1, 10, 4, 2, 2, 70, 62, 81, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 70, 62, 81, 91],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95],
  [6, 39, 49, 57, 63, 1, 16, 13],
  [70, 62, 73, 77, 87, 99],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 70, 62, 81, 91, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15],
]

def CplL5R2N4E2Chunk_2 : List (List Nat) := [
  [86, 76, 70, 62, 97, 1, 1, 1, 1, 8, 3],
  [86, 76, 70, 62, 97, 103],
  [6, 51, 59, 65, 71, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 62, 67, 1, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 62, 67, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 70, 62, 81, 91, 101, 109],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89],
  [86, 76, 70, 62, 97, 103, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 8, 3],
  [70, 62, 73, 77, 87, 99, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 1, 1, 3, 9, 2, 4, 15],
  [86, 76, 70, 62, 97, 103, 111, 119],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15],
  [116, 106, 107, 121],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 127],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 70, 62, 81, 91, 101, 109, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 2, 80, 61, 69, 2, 62, 67, 89, 117, 2, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 2, 80, 61, 69, 2, 62, 67, 89, 117, 129],
  [4, 7, 2, 2, 2, 2, 62, 67, 1, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 62, 67, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95],
  [116, 106, 107, 121, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 135],
]

def CplL5R2N4E2Chunk_3 : List (List Nat) := [
  [4, 7, 2, 86, 76, 70, 62, 105, 115, 123, 137],
  [4, 7, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 1, 1, 1, 1, 8, 3],
  [70, 62, 73, 77, 87, 99, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 127, 1, 1, 3, 9, 2, 4, 15],
  [86, 76, 70, 62, 97, 103, 111, 119, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 122, 108, 105, 115],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 122, 108, 105, 115],
  [116, 106, 107, 121, 131, 147],
  [16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 135, 1, 1, 3, 9, 2, 4, 15],
  [114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 153],
  [14, 15, 2, 86, 76, 70, 62, 105, 115, 141, 159],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 127, 2, 94, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 62, 67, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 127, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 94, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 62, 67, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 127, 143, 165],
  [16, 3, 1, 10, 4, 2, 2, 70, 62, 81, 91, 101, 109, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 2, 80, 61, 69, 2, 62, 67, 89, 117, 129, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 167],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 145, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 145, 169],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 150, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133],
  [134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 149, 171],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 136, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15],
]

def CplL5R2N4E2Chunk_4 : List (List Nat) := [
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 136, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 135, 151, 177],
  [114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 153, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 183],
  [4, 7, 2, 86, 76, 70, 62, 105, 115, 123, 2, 116, 106, 107, 133, 155, 185],
  [4, 7, 2, 86, 76, 70, 62, 105, 115, 123, 137, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 191],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 2, 80, 61, 69, 2, 62, 67, 89, 117, 129, 1, 16, 3, 1, 10, 4, 2, 2, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 167, 1, 1, 3, 9, 2, 4, 15],
  [86, 76, 70, 62, 97, 103, 111, 119, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 1, 1, 3, 9, 2, 4, 15],
  [116, 106, 107, 121, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 197],
  [116, 106, 107, 121, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 199],
  [116, 106, 107, 121, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 1, 1, 1, 1, 8, 3],
  [116, 106, 107, 121, 131, 147, 1, 8, 3],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 176, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 175, 201],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 154, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 154, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113],
  [114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 153, 179, 205],
  [16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 183, 1, 1, 3, 9, 2, 4, 15],
  [96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 211],
  [4, 7, 2, 86, 76, 70, 62, 105, 115, 123, 2, 116, 106, 107, 133, 155, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 213],
  [158, 32, 61, 69, 75, 85, 3, 9, 2, 4, 13, 2, 86, 76, 70, 62, 105, 115, 139, 2, 116, 106, 107, 133, 187, 215],
]

def CplL5R2N4E2Chunk_5 : List (List Nat) := [
  [14, 15, 2, 86, 76, 70, 62, 105, 115, 141, 2, 116, 106, 107, 133, 189, 221],
  [14, 15, 2, 86, 76, 70, 62, 105, 115, 141, 159, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 225],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 127, 143, 165, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 2, 80, 61, 69, 2, 62, 67, 89, 117, 129, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 167, 2, 94, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 62, 67, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 167, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 94, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 62, 67, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 167, 193, 229],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 145, 169, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 2, 80, 61, 69, 2, 62, 67, 89, 195, 2, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 2, 80, 61, 69, 2, 62, 67, 89, 195, 231],
  [4, 7, 2, 2, 2, 2, 62, 67, 1, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 62, 67, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 8, 3],
  [116, 106, 107, 121, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 199, 1, 1, 3, 9, 2, 4, 15],
  [134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 149, 171, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 174, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 237],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 174, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 239],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 203, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 203, 241],
  [16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 135, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 245],
  [16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 135, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 247],
  [16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 135, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 135, 151, 177, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 208, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181],
  [182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 207, 249],
]

def CplL5R2N4E2Chunk_6 : List (List Nat) := [
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 184, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 184, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 183, 209, 255],
  [96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 211, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 261],
  [4, 7, 2, 86, 76, 70, 62, 105, 115, 123, 2, 116, 106, 107, 133, 155, 185, 1, 8, 3],
  [4, 7, 2, 86, 76, 70, 62, 105, 115, 123, 137, 1, 16, 13],
  [4, 7, 2, 86, 76, 70, 62, 105, 115, 123, 137, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 263],
  [158, 32, 61, 69, 75, 85, 3, 9, 2, 4, 13, 2, 86, 76, 70, 62, 105, 115, 139, 2, 116, 106, 107, 133, 187, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 265],
  [16, 3, 1, 10, 4, 2, 2, 158, 32, 61, 69, 75, 85, 3, 9, 2, 4, 13, 2, 86, 76, 70, 62, 105, 115, 139, 2, 116, 106, 107, 133, 219, 269],
  [14, 15, 2, 86, 76, 70, 62, 105, 115, 141, 2, 116, 106, 107, 133, 189, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 273],
  [4, 7, 2, 2, 2, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 2, 116, 106, 107, 133, 223, 275],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 191, 2, 162, 116, 106, 61, 69, 75, 85, 1, 16, 13, 2, 2, 2, 2, 62, 67, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 191, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 2, 116, 106, 107, 133, 227, 281],
  [4, 7, 2, 2, 2, 2, 62, 67, 1, 1, 1, 1, 14, 15, 2, 130, 118, 90, 68, 61, 1, 70, 62, 79, 1, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 145, 169, 1, 16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 8, 3],
  [116, 106, 107, 121, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 197, 2, 164, 116, 106, 61, 69, 75, 85, 1, 16, 13, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 8, 3],
  [116, 106, 107, 121, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 197, 1, 8, 3],
  [116, 106, 107, 121, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 199, 2, 126, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 8, 3],
  [116, 106, 107, 121, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 199, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 126, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 8, 3],
  [116, 106, 107, 121, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 199, 233, 285],
  [116, 106, 107, 121, 131, 147, 1, 16, 13],
  [134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 149, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 235, 287],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 172, 150, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133],
]

def CplL5R2N4E2Chunk_7 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 174, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 239, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 175, 201, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 244, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 135, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 247, 1, 1, 3, 9, 2, 4, 15],
  [114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 153, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 295],
  [114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 153, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 297],
  [114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 153, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 1, 1, 1, 1, 8, 3],
  [114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 153, 179, 205, 1, 8, 3],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 251, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 254, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 253, 299],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 212, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 212, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95],
  [96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 211, 257, 303],
  [16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 261, 1, 1, 3, 9, 2, 4, 15],
  [90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 309],
  [4, 7, 2, 86, 76, 70, 62, 105, 115, 123, 2, 116, 106, 107, 133, 155, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 213, 1, 8, 3],
  [4, 7, 2, 86, 76, 70, 62, 105, 115, 123, 137, 1, 16, 13, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113],
  [4, 7, 2, 86, 76, 70, 62, 105, 115, 123, 137, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 263, 1, 1, 3, 9, 2, 4, 15],
  [158, 32, 61, 69, 75, 85, 3, 9, 2, 4, 13, 2, 86, 76, 70, 62, 105, 115, 139, 2, 116, 106, 107, 133, 187, 215, 1, 8, 3],
  [268, 44, 31, 1, 158, 32, 61, 69, 75, 85, 3, 9, 2, 4, 13, 2, 86, 76, 70, 62, 105, 115, 139, 2, 116, 106, 107, 133, 217, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 313],
  [16, 3, 1, 10, 4, 2, 2, 158, 32, 61, 69, 75, 85, 3, 9, 2, 4, 13, 2, 86, 76, 70, 62, 105, 115, 139, 2, 116, 106, 107, 133, 219, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 315],
  [14, 15, 2, 86, 76, 70, 62, 105, 115, 141, 2, 116, 106, 107, 133, 189, 221, 1, 8, 3],
  [14, 15, 2, 86, 76, 70, 62, 105, 115, 141, 159, 1, 16, 13],
  [14, 15, 2, 86, 76, 70, 62, 105, 115, 141, 159, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 317],
]

def CplL5R2N4E2Chunk_8 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 2, 116, 106, 107, 133, 223, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 319],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 2, 116, 106, 107, 133, 277, 321],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 225, 2, 162, 116, 106, 61, 69, 75, 85, 1, 16, 13, 2, 2, 2, 2, 62, 67, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 225, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 2, 116, 106, 107, 133, 227, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 325],
  [116, 106, 107, 121, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 2, 116, 106, 107, 133, 283, 327],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 127, 143, 165, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 167, 193, 229, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 145, 169, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 2, 80, 61, 69, 2, 62, 67, 89, 195, 231, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 333],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 335],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 14, 15, 2, 148, 132, 122, 108, 105, 115],
  [134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 149, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 235, 2, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 251, 337],
  [134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 149, 171, 1, 16, 13],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 289, 339],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 174, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 237, 2, 164, 116, 106, 61, 69, 75, 85, 1, 16, 13, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 174, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 237, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 174, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 239, 2, 126, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 174, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 239, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 126, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 175, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 291, 345],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 202, 176, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 203, 241, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 135, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 245, 2, 164, 116, 106, 61, 69, 75, 85, 1, 16, 13, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 8, 3],
]

def CplL5R2N4E2Chunk_9 : List (List Nat) := [
  [16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 135, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 245, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 135, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 247, 2, 126, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 135, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 247, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 126, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 135, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 247, 293, 349],
  [16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 135, 151, 177, 1, 16, 13],
  [114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 153, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 297, 1, 1, 3, 9, 2, 4, 15],
  [182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 207, 249, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 252, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 355],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 252, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 357],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 301, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 301, 359],
  [16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 183, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 363],
  [16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 183, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 365],
  [16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 183, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 183, 209, 255, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 1, 306, 90, 68, 61, 1, 70, 62, 79, 1, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 259],
  [260, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 2, 80, 61, 69, 2, 62, 67, 89, 305, 367],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 262, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 262, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 261, 307, 373],
  [90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 309, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 62, 67, 1, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 377],
  [16, 3, 1, 10, 4, 2, 2, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 379],
  [4, 7, 2, 86, 76, 70, 62, 105, 115, 123, 2, 116, 106, 107, 133, 155, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 213, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 86, 76, 70, 62, 105, 115, 123, 2, 116, 106, 107, 133, 155, 185, 1, 16, 13],
]

def CplL5R2N4E2Chunk_10 : List (List Nat) := [
  [4, 7, 2, 86, 76, 70, 62, 105, 115, 123, 137, 1, 16, 13, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 86, 76, 70, 62, 105, 115, 123, 137, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 263, 311, 383],
  [158, 32, 61, 69, 75, 85, 3, 9, 2, 4, 13, 2, 86, 76, 70, 62, 105, 115, 139, 2, 116, 106, 107, 133, 187, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 265, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 32, 43, 1, 268, 44, 31, 1, 158, 32, 61, 69, 75, 85, 3, 9, 2, 4, 13, 2, 86, 76, 70, 62, 105, 115, 139, 2, 116, 106, 107, 133, 217, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 385],
  [16, 3, 1, 10, 4, 2, 2, 268, 44, 31, 1, 158, 32, 61, 69, 75, 85, 3, 9, 2, 4, 13, 2, 86, 76, 70, 62, 105, 115, 139, 2, 116, 106, 107, 133, 217, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 387],
  [16, 3, 1, 10, 4, 2, 2, 158, 32, 61, 69, 75, 85, 3, 9, 2, 4, 13, 2, 86, 76, 70, 62, 105, 115, 139, 2, 116, 106, 107, 133, 219, 269, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 44, 31, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 158, 32, 61, 69, 75, 85, 3, 9, 2, 4, 13, 2, 86, 76, 70, 62, 105, 115, 139, 2, 116, 106, 107, 133, 271, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 389],
  [14, 15, 2, 86, 76, 70, 62, 105, 115, 141, 2, 116, 106, 107, 133, 189, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 273, 1, 8, 3],
  [14, 15, 2, 86, 76, 70, 62, 105, 115, 141, 159, 1, 16, 13, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113],
  [14, 15, 2, 86, 76, 70, 62, 105, 115, 141, 159, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 317, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 2, 116, 106, 107, 133, 223, 275, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 2, 116, 106, 107, 133, 277, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 393],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 2, 116, 106, 107, 133, 323, 395],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 191, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 191, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 397],
  [4, 7, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 2, 116, 106, 107, 133, 227, 281, 1, 8, 3],
  [116, 106, 107, 121, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 2, 116, 106, 107, 133, 283, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 401],
  [16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 135, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 2, 116, 106, 107, 133, 331, 403],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 127, 143, 165, 1, 16, 13, 2, 2, 2, 2, 94, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 62, 67, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 2, 80, 61, 69, 2, 62, 67, 89, 117, 129, 1, 16, 13, 2, 2, 2, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 1, 192, 162, 116, 106, 61, 69, 75, 85, 1, 16, 13, 2, 2, 2, 2, 62, 67, 1, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 2, 80, 61, 69, 2, 62, 67, 89, 117, 129, 1, 16, 13, 2, 2, 2, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 2, 80, 61, 69, 2, 62, 67, 89, 117, 129, 1, 16, 13, 2, 2, 2, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 1, 128, 94, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 62, 67, 1, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 145, 169, 1, 16, 13, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 2, 80, 61, 69, 2, 62, 67, 89, 195, 231, 1, 16, 3, 1, 10, 4, 2, 2, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 335, 1, 1, 3, 9, 2, 4, 15],
]

def CplL5R2N4E2Chunk_11 : List (List Nat) := [
  [116, 106, 107, 121, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 197, 1, 16, 13],
  [116, 106, 107, 121, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 197, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 411],
  [116, 106, 107, 121, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 199, 233, 285, 1, 8, 3],
  [134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 149, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 235, 287, 1, 8, 3],
  [134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 149, 171, 1, 16, 13, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95],
  [134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 149, 171, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 413],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 289, 2, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 251, 415],
  [238, 164, 116, 106, 61, 69, 75, 85, 1, 16, 13, 2, 86, 76, 70, 62, 107, 1, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 341, 417],
  [240, 126, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 86, 76, 70, 62, 107, 1, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 343, 423],
  [16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 175, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 291, 2, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 251, 429],
  [16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 175, 201, 1, 16, 13],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 203, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 347, 431],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 203, 241, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 14, 15, 2, 178, 152, 136, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15],
  [114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 153, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 295, 2, 164, 116, 106, 61, 69, 75, 85, 1, 16, 13, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 8, 3],
  [114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 153, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 295, 1, 8, 3],
  [114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 153, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 297, 2, 126, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 8, 3],
  [114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 153, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 297, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 126, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 8, 3],
  [114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 153, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 297, 351, 435],
  [114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 153, 179, 205, 1, 16, 13],
  [182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 207, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 259, 353, 437],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 250, 208, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 252, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 357, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 253, 299, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 362, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 1, 1, 1, 1, 8, 3],
]

def CplL5R2N4E2Chunk_12 : List (List Nat) := [
  [16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 183, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 365, 1, 1, 3, 9, 2, 4, 15],
  [96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 211, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 445],
  [96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 211, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 447],
  [96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 211, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 1, 1, 1, 1, 8, 3],
  [96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 211, 257, 303, 1, 8, 3],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 260, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 2, 80, 61, 69, 2, 62, 67, 89, 369, 2, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 1, 372, 90, 68, 61, 1, 70, 62, 79, 1, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 259, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 260, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 2, 80, 61, 69, 2, 62, 67, 89, 371, 449],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 310, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 310, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89],
  [90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 309, 375, 453],
  [4, 7, 2, 2, 2, 2, 62, 67, 1, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 377, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 379, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 62, 67, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 457],
  [4, 7, 2, 86, 76, 70, 62, 105, 115, 123, 2, 116, 106, 107, 133, 155, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 213, 1, 16, 13],
  [4, 7, 2, 86, 76, 70, 62, 105, 115, 123, 2, 116, 106, 107, 133, 155, 185, 1, 16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 381, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 86, 76, 70, 62, 105, 115, 123, 2, 116, 106, 107, 133, 155, 185, 1, 16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 381, 459],
  [4, 7, 2, 86, 76, 70, 62, 105, 115, 123, 137, 1, 16, 13, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 150, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133],
  [4, 7, 2, 86, 76, 70, 62, 105, 115, 123, 137, 1, 16, 13, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95],
  [4, 7, 2, 86, 76, 70, 62, 105, 115, 123, 137, 1, 16, 13, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 172, 150, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 266, 174, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 1, 188, 134, 108, 105, 115, 1, 140, 116, 106, 61, 69, 75, 85, 1, 14, 3, 1, 10, 4, 86, 76, 70, 62, 31, 157],
  [158, 32, 61, 69, 75, 85, 3, 9, 2, 4, 13, 2, 86, 76, 70, 62, 105, 115, 139, 2, 116, 106, 107, 133, 187, 215, 1, 16, 13],
  [268, 44, 31, 1, 158, 32, 61, 69, 75, 85, 3, 9, 2, 4, 13, 2, 86, 76, 70, 62, 105, 115, 139, 2, 116, 106, 107, 133, 217, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 313, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 32, 43, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 268, 44, 31, 1, 158, 32, 61, 69, 75, 85, 3, 9, 2, 4, 13, 2, 86, 76, 70, 62, 105, 115, 139, 2, 116, 106, 107, 133, 217, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 463],
  [16, 3, 1, 10, 4, 2, 2, 158, 32, 61, 69, 75, 85, 3, 9, 2, 4, 13, 2, 86, 76, 70, 62, 105, 115, 139, 2, 116, 106, 107, 133, 219, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 315, 1, 8, 3],
]

def CplL5R2N4E2Chunk_13 : List (List Nat) := [
  [14, 15, 2, 86, 76, 70, 62, 105, 115, 141, 2, 116, 106, 107, 133, 189, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 273, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 86, 76, 70, 62, 105, 115, 141, 2, 116, 106, 107, 133, 189, 221, 1, 16, 13],
  [14, 15, 2, 86, 76, 70, 62, 105, 115, 141, 159, 1, 16, 13, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15],
  [14, 15, 2, 86, 76, 70, 62, 105, 115, 141, 159, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 317, 391, 469],
  [4, 7, 2, 2, 2, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 2, 116, 106, 107, 133, 223, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 319, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 2, 116, 106, 107, 133, 277, 321, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 2, 116, 106, 107, 133, 323, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 471],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 191, 1, 16, 13, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 191, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 397, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 225, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 225, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 475],
  [4, 7, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 2, 116, 106, 107, 133, 227, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 325, 1, 8, 3],
  [116, 106, 107, 121, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 2, 116, 106, 107, 133, 283, 327, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 280, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 2, 116, 106, 107, 133, 329, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 479],
  [16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 135, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 2, 116, 106, 107, 133, 331, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 481],
  [114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 153, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 2, 116, 106, 107, 133, 405, 483],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 2, 80, 61, 69, 2, 62, 67, 89, 117, 129, 1, 16, 13, 2, 2, 2, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 1, 1, 1, 1, 14, 15, 2, 166, 144, 128, 94, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 62, 67, 1, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 2, 80, 61, 69, 2, 62, 67, 89, 117, 129, 1, 16, 13, 2, 2, 2, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 128, 94, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 62, 67, 1, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 167, 193, 229, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 145, 169, 1, 16, 13, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 2, 80, 61, 69, 2, 62, 67, 89, 195, 231, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 333, 2, 162, 116, 106, 61, 69, 75, 85, 1, 16, 13, 2, 2, 2, 2, 62, 67, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 333, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 335, 2, 94, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 62, 67, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 335, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 94, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 62, 67, 1, 1, 1, 1, 8, 3],
]

def CplL5R2N4E2Chunk_14 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 335, 407, 491],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 2, 116, 106, 107, 133, 409, 493],
  [116, 106, 107, 121, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 197, 1, 16, 13, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113],
  [116, 106, 107, 121, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 197, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 411, 1, 1, 3, 9, 2, 4, 15],
  [116, 106, 107, 121, 131, 147, 1, 16, 13, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 251, 1, 338, 252, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 1, 236, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 150, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133],
  [134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 149, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 235, 2, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 251, 337, 1, 8, 3],
  [134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 149, 171, 1, 16, 13, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15],
  [134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 149, 171, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 413, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 289, 339, 1, 8, 3],
  [238, 164, 116, 106, 61, 69, 75, 85, 1, 16, 13, 2, 86, 76, 70, 62, 107, 1, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 341, 2, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 251, 499],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 174, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 237, 2, 164, 116, 106, 61, 69, 75, 85, 1, 16, 13, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 279, 501],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 174, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 237, 1, 14, 3, 1, 10, 4, 238, 164, 116, 106, 61, 69, 75, 85, 1, 16, 13, 2, 86, 76, 70, 62, 107, 1, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 1, 266, 174, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 1, 188, 134, 108, 105, 115, 1, 140, 116, 106, 61, 69, 75, 85, 1, 14, 3, 1, 10, 4, 86, 76, 70, 62, 31, 157],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 174, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 237, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 174, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 237, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 505],
  [240, 126, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 86, 76, 70, 62, 107, 1, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 343, 2, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 251, 507],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 174, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 239, 2, 126, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 243, 509],
  [16, 3, 1, 10, 4, 2, 2, 240, 126, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 86, 76, 70, 62, 107, 1, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 427, 511],
  [16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 175, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 291, 345, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 175, 201, 1, 16, 13, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95],
  [16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 175, 201, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 515],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 203, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 347, 2, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 251, 517],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 203, 241, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 126, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 243, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 433, 519],
  [16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 135, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 245, 1, 16, 13],
]

def CplL5R2N4E2Chunk_15 : List (List Nat) := [
  [16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 135, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 245, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 521],
  [16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 135, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 247, 293, 349, 1, 8, 3],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 14, 15, 2, 206, 180, 154, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113],
  [182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 207, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 259, 353, 2, 260, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 2, 80, 61, 69, 2, 62, 67, 89, 369, 523],
  [182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 207, 249, 1, 16, 13],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 251, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 259, 439, 525],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 252, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 355, 2, 164, 116, 106, 61, 69, 75, 85, 1, 16, 13, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 252, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 355, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 252, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 357, 2, 126, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 252, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 357, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 126, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 253, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 259, 441, 531],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 300, 254, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 301, 359, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 183, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 363, 2, 164, 116, 106, 61, 69, 75, 85, 1, 16, 13, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 183, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 363, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 183, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 365, 2, 126, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 183, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 365, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 126, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 183, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 365, 443, 535],
  [16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 183, 209, 255, 1, 16, 13],
  [96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 211, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 447, 1, 1, 3, 9, 2, 4, 15],
  [260, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 2, 80, 61, 69, 2, 62, 67, 89, 305, 367, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 1, 370, 90, 68, 61, 1, 70, 62, 79, 1, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 259, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 541],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 1, 370, 90, 68, 61, 1, 70, 62, 79, 1, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 259, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 543],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 260, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 2, 80, 61, 69, 2, 62, 67, 89, 451, 2, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 260, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 2, 80, 61, 69, 2, 62, 67, 89, 451, 545],
]

def CplL5R2N4E2Chunk_16 : List (List Nat) := [
  [16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 261, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 549],
  [16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 261, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 551],
  [16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 261, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 1, 1, 1, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 261, 307, 373, 1, 8, 3],
  [378, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 553],
  [378, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 555],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 380, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 380, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 379, 455, 557],
  [4, 7, 2, 2, 2, 2, 62, 67, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 457, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 94, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 62, 67, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 563],
  [4, 7, 2, 86, 76, 70, 62, 105, 115, 123, 2, 116, 106, 107, 133, 155, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 213, 1, 16, 13, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95],
  [4, 7, 2, 86, 76, 70, 62, 105, 115, 123, 2, 116, 106, 107, 133, 155, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 213, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 565],
  [4, 7, 2, 86, 76, 70, 62, 105, 115, 123, 137, 1, 16, 13, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 176, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 86, 76, 70, 62, 105, 115, 123, 137, 1, 16, 13, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 86, 76, 70, 62, 105, 115, 123, 137, 1, 16, 13, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 202, 176, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 86, 76, 70, 62, 105, 115, 123, 137, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 263, 311, 383, 1, 8, 3],
  [158, 32, 61, 69, 75, 85, 3, 9, 2, 4, 13, 2, 86, 76, 70, 62, 105, 115, 139, 2, 116, 106, 107, 133, 187, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 265, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 462, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 1, 1, 3, 9, 2, 4, 15, 2, 216, 188, 134, 108, 105, 115, 1, 140, 116, 106, 61, 69, 75, 85, 1, 14, 3, 1, 10, 4, 86, 76, 70, 62, 31, 157],
  [158, 32, 61, 69, 75, 85, 3, 9, 2, 4, 13, 2, 86, 76, 70, 62, 105, 115, 139, 2, 116, 106, 107, 133, 187, 215, 1, 16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 461, 569],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 314, 174, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 1, 218, 134, 108, 105, 115, 1, 140, 116, 106, 61, 69, 75, 85, 1, 14, 3, 1, 10, 4, 86, 76, 70, 62, 31, 157, 2, 32, 43, 267],
  [386, 174, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 1, 218, 134, 108, 105, 115, 1, 140, 116, 106, 61, 69, 75, 85, 1, 14, 3, 1, 10, 4, 86, 76, 70, 62, 31, 157, 2, 32, 43, 267, 2, 44, 31, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 158, 32, 61, 69, 75, 85, 3, 9, 2, 4, 13, 2, 86, 76, 70, 62, 105, 115, 139, 2, 116, 106, 107, 133, 271, 571],
  [4, 7, 2, 2, 2, 2, 32, 43, 1, 268, 44, 31, 1, 158, 32, 61, 69, 75, 85, 3, 9, 2, 4, 13, 2, 86, 76, 70, 62, 105, 115, 139, 2, 116, 106, 107, 133, 217, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 385, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 268, 44, 31, 1, 158, 32, 61, 69, 75, 85, 3, 9, 2, 4, 13, 2, 86, 76, 70, 62, 105, 115, 139, 2, 116, 106, 107, 133, 217, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 387, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 316, 174, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 1, 220, 134, 108, 105, 115, 1, 140, 116, 106, 61, 69, 75, 85, 1, 14, 3, 1, 10, 4, 86, 76, 70, 62, 31, 157, 1, 1, 3, 9, 2, 4, 15],
]

def CplL5R2N4E2Chunk_17 : List (List Nat) := [
  [16, 3, 1, 10, 4, 2, 2, 158, 32, 61, 69, 75, 85, 3, 9, 2, 4, 13, 2, 86, 76, 70, 62, 105, 115, 139, 2, 116, 106, 107, 133, 219, 269, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 44, 31, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 158, 32, 61, 69, 75, 85, 3, 9, 2, 4, 13, 2, 86, 76, 70, 62, 105, 115, 139, 2, 116, 106, 107, 133, 271, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 389, 1, 8, 3],
  [14, 15, 2, 86, 76, 70, 62, 105, 115, 141, 2, 116, 106, 107, 133, 189, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 273, 2, 174, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 239, 465, 2, 240, 126, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 86, 76, 70, 62, 107, 1, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 86, 76, 70, 62, 105, 115, 141, 2, 116, 106, 107, 133, 189, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 273, 2, 174, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 239, 465, 577],
  [14, 15, 2, 86, 76, 70, 62, 105, 115, 141, 2, 116, 106, 107, 133, 189, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 273, 1, 16, 13],
  [14, 15, 2, 86, 76, 70, 62, 105, 115, 141, 2, 116, 106, 107, 133, 189, 221, 1, 16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 467, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 8, 3],
  [14, 15, 2, 86, 76, 70, 62, 105, 115, 141, 2, 116, 106, 107, 133, 189, 221, 1, 16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 467, 579],
  [14, 15, 2, 86, 76, 70, 62, 105, 115, 141, 159, 1, 16, 13, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 150, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133],
  [14, 15, 2, 86, 76, 70, 62, 105, 115, 141, 159, 1, 16, 13, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95],
  [14, 15, 2, 86, 76, 70, 62, 105, 115, 141, 159, 1, 16, 13, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 172, 150, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133],
  [14, 15, 2, 86, 76, 70, 62, 105, 115, 141, 159, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 317, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 581],
  [14, 15, 2, 86, 76, 70, 62, 105, 115, 141, 159, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 317, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 2, 116, 106, 107, 133, 223, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 319, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 2, 116, 106, 107, 133, 223, 275, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 2, 116, 106, 107, 133, 277, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 393, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 2, 116, 106, 107, 133, 323, 395, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 191, 1, 16, 13, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 191, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 397, 473, 587],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 225, 1, 16, 13, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 225, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 475, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 2, 116, 106, 107, 133, 227, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 325, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 2, 116, 106, 107, 133, 227, 281, 1, 16, 13],
  [116, 106, 107, 121, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 2, 116, 106, 107, 133, 283, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 401, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 135, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 2, 116, 106, 107, 133, 331, 403, 1, 8, 3],
  [114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 153, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 2, 116, 106, 107, 133, 405, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 599],
]

def CplL5R2N4E2Chunk_18 : List (List Nat) := [
  [16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 183, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 2, 116, 106, 107, 133, 487, 601],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 2, 80, 61, 69, 2, 62, 67, 89, 117, 129, 1, 16, 13, 2, 2, 2, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 2, 116, 106, 107, 133, 489, 605],
  [4, 7, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 2, 68, 61, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 93, 167, 193, 229, 1, 16, 13, 2, 2, 2, 2, 94, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 62, 67, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 62, 67, 1, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 14, 15, 2, 170, 146, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 145, 169, 1, 16, 13, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 1, 118, 90, 68, 61, 1, 70, 62, 79, 1, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 62, 67, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 14, 15, 2, 170, 146, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 145, 169, 1, 16, 13, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 1, 1, 3, 9, 2, 4, 15, 2, 130, 118, 90, 68, 61, 1, 70, 62, 79, 1, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 62, 67, 1, 1, 1, 1, 14, 15, 2, 232, 196, 90, 68, 61, 1, 70, 62, 79, 1, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 68, 61, 1, 1, 1, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 161, 2, 116, 106, 107, 133, 409, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 607],
  [116, 106, 107, 121, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 197, 1, 16, 13, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15],
  [116, 106, 107, 121, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 197, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 411, 495, 609],
  [116, 106, 107, 121, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 199, 233, 285, 1, 16, 13],
  [134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 149, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 235, 2, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 251, 337, 1, 16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 8, 3],
  [134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 149, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 235, 287, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 145, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 14, 15, 2, 172, 150, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133],
  [134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 149, 171, 1, 16, 13, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 145, 169, 1, 16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 14, 15, 2, 172, 150, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 414, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 172, 150, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 414, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 172, 150, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133],
  [134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 149, 171, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 413, 497, 615],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 289, 2, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 251, 415, 1, 8, 3],
  [238, 164, 116, 106, 61, 69, 75, 85, 1, 16, 13, 2, 86, 76, 70, 62, 107, 1, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 341, 417, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 1, 238, 164, 116, 106, 61, 69, 75, 85, 1, 16, 13, 2, 86, 76, 70, 62, 107, 1, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 419, 2, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 251, 619],
  [504, 420, 421, 621],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 174, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 237, 1, 14, 3, 1, 10, 4, 238, 164, 116, 106, 61, 69, 75, 85, 1, 16, 13, 2, 86, 76, 70, 62, 107, 1, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 1, 314, 174, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 1, 218, 134, 108, 105, 115, 1, 140, 116, 106, 61, 69, 75, 85, 1, 14, 3, 1, 10, 4, 86, 76, 70, 62, 31, 157, 2, 32, 43, 267],
]

def CplL5R2N4E2Chunk_19 : List (List Nat) := [
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 174, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 237, 1, 14, 3, 1, 10, 4, 238, 164, 116, 106, 61, 69, 75, 85, 1, 16, 13, 2, 86, 76, 70, 62, 107, 1, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 1, 316, 174, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 1, 220, 134, 108, 105, 115, 1, 140, 116, 106, 61, 69, 75, 85, 1, 14, 3, 1, 10, 4, 86, 76, 70, 62, 31, 157, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 174, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 237, 1, 16, 13, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113],
  [4, 7, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 174, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 237, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 505, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 238, 164, 116, 106, 61, 69, 75, 85, 1, 16, 13, 2, 86, 76, 70, 62, 107, 1, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 421, 2, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 251, 627],
  [240, 126, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 86, 76, 70, 62, 107, 1, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 343, 423, 1, 8, 3],
  [4, 7, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 1, 240, 126, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 86, 76, 70, 62, 107, 1, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 425, 2, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 251, 631],
  [16, 3, 1, 10, 4, 2, 2, 240, 126, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 86, 76, 70, 62, 107, 1, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 427, 2, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 251, 633],
  [4, 7, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 240, 126, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 86, 76, 70, 62, 107, 1, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 173, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 513, 635],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 251, 1, 430, 252, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 1, 292, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 176, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 116, 106, 107, 133, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 175, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 291, 2, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 251, 429, 1, 8, 3],
  [16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 175, 201, 1, 16, 13, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 175, 201, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 515, 1, 1, 3, 9, 2, 4, 15],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 203, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 347, 431, 1, 8, 3],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 203, 241, 1, 16, 13, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 203, 241, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 641],
  [4, 7, 2, 2, 2, 2, 126, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 134, 108, 105, 115, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 243, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 181, 433, 2, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 251, 643],
  [16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 135, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 245, 1, 16, 13, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113],
  [16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 135, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 245, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 521, 1, 1, 3, 9, 2, 4, 15],
  [16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 135, 151, 177, 1, 16, 13, 2, 2, 2, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 1, 1, 1, 1, 8, 3],
  [114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 153, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 295, 1, 16, 13],
  [114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 153, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 295, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 647],
  [114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 153, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 297, 351, 435, 1, 8, 3],
  [182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 207, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 259, 353, 437, 1, 8, 3],
  [182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 207, 249, 1, 16, 13, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89],
  [182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 207, 249, 1, 16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 649],
]

def CplL5R2N4E2Chunk_20 : List (List Nat) := [
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 251, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 259, 439, 2, 260, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 2, 80, 61, 69, 2, 62, 67, 89, 369, 651],
  [356, 164, 116, 106, 61, 69, 75, 85, 1, 16, 13, 2, 86, 76, 70, 62, 107, 1, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 251, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 259, 527, 653],
  [358, 126, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 86, 76, 70, 62, 107, 1, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 251, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 259, 529, 659],
  [16, 3, 1, 10, 4, 2, 2, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 253, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 259, 441, 2, 260, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 2, 80, 61, 69, 2, 62, 67, 89, 369, 665],
  [16, 3, 1, 10, 4, 2, 2, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 253, 299, 1, 16, 13],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 301, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 259, 533, 667],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 182, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 301, 359, 1, 16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 8, 3],
  [4, 7, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 14, 15, 2, 256, 210, 184, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15],
  [96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 211, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 445, 2, 164, 116, 106, 61, 69, 75, 85, 1, 16, 13, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 8, 3],
  [96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 211, 2, 108, 61, 69, 75, 85, 1, 14, 15, 2, 86, 76, 70, 62, 105, 115, 163, 445, 1, 8, 3],
  [96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 211, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 447, 2, 126, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 8, 3],
  [96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 211, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 447, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 126, 61, 69, 1, 1, 3, 9, 2, 4, 15, 2, 86, 76, 70, 62, 107, 1, 1, 1, 1, 8, 3],
  [96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 211, 2, 108, 61, 69, 75, 85, 1, 16, 3, 1, 10, 4, 2, 2, 70, 62, 125, 447, 537, 671],
  [96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 211, 257, 303, 1, 16, 13],
  [4, 7, 2, 2, 2, 2, 62, 67, 1, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 377, 1, 540, 378, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 1, 306, 90, 68, 61, 1, 70, 62, 79, 1, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 259],
  [260, 108, 105, 115, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 106, 61, 69, 75, 85, 2, 76, 70, 62, 83, 113, 1, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 84, 61, 69, 75, 2, 70, 62, 79, 95, 2, 80, 61, 69, 2, 62, 67, 89, 305, 2, 90, 68, 61, 1, 70, 62, 79, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 377, 539, 673],
  [4, 7, 2, 2, 2, 2, 80, 61, 69, 2, 62, 67, 89, 1, 1, 3, 9, 2, 4, 15, 2, 368, 306, 90, 68, 61, 1, 70, 62, 79, 1, 96, 80, 61, 69, 1, 76, 70, 62, 83, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 114, 84, 61, 69, 75, 1, 86, 76, 70, 62, 105, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 2, 116, 106, 107, 259],
]

def CplL5R2N4E2Chunk : Fin 21 → List (List Nat)
  | ⟨0, _⟩ => CplL5R2N4E2Chunk_0
  | ⟨1, _⟩ => CplL5R2N4E2Chunk_1
  | ⟨2, _⟩ => CplL5R2N4E2Chunk_2
  | ⟨3, _⟩ => CplL5R2N4E2Chunk_3
  | ⟨4, _⟩ => CplL5R2N4E2Chunk_4
  | ⟨5, _⟩ => CplL5R2N4E2Chunk_5
  | ⟨6, _⟩ => CplL5R2N4E2Chunk_6
  | ⟨7, _⟩ => CplL5R2N4E2Chunk_7
  | ⟨8, _⟩ => CplL5R2N4E2Chunk_8
  | ⟨9, _⟩ => CplL5R2N4E2Chunk_9
  | ⟨10, _⟩ => CplL5R2N4E2Chunk_10
  | ⟨11, _⟩ => CplL5R2N4E2Chunk_11
  | ⟨12, _⟩ => CplL5R2N4E2Chunk_12
  | ⟨13, _⟩ => CplL5R2N4E2Chunk_13
  | ⟨14, _⟩ => CplL5R2N4E2Chunk_14
  | ⟨15, _⟩ => CplL5R2N4E2Chunk_15
  | ⟨16, _⟩ => CplL5R2N4E2Chunk_16
  | ⟨17, _⟩ => CplL5R2N4E2Chunk_17
  | ⟨18, _⟩ => CplL5R2N4E2Chunk_18
  | ⟨19, _⟩ => CplL5R2N4E2Chunk_19
  | ⟨_ + 20, _⟩ => CplL5R2N4E2Chunk_20

def W_CplL5R2N4E2 (w : Word) : Prop := ∃ c : Fin 21, ∃ ns ∈ CplL5R2N4E2Chunk c, w = decWord ns
def B_CplL5R2N4E2 (w : Word) : Prop := ∃ c : Fin 21, ∃ ns ∈ CplL5R2N4E2Chunk c, w = invWord (decWord ns)

theorem CplL5R2N4E2_inv_iff (w : Word) : B_CplL5R2N4E2 w ↔ W_CplL5R2N4E2 (invWord w) := by
  constructor
  · rintro ⟨c, ns, hmem, rfl⟩; exact ⟨c, ns, hmem, invWord_invWord _⟩
  · rintro ⟨c, ns, hmem, h⟩; exact ⟨c, ns, hmem, by rw [← invWord_invWord w, h]⟩

def CplL5R2N4E2H7U : Fin 7 → Word
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 34, .neg 31, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 42, .neg 31, .neg 35, .neg 38, .pos 1, .pos 35, .pos 31, .neg 40, .neg 48, .pos 1, .pos 40, .neg 31, .neg 35, .pos 1, .pos 31, .neg 34, .neg 45, .neg 59, .neg 65, .neg 1]
  | ⟨3, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 42, .neg 31, .neg 35, .neg 38, .pos 1, .pos 35, .pos 31, .neg 40, .neg 48, .pos 1, .pos 40, .neg 31, .neg 35, .pos 1, .pos 31, .neg 34, .neg 45, .neg 59, .neg 65, .neg 1]
  | ⟨4, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 42, .neg 31, .neg 35, .neg 38, .pos 1, .pos 35, .pos 31, .neg 40, .neg 48, .pos 1, .pos 40, .neg 31, .neg 35, .pos 1, .pos 31, .neg 34, .neg 45, .neg 59, .neg 65, .neg 1, .pos 8, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 34, .neg 31, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨5, _⟩ => [.pos 130, .pos 54, .neg 53, .neg 58, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 53, .neg 31, .neg 35, .neg 38, .neg 43, .pos 1, .pos 38, .pos 35, .pos 31, .neg 42, .neg 57, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 42, .neg 31, .neg 35, .neg 38, .pos 1, .pos 35, .pos 31, .neg 40, .neg 48, .pos 1, .pos 40, .neg 31, .neg 35, .pos 1, .pos 31, .neg 34, .neg 45, .neg 153, .neg 184, .neg 1]
  | ⟨_ + 6, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 31, .neg 34, .neg 1, .neg 1, .neg 1, .neg 1]

def CplL5R2N4E2H7V : Fin 7 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4]
  | ⟨1, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 35, .pos 31, .neg 47, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.pos 4, .neg 2]
  | ⟨3, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 45, .pos 34, .neg 31, .neg 1, .pos 35, .pos 31, .neg 40, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨4, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 35, .pos 31, .neg 47, .neg 1, .pos 64, .pos 47, .neg 31, .neg 35, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 31, .neg 34, .neg 1, .pos 45, .pos 34, .neg 31, .neg 1, .pos 35, .pos 31, .neg 40, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨5, _⟩ => [.pos 4, .neg 2]
  | ⟨_ + 6, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 45, .pos 34, .neg 31, .neg 1, .pos 35, .pos 31, .neg 40, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 8, .pos 1, .pos 85, .pos 73, .pos 48, .pos 40, .neg 31, .neg 35, .neg 1, .pos 38, .pos 35, .pos 31, .neg 42, .neg 1, .pos 57, .pos 42, .neg 31, .neg 35, .neg 38, .neg 1, .pos 43, .pos 38, .pos 35, .pos 31, .neg 53, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]

def CplL5R2N4E2ObsU : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 40, .neg 31, .neg 35, .pos 1, .pos 31, .neg 34, .neg 45, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1]
  | ⟨_ + 2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 53, .neg 31, .neg 35, .neg 38, .neg 43, .pos 1, .pos 38, .pos 35, .pos 31, .neg 42, .neg 57, .pos 1, .pos 42, .neg 31, .neg 35, .neg 38, .pos 1, .pos 35, .pos 31, .neg 40, .neg 48, .neg 73, .neg 85, .neg 1, .pos 8, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 40, .neg 31, .neg 35, .pos 1, .pos 31, .neg 34, .neg 45, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1]
def CplL5R2N4E2ObsUPre : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 40, .neg 31, .neg 35, .pos 1, .pos 31, .neg 34, .neg 45, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8]
  | ⟨_ + 2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 53, .neg 31, .neg 35, .neg 38, .neg 43, .pos 1, .pos 38, .pos 35, .pos 31, .neg 42, .neg 57, .pos 1, .pos 42, .neg 31, .neg 35, .neg 38, .pos 1, .pos 35, .pos 31, .neg 40, .neg 48, .neg 73, .neg 85, .neg 1, .pos 8, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 40, .neg 31, .neg 35, .pos 1, .pos 31, .neg 34, .neg 45, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8]
def CplL5R2N4E2ObsV : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 42, .neg 31, .neg 35, .neg 38, .pos 1, .pos 35, .pos 31, .neg 40, .neg 48, .pos 1, .pos 40, .neg 31, .neg 35, .pos 1, .pos 31, .neg 34, .neg 45, .neg 59, .pos 1, .pos 45, .pos 34, .neg 31, .neg 1, .pos 35, .pos 31, .neg 40, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨1, _⟩ => [.pos 184, .pos 153, .pos 45, .pos 34, .neg 31, .neg 1, .pos 35, .pos 31, .neg 40, .neg 1, .pos 48, .pos 40, .neg 31, .neg 35, .neg 1, .pos 38, .pos 35, .pos 31, .neg 42, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 57, .pos 42, .neg 31, .neg 35, .neg 38, .neg 1, .pos 43, .pos 38, .pos 35, .pos 31, .neg 53, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 58, .pos 53, .neg 54, .neg 130]
  | ⟨_ + 2, _⟩ => [.pos 65, .pos 59, .pos 45, .pos 34, .neg 31, .neg 1, .pos 35, .pos 31, .neg 40, .neg 1, .pos 48, .pos 40, .neg 31, .neg 35, .neg 1, .pos 38, .pos 35, .pos 31, .neg 42, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
def CplL5R2N4E2ObsM1 : Word := [.pos 1]
def CplL5R2N4E2ObsM2 : Word := [.pos 34, .neg 31]
def CplL5R2N4E2ObsTail : Word := [.neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
def CplL5R2N4E2ObsPre : Word := [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 42, .neg 31, .neg 35, .neg 38, .pos 1, .pos 35, .pos 31, .neg 40, .neg 48, .pos 1, .pos 40, .neg 31, .neg 35, .pos 1, .pos 31, .neg 34, .neg 45, .neg 59, .pos 1, .pos 45, .pos 34, .neg 31, .neg 1, .pos 35, .pos 31, .neg 40]
def CplL5R2N4E2ObsP2 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 45]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 42, .neg 31, .neg 35, .neg 38, .pos 1, .pos 35, .pos 31, .neg 40, .neg 48, .pos 1, .pos 40, .neg 31, .neg 35, .pos 1, .pos 31, .neg 34, .neg 45, .neg 59, .pos 1, .pos 45]
  | ⟨_ + 2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 31, .neg 34, .neg 1, .pos 45]
def CplL5R2N4E2ObsQ2 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 1, .pos 35, .pos 31, .neg 40, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 48, .pos 40, .neg 31, .neg 35, .neg 1, .pos 38, .pos 35, .pos 31, .neg 42, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 57, .pos 42, .neg 31, .neg 35, .neg 38, .neg 1, .pos 43, .pos 38, .pos 35, .pos 31, .neg 53, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 58, .pos 53, .neg 54, .neg 155]
  | ⟨1, _⟩ => [.neg 1, .pos 35, .pos 31, .neg 40, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 2, _⟩ => [.neg 1, .pos 35, .pos 31, .neg 40, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 8, .pos 1, .pos 85, .pos 73, .pos 48, .pos 40, .neg 31, .neg 35, .neg 1, .pos 38, .pos 35, .pos 31, .neg 42, .neg 1, .pos 57, .pos 42, .neg 31, .neg 35, .neg 38, .neg 1, .pos 43, .pos 38, .pos 35, .pos 31, .neg 53, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]

def CplL5R2N4E2Nfa4OpNat (k : Nat) : Nfa4Op :=
  if Nat.ble k 316 then
    if Nat.ble k 126 then
      if Nat.ble k 74 then
        if Nat.ble k 40 then
          if Nat.ble k 20 then
            if Nat.ble k 12 then
              if Nat.ble k 6 then
                if Nat.ble k 5 then
                  if Nat.ble k 3 then
                    if Nat.beq k 3 then .mat m4_1 m4_2 m4_12 m4_8 else .id
                  else
                    if Nat.beq k 5 then .zero else .id
                else
                  if Nat.beq k 6 then .full else .id
              else
                if Nat.ble k 8 then
                  if Nat.beq k 8 then .mat m4_0 m4_9 m4_0 m4_14 else .id
                else
                  if Nat.beq k 12 then .zero else .id
            else
              if Nat.ble k 14 then
                if Nat.ble k 13 then
                  if Nat.beq k 13 then .mat m4_1 m4_10 m4_4 m4_8 else .id
                else
                  if Nat.beq k 14 then .mat m4_2 m4_0 m4_12 m4_1 else .id
              else
                if Nat.ble k 18 then
                  if Nat.beq k 18 then .zero else .id
                else
                  if Nat.beq k 20 then .zero else .id
          else
            if Nat.ble k 30 then
              if Nat.ble k 26 then
                if Nat.ble k 24 then
                  if Nat.ble k 22 then
                    if Nat.beq k 22 then .zero else .id
                  else
                    if Nat.beq k 24 then .zero else .id
                else
                  if Nat.beq k 26 then .zero else .id
              else
                if Nat.ble k 28 then
                  if Nat.beq k 28 then .zero else .id
                else
                  if Nat.beq k 30 then .zero else .id
            else
              if Nat.ble k 36 then
                if Nat.ble k 34 then
                  if Nat.beq k 34 then .zero else .id
                else
                  if Nat.beq k 36 then .zero else .id
              else
                if Nat.ble k 38 then
                  if Nat.beq k 38 then .zero else .id
                else
                  if Nat.beq k 40 then .zero else .id
        else
          if Nat.ble k 58 then
            if Nat.ble k 50 then
              if Nat.ble k 46 then
                if Nat.ble k 43 then
                  if Nat.ble k 42 then
                    if Nat.beq k 42 then .zero else .id
                  else
                    if Nat.beq k 43 then .mat m4_7 m4_2 m4_4 m4_8 else .id
                else
                  if Nat.beq k 46 then .zero else .id
              else
                if Nat.ble k 48 then
                  if Nat.beq k 48 then .zero else .id
                else
                  if Nat.beq k 50 then .zero else .id
            else
              if Nat.ble k 54 then
                if Nat.ble k 52 then
                  if Nat.beq k 52 then .zero else .id
                else
                  if Nat.beq k 54 then .zero else .id
              else
                if Nat.ble k 56 then
                  if Nat.beq k 56 then .zero else .id
                else
                  if Nat.beq k 58 then .zero else .id
          else
            if Nat.ble k 67 then
              if Nat.ble k 64 then
                if Nat.ble k 60 then
                  if Nat.beq k 60 then .zero else .id
                else
                  if Nat.beq k 64 then .zero else .id
              else
                if Nat.ble k 66 then
                  if Nat.beq k 66 then .zero else .id
                else
                  if Nat.beq k 67 then .mat m4_7 m4_1 m4_0 m4_11 else .id
            else
              if Nat.ble k 72 then
                if Nat.ble k 68 then
                  if Nat.beq k 68 then .mat m4_1 m4_5 m4_7 m4_4 else .id
                else
                  if Nat.beq k 72 then .zero else .id
              else
                if Nat.ble k 73 then
                  if Nat.beq k 73 then .full else .id
                else
                  if Nat.beq k 74 then .zero else .id
      else
        if Nat.ble k 98 then
          if Nat.ble k 88 then
            if Nat.ble k 82 then
              if Nat.ble k 79 then
                if Nat.ble k 78 then
                  if Nat.ble k 75 then
                    if Nat.beq k 75 then .mat m4_9 m4_2 m4_12 m4_8 else .id
                  else
                    if Nat.beq k 78 then .zero else .id
                else
                  if Nat.beq k 79 then .mat m4_1 m4_6 m4_2 m4_8 else .id
              else
                if Nat.ble k 81 then
                  if Nat.beq k 81 then .full else .id
                else
                  if Nat.beq k 82 then .zero else .id
            else
              if Nat.ble k 85 then
                if Nat.ble k 83 then
                  if Nat.beq k 83 then .mat m4_1 m4_2 m4_1 m4_5 else .id
                else
                  if Nat.beq k 85 then .mat m4_1 m4_2 m4_4 m4_0 else .id
              else
                if Nat.ble k 86 then
                  if Nat.beq k 86 then .mat m4_1 m4_2 m4_4 m4_0 else .id
                else
                  if Nat.beq k 88 then .zero else .id
          else
            if Nat.ble k 94 then
              if Nat.ble k 92 then
                if Nat.ble k 90 then
                  if Nat.ble k 89 then
                    if Nat.beq k 89 then .mat m4_1 m4_2 m4_0 m4_10 else .id
                  else
                    if Nat.beq k 90 then .mat m4_1 m4_1 m4_14 m4_11 else .id
                else
                  if Nat.beq k 92 then .zero else .id
              else
                if Nat.ble k 93 then
                  if Nat.beq k 93 then .mat m4_2 m4_2 m4_4 m4_8 else .id
                else
                  if Nat.beq k 94 then .mat m4_2 m4_2 m4_4 m4_8 else .id
            else
              if Nat.ble k 96 then
                if Nat.ble k 95 then
                  if Nat.beq k 95 then .mat m4_0 m4_11 m4_13 m4_8 else .id
                else
                  if Nat.beq k 96 then .mat m4_5 m4_3 m4_9 m4_1 else .id
              else
                if Nat.ble k 97 then
                  if Nat.beq k 97 then .full else .id
                else
                  if Nat.beq k 98 then .zero else .id
        else
          if Nat.ble k 113 then
            if Nat.ble k 107 then
              if Nat.ble k 104 then
                if Nat.ble k 102 then
                  if Nat.ble k 100 then
                    if Nat.beq k 100 then .zero else .id
                  else
                    if Nat.beq k 102 then .zero else .id
                else
                  if Nat.beq k 104 then .zero else .id
              else
                if Nat.ble k 105 then
                  if Nat.beq k 105 then .mat m4_1 m4_2 m4_4 m4_10 else .id
                else
                  if Nat.beq k 107 then .mat m4_13 m4_2 m4_1 m4_8 else .id
            else
              if Nat.ble k 110 then
                if Nat.ble k 108 then
                  if Nat.beq k 108 then .mat m4_1 m4_0 m4_4 m4_8 else .id
                else
                  if Nat.beq k 110 then .zero else .id
              else
                if Nat.ble k 112 then
                  if Nat.beq k 112 then .zero else .id
                else
                  if Nat.beq k 113 then .mat m4_8 m4_2 m4_3 m4_3 else .id
          else
            if Nat.ble k 122 then
              if Nat.ble k 116 then
                if Nat.ble k 114 then
                  if Nat.beq k 114 then .mat m4_1 m4_15 m4_11 m4_5 else .id
                else
                  if Nat.beq k 116 then .mat m4_12 m4_10 m4_5 m4_8 else .id
              else
                if Nat.ble k 120 then
                  if Nat.beq k 120 then .zero else .id
                else
                  if Nat.beq k 122 then .mat m4_6 m4_2 m4_4 m4_8 else .id
            else
              if Nat.ble k 124 then
                if Nat.ble k 123 then
                  if Nat.beq k 123 then .full else .id
                else
                  if Nat.beq k 124 then .zero else .id
              else
                if Nat.ble k 125 then
                  if Nat.beq k 125 then .mat m4_10 m4_2 m4_4 m4_8 else .id
                else
                  if Nat.beq k 126 then .mat m4_4 m4_2 m4_15 m4_8 else .id
    else
      if Nat.ble k 226 then
        if Nat.ble k 176 then
          if Nat.ble k 154 then
            if Nat.ble k 141 then
              if Nat.ble k 138 then
                if Nat.ble k 136 then
                  if Nat.ble k 134 then
                    if Nat.beq k 134 then .mat m4_1 m4_1 m4_9 m4_4 else .id
                  else
                    if Nat.beq k 136 then .mat m4_0 m4_2 m4_4 m4_8 else .id
                else
                  if Nat.beq k 138 then .zero else .id
              else
                if Nat.ble k 140 then
                  if Nat.beq k 140 then .mat m4_1 m4_2 m4_0 m4_14 else .id
                else
                  if Nat.beq k 141 then .full else .id
            else
              if Nat.ble k 145 then
                if Nat.ble k 142 then
                  if Nat.beq k 142 then .zero else .id
                else
                  if Nat.beq k 145 then .mat m4_1 m4_2 m4_4 m4_14 else .id
              else
                if Nat.ble k 150 then
                  if Nat.beq k 150 then .mat m4_1 m4_0 m4_15 m4_8 else .id
                else
                  if Nat.beq k 154 then .mat m4_0 m4_2 m4_4 m4_8 else .id
          else
            if Nat.ble k 168 then
              if Nat.ble k 161 then
                if Nat.ble k 160 then
                  if Nat.ble k 156 then
                    if Nat.beq k 156 then .zero else .id
                  else
                    if Nat.beq k 160 then .zero else .id
                else
                  if Nat.beq k 161 then .mat m4_1 m4_2 m4_10 m4_8 else .id
              else
                if Nat.ble k 164 then
                  if Nat.beq k 164 then .mat m4_2 m4_2 m4_4 m4_8 else .id
                else
                  if Nat.beq k 168 then .zero else .id
            else
              if Nat.ble k 172 then
                if Nat.ble k 170 then
                  if Nat.beq k 170 then .mat m4_0 m4_0 m4_4 m4_8 else .id
                else
                  if Nat.beq k 172 then .mat m4_0 m4_2 m4_4 m4_8 else .id
              else
                if Nat.ble k 174 then
                  if Nat.beq k 174 then .mat m4_1 m4_0 m4_4 m4_8 else .id
                else
                  if Nat.beq k 176 then .mat m4_0 m4_0 m4_4 m4_8 else .id
        else
          if Nat.ble k 204 then
            if Nat.ble k 192 then
              if Nat.ble k 186 then
                if Nat.ble k 184 then
                  if Nat.ble k 182 then
                    if Nat.beq k 182 then .mat m4_10 m4_4 m4_14 m4_2 else .id
                  else
                    if Nat.beq k 184 then .mat m4_0 m4_2 m4_4 m4_8 else .id
                else
                  if Nat.beq k 186 then .zero else .id
              else
                if Nat.ble k 190 then
                  if Nat.beq k 190 then .zero else .id
                else
                  if Nat.beq k 192 then .mat m4_1 m4_9 m4_4 m4_13 else .id
            else
              if Nat.ble k 198 then
                if Nat.ble k 194 then
                  if Nat.beq k 194 then .zero else .id
                else
                  if Nat.beq k 198 then .zero else .id
              else
                if Nat.ble k 200 then
                  if Nat.beq k 200 then .zero else .id
                else
                  if Nat.beq k 204 then .zero else .id
          else
            if Nat.ble k 214 then
              if Nat.ble k 208 then
                if Nat.ble k 207 then
                  if Nat.beq k 207 then .mat m4_1 m4_8 m4_4 m4_8 else .id
                else
                  if Nat.beq k 208 then .mat m4_0 m4_2 m4_4 m4_8 else .id
              else
                if Nat.ble k 212 then
                  if Nat.beq k 212 then .mat m4_0 m4_2 m4_4 m4_8 else .id
                else
                  if Nat.beq k 214 then .zero else .id
            else
              if Nat.ble k 223 then
                if Nat.ble k 222 then
                  if Nat.beq k 222 then .zero else .id
                else
                  if Nat.beq k 223 then .full else .id
              else
                if Nat.ble k 224 then
                  if Nat.beq k 224 then .zero else .id
                else
                  if Nat.beq k 226 then .zero else .id
      else
        if Nat.ble k 274 then
          if Nat.ble k 250 then
            if Nat.ble k 238 then
              if Nat.ble k 230 then
                if Nat.ble k 228 then
                  if Nat.ble k 227 then
                    if Nat.beq k 227 then .full else .id
                  else
                    if Nat.beq k 228 then .zero else .id
                else
                  if Nat.beq k 230 then .zero else .id
              else
                if Nat.ble k 234 then
                  if Nat.beq k 234 then .zero else .id
                else
                  if Nat.beq k 238 then .mat m4_1 m4_2 m4_10 m4_8 else .id
            else
              if Nat.ble k 246 then
                if Nat.ble k 242 then
                  if Nat.beq k 242 then .zero else .id
                else
                  if Nat.beq k 246 then .zero else .id
              else
                if Nat.ble k 248 then
                  if Nat.beq k 248 then .zero else .id
                else
                  if Nat.beq k 250 then .mat m4_1 m4_0 m4_4 m4_8 else .id
          else
            if Nat.ble k 262 then
              if Nat.ble k 254 then
                if Nat.ble k 253 then
                  if Nat.beq k 253 then .mat m4_1 m4_1 m4_4 m4_8 else .id
                else
                  if Nat.beq k 254 then .mat m4_0 m4_0 m4_4 m4_8 else .id
              else
                if Nat.ble k 258 then
                  if Nat.beq k 258 then .zero else .id
                else
                  if Nat.beq k 262 then .mat m4_2 m4_2 m4_4 m4_8 else .id
            else
              if Nat.ble k 270 then
                if Nat.ble k 264 then
                  if Nat.beq k 264 then .zero else .id
                else
                  if Nat.beq k 270 then .zero else .id
              else
                if Nat.ble k 272 then
                  if Nat.beq k 272 then .zero else .id
                else
                  if Nat.beq k 274 then .zero else .id
        else
          if Nat.ble k 296 then
            if Nat.ble k 286 then
              if Nat.ble k 282 then
                if Nat.ble k 278 then
                  if Nat.ble k 276 then
                    if Nat.beq k 276 then .zero else .id
                  else
                    if Nat.beq k 278 then .zero else .id
                else
                  if Nat.beq k 282 then .zero else .id
              else
                if Nat.ble k 284 then
                  if Nat.beq k 284 then .zero else .id
                else
                  if Nat.beq k 286 then .zero else .id
            else
              if Nat.ble k 290 then
                if Nat.ble k 288 then
                  if Nat.beq k 288 then .zero else .id
                else
                  if Nat.beq k 290 then .zero else .id
              else
                if Nat.ble k 294 then
                  if Nat.beq k 294 then .zero else .id
                else
                  if Nat.beq k 296 then .zero else .id
          else
            if Nat.ble k 305 then
              if Nat.ble k 302 then
                if Nat.ble k 298 then
                  if Nat.beq k 298 then .zero else .id
                else
                  if Nat.beq k 302 then .zero else .id
              else
                if Nat.ble k 304 then
                  if Nat.beq k 304 then .zero else .id
                else
                  if Nat.beq k 305 then .mat m4_1 m4_2 m4_4 m4_3 else .id
            else
              if Nat.ble k 310 then
                if Nat.ble k 308 then
                  if Nat.beq k 308 then .zero else .id
                else
                  if Nat.beq k 310 then .mat m4_0 m4_2 m4_4 m4_8 else .id
              else
                if Nat.ble k 312 then
                  if Nat.beq k 312 then .zero else .id
                else
                  if Nat.beq k 316 then .mat m4_0 m4_2 m4_4 m4_8 else .id
  else
    if Nat.ble k 474 then
      if Nat.ble k 396 then
        if Nat.ble k 354 then
          if Nat.ble k 334 then
            if Nat.ble k 326 then
              if Nat.ble k 322 then
                if Nat.ble k 320 then
                  if Nat.ble k 318 then
                    if Nat.beq k 318 then .zero else .id
                  else
                    if Nat.beq k 320 then .zero else .id
                else
                  if Nat.beq k 322 then .zero else .id
              else
                if Nat.ble k 324 then
                  if Nat.beq k 324 then .zero else .id
                else
                  if Nat.beq k 326 then .zero else .id
            else
              if Nat.ble k 330 then
                if Nat.ble k 328 then
                  if Nat.beq k 328 then .zero else .id
                else
                  if Nat.beq k 330 then .zero else .id
              else
                if Nat.ble k 332 then
                  if Nat.beq k 332 then .zero else .id
                else
                  if Nat.beq k 334 then .zero else .id
          else
            if Nat.ble k 346 then
              if Nat.ble k 342 then
                if Nat.ble k 340 then
                  if Nat.ble k 336 then
                    if Nat.beq k 336 then .zero else .id
                  else
                    if Nat.beq k 340 then .zero else .id
                else
                  if Nat.beq k 342 then .zero else .id
              else
                if Nat.ble k 344 then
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
                if Nat.ble k 352 then
                  if Nat.beq k 352 then .zero else .id
                else
                  if Nat.beq k 354 then .zero else .id
        else
          if Nat.ble k 376 then
            if Nat.ble k 366 then
              if Nat.ble k 361 then
                if Nat.ble k 360 then
                  if Nat.ble k 358 then
                    if Nat.beq k 358 then .mat m4_10 m4_2 m4_4 m4_8 else .id
                  else
                    if Nat.beq k 360 then .zero else .id
                else
                  if Nat.beq k 361 then .zero else .id
              else
                if Nat.ble k 364 then
                  if Nat.beq k 364 then .zero else .id
                else
                  if Nat.beq k 366 then .zero else .id
            else
              if Nat.ble k 371 then
                if Nat.ble k 368 then
                  if Nat.beq k 368 then .mat m4_0 m4_8 m4_4 m4_8 else .id
                else
                  if Nat.beq k 371 then .mat m4_1 m4_2 m4_4 m4_0 else .id
              else
                if Nat.ble k 374 then
                  if Nat.beq k 374 then .zero else .id
                else
                  if Nat.beq k 376 then .zero else .id
          else
            if Nat.ble k 388 then
              if Nat.ble k 382 then
                if Nat.ble k 380 then
                  if Nat.beq k 380 then .mat m4_0 m4_2 m4_4 m4_8 else .id
                else
                  if Nat.beq k 382 then .zero else .id
              else
                if Nat.ble k 384 then
                  if Nat.beq k 384 then .zero else .id
                else
                  if Nat.beq k 388 then .zero else .id
            else
              if Nat.ble k 392 then
                if Nat.ble k 390 then
                  if Nat.beq k 390 then .zero else .id
                else
                  if Nat.beq k 392 then .zero else .id
              else
                if Nat.ble k 394 then
                  if Nat.beq k 394 then .zero else .id
                else
                  if Nat.beq k 396 then .zero else .id
      else
        if Nat.ble k 438 then
          if Nat.ble k 416 then
            if Nat.ble k 408 then
              if Nat.ble k 404 then
                if Nat.ble k 402 then
                  if Nat.ble k 398 then
                    if Nat.beq k 398 then .zero else .id
                  else
                    if Nat.beq k 402 then .zero else .id
                else
                  if Nat.beq k 404 then .zero else .id
              else
                if Nat.ble k 406 then
                  if Nat.beq k 406 then .zero else .id
                else
                  if Nat.beq k 408 then .zero else .id
            else
              if Nat.ble k 412 then
                if Nat.ble k 410 then
                  if Nat.beq k 410 then .zero else .id
                else
                  if Nat.beq k 412 then .zero else .id
              else
                if Nat.ble k 414 then
                  if Nat.beq k 414 then .mat m4_10 m4_2 m4_4 m4_8 else .id
                else
                  if Nat.beq k 416 then .zero else .id
          else
            if Nat.ble k 428 then
              if Nat.ble k 424 then
                if Nat.ble k 422 then
                  if Nat.ble k 418 then
                    if Nat.beq k 418 then .zero else .id
                  else
                    if Nat.beq k 422 then .zero else .id
                else
                  if Nat.beq k 424 then .zero else .id
              else
                if Nat.ble k 426 then
                  if Nat.beq k 426 then .zero else .id
                else
                  if Nat.beq k 428 then .zero else .id
            else
              if Nat.ble k 434 then
                if Nat.ble k 432 then
                  if Nat.beq k 432 then .zero else .id
                else
                  if Nat.beq k 434 then .zero else .id
              else
                if Nat.ble k 436 then
                  if Nat.beq k 436 then .zero else .id
                else
                  if Nat.beq k 438 then .zero else .id
        else
          if Nat.ble k 456 then
            if Nat.ble k 448 then
              if Nat.ble k 444 then
                if Nat.ble k 442 then
                  if Nat.ble k 440 then
                    if Nat.beq k 440 then .zero else .id
                  else
                    if Nat.beq k 442 then .zero else .id
                else
                  if Nat.beq k 444 then .zero else .id
              else
                if Nat.ble k 446 then
                  if Nat.beq k 446 then .zero else .id
                else
                  if Nat.beq k 448 then .zero else .id
            else
              if Nat.ble k 452 then
                if Nat.ble k 450 then
                  if Nat.beq k 450 then .zero else .id
                else
                  if Nat.beq k 452 then .zero else .id
              else
                if Nat.ble k 454 then
                  if Nat.beq k 454 then .zero else .id
                else
                  if Nat.beq k 456 then .zero else .id
          else
            if Nat.ble k 466 then
              if Nat.ble k 460 then
                if Nat.ble k 458 then
                  if Nat.beq k 458 then .zero else .id
                else
                  if Nat.beq k 460 then .zero else .id
              else
                if Nat.ble k 464 then
                  if Nat.beq k 464 then .zero else .id
                else
                  if Nat.beq k 466 then .zero else .id
            else
              if Nat.ble k 470 then
                if Nat.ble k 468 then
                  if Nat.beq k 468 then .zero else .id
                else
                  if Nat.beq k 470 then .zero else .id
              else
                if Nat.ble k 472 then
                  if Nat.beq k 472 then .zero else .id
                else
                  if Nat.beq k 474 then .zero else .id
    else
      if Nat.ble k 552 then
        if Nat.ble k 514 then
          if Nat.ble k 496 then
            if Nat.ble k 488 then
              if Nat.ble k 482 then
                if Nat.ble k 480 then
                  if Nat.ble k 476 then
                    if Nat.beq k 476 then .zero else .id
                  else
                    if Nat.beq k 480 then .zero else .id
                else
                  if Nat.beq k 482 then .zero else .id
              else
                if Nat.ble k 484 then
                  if Nat.beq k 484 then .zero else .id
                else
                  if Nat.beq k 488 then .zero else .id
            else
              if Nat.ble k 492 then
                if Nat.ble k 490 then
                  if Nat.beq k 490 then .zero else .id
                else
                  if Nat.beq k 492 then .zero else .id
              else
                if Nat.ble k 494 then
                  if Nat.beq k 494 then .zero else .id
                else
                  if Nat.beq k 496 then .zero else .id
          else
            if Nat.ble k 506 then
              if Nat.ble k 502 then
                if Nat.ble k 500 then
                  if Nat.ble k 498 then
                    if Nat.beq k 498 then .zero else .id
                  else
                    if Nat.beq k 500 then .zero else .id
                else
                  if Nat.beq k 502 then .zero else .id
              else
                if Nat.ble k 503 then
                  if Nat.beq k 503 then .zero else .id
                else
                  if Nat.beq k 506 then .zero else .id
            else
              if Nat.ble k 510 then
                if Nat.ble k 508 then
                  if Nat.beq k 508 then .zero else .id
                else
                  if Nat.beq k 510 then .zero else .id
              else
                if Nat.ble k 512 then
                  if Nat.beq k 512 then .zero else .id
                else
                  if Nat.beq k 514 then .zero else .id
        else
          if Nat.ble k 532 then
            if Nat.ble k 524 then
              if Nat.ble k 520 then
                if Nat.ble k 518 then
                  if Nat.ble k 516 then
                    if Nat.beq k 516 then .zero else .id
                  else
                    if Nat.beq k 518 then .zero else .id
                else
                  if Nat.beq k 520 then .zero else .id
              else
                if Nat.ble k 522 then
                  if Nat.beq k 522 then .zero else .id
                else
                  if Nat.beq k 524 then .zero else .id
            else
              if Nat.ble k 528 then
                if Nat.ble k 526 then
                  if Nat.beq k 526 then .zero else .id
                else
                  if Nat.beq k 528 then .zero else .id
              else
                if Nat.ble k 530 then
                  if Nat.beq k 530 then .zero else .id
                else
                  if Nat.beq k 532 then .zero else .id
          else
            if Nat.ble k 542 then
              if Nat.ble k 536 then
                if Nat.ble k 534 then
                  if Nat.beq k 534 then .zero else .id
                else
                  if Nat.beq k 536 then .zero else .id
              else
                if Nat.ble k 538 then
                  if Nat.beq k 538 then .zero else .id
                else
                  if Nat.beq k 542 then .zero else .id
            else
              if Nat.ble k 546 then
                if Nat.ble k 544 then
                  if Nat.beq k 544 then .zero else .id
                else
                  if Nat.beq k 546 then .zero else .id
              else
                if Nat.ble k 550 then
                  if Nat.beq k 550 then .zero else .id
                else
                  if Nat.beq k 552 then .zero else .id
      else
        if Nat.ble k 616 then
          if Nat.ble k 580 then
            if Nat.ble k 566 then
              if Nat.ble k 558 then
                if Nat.ble k 556 then
                  if Nat.ble k 554 then
                    if Nat.beq k 554 then .zero else .id
                  else
                    if Nat.beq k 556 then .zero else .id
                else
                  if Nat.beq k 558 then .zero else .id
              else
                if Nat.ble k 564 then
                  if Nat.beq k 564 then .zero else .id
                else
                  if Nat.beq k 566 then .zero else .id
            else
              if Nat.ble k 572 then
                if Nat.ble k 570 then
                  if Nat.beq k 570 then .zero else .id
                else
                  if Nat.beq k 572 then .zero else .id
              else
                if Nat.ble k 578 then
                  if Nat.beq k 578 then .zero else .id
                else
                  if Nat.beq k 580 then .zero else .id
          else
            if Nat.ble k 602 then
              if Nat.ble k 588 then
                if Nat.ble k 582 then
                  if Nat.beq k 582 then .zero else .id
                else
                  if Nat.beq k 588 then .zero else .id
              else
                if Nat.ble k 600 then
                  if Nat.beq k 600 then .zero else .id
                else
                  if Nat.beq k 602 then .zero else .id
            else
              if Nat.ble k 608 then
                if Nat.ble k 606 then
                  if Nat.beq k 606 then .zero else .id
                else
                  if Nat.beq k 608 then .zero else .id
              else
                if Nat.ble k 610 then
                  if Nat.beq k 610 then .zero else .id
                else
                  if Nat.beq k 616 then .zero else .id
        else
          if Nat.ble k 648 then
            if Nat.ble k 634 then
              if Nat.ble k 628 then
                if Nat.ble k 622 then
                  if Nat.ble k 620 then
                    if Nat.beq k 620 then .zero else .id
                  else
                    if Nat.beq k 622 then .zero else .id
                else
                  if Nat.beq k 628 then .zero else .id
              else
                if Nat.ble k 632 then
                  if Nat.beq k 632 then .zero else .id
                else
                  if Nat.beq k 634 then .zero else .id
            else
              if Nat.ble k 642 then
                if Nat.ble k 636 then
                  if Nat.beq k 636 then .zero else .id
                else
                  if Nat.beq k 642 then .zero else .id
              else
                if Nat.ble k 644 then
                  if Nat.beq k 644 then .zero else .id
                else
                  if Nat.beq k 648 then .zero else .id
          else
            if Nat.ble k 660 then
              if Nat.ble k 652 then
                if Nat.ble k 650 then
                  if Nat.beq k 650 then .zero else .id
                else
                  if Nat.beq k 652 then .zero else .id
              else
                if Nat.ble k 654 then
                  if Nat.beq k 654 then .zero else .id
                else
                  if Nat.beq k 660 then .zero else .id
            else
              if Nat.ble k 668 then
                if Nat.ble k 666 then
                  if Nat.beq k 666 then .zero else .id
                else
                  if Nat.beq k 668 then .zero else .id
              else
                if Nat.ble k 672 then
                  if Nat.beq k 672 then .zero else .id
                else
                  if Nat.beq k 674 then .zero else .id

def CplL5R2N4E2NFA4 : PromiseSafeNFA 4 := nfa4OfOp (fun l => CplL5R2N4E2Nfa4OpNat (encLetter l))

def checkCplL5R2N4E2WordNat (ns : List Nat) : Bool :=
  checkPdNatWord ns && evalNfa4Nat CplL5R2N4E2Nfa4OpNat ns && !(evalNfa4Nat CplL5R2N4E2Nfa4OpNat (invWordNat ns))

section
set_option maxRecDepth 16384
private theorem CplL5R2N4E2Chunk_0_ok : CplL5R2N4E2Chunk_0.all checkCplL5R2N4E2WordNat = true := by rfl
private theorem CplL5R2N4E2Chunk_1_ok : CplL5R2N4E2Chunk_1.all checkCplL5R2N4E2WordNat = true := by rfl
private theorem CplL5R2N4E2Chunk_2_ok : CplL5R2N4E2Chunk_2.all checkCplL5R2N4E2WordNat = true := by rfl
private theorem CplL5R2N4E2Chunk_3_ok : CplL5R2N4E2Chunk_3.all checkCplL5R2N4E2WordNat = true := by rfl
private theorem CplL5R2N4E2Chunk_4_ok : CplL5R2N4E2Chunk_4.all checkCplL5R2N4E2WordNat = true := by rfl
private theorem CplL5R2N4E2Chunk_5_ok : CplL5R2N4E2Chunk_5.all checkCplL5R2N4E2WordNat = true := by rfl
private theorem CplL5R2N4E2Chunk_6_ok : CplL5R2N4E2Chunk_6.all checkCplL5R2N4E2WordNat = true := by rfl
private theorem CplL5R2N4E2Chunk_7_ok : CplL5R2N4E2Chunk_7.all checkCplL5R2N4E2WordNat = true := by rfl
private theorem CplL5R2N4E2Chunk_8_ok : CplL5R2N4E2Chunk_8.all checkCplL5R2N4E2WordNat = true := by rfl
private theorem CplL5R2N4E2Chunk_9_ok : CplL5R2N4E2Chunk_9.all checkCplL5R2N4E2WordNat = true := by rfl
private theorem CplL5R2N4E2Chunk_10_ok : CplL5R2N4E2Chunk_10.all checkCplL5R2N4E2WordNat = true := by rfl
private theorem CplL5R2N4E2Chunk_11_ok : CplL5R2N4E2Chunk_11.all checkCplL5R2N4E2WordNat = true := by rfl
private theorem CplL5R2N4E2Chunk_12_ok : CplL5R2N4E2Chunk_12.all checkCplL5R2N4E2WordNat = true := by rfl
private theorem CplL5R2N4E2Chunk_13_ok : CplL5R2N4E2Chunk_13.all checkCplL5R2N4E2WordNat = true := by rfl
private theorem CplL5R2N4E2Chunk_14_ok : CplL5R2N4E2Chunk_14.all checkCplL5R2N4E2WordNat = true := by rfl
private theorem CplL5R2N4E2Chunk_15_ok : CplL5R2N4E2Chunk_15.all checkCplL5R2N4E2WordNat = true := by rfl
private theorem CplL5R2N4E2Chunk_16_ok : CplL5R2N4E2Chunk_16.all checkCplL5R2N4E2WordNat = true := by rfl
private theorem CplL5R2N4E2Chunk_17_ok : CplL5R2N4E2Chunk_17.all checkCplL5R2N4E2WordNat = true := by rfl
private theorem CplL5R2N4E2Chunk_18_ok : CplL5R2N4E2Chunk_18.all checkCplL5R2N4E2WordNat = true := by rfl
private theorem CplL5R2N4E2Chunk_19_ok : CplL5R2N4E2Chunk_19.all checkCplL5R2N4E2WordNat = true := by rfl
private theorem CplL5R2N4E2Chunk_20_ok : CplL5R2N4E2Chunk_20.all checkCplL5R2N4E2WordNat = true := by rfl

private theorem CplL5R2N4E2Chunk_all_ok : ∀ c : Fin 21, (CplL5R2N4E2Chunk c).all checkCplL5R2N4E2WordNat = true
  | ⟨0, _⟩ => CplL5R2N4E2Chunk_0_ok
  | ⟨1, _⟩ => CplL5R2N4E2Chunk_1_ok
  | ⟨2, _⟩ => CplL5R2N4E2Chunk_2_ok
  | ⟨3, _⟩ => CplL5R2N4E2Chunk_3_ok
  | ⟨4, _⟩ => CplL5R2N4E2Chunk_4_ok
  | ⟨5, _⟩ => CplL5R2N4E2Chunk_5_ok
  | ⟨6, _⟩ => CplL5R2N4E2Chunk_6_ok
  | ⟨7, _⟩ => CplL5R2N4E2Chunk_7_ok
  | ⟨8, _⟩ => CplL5R2N4E2Chunk_8_ok
  | ⟨9, _⟩ => CplL5R2N4E2Chunk_9_ok
  | ⟨10, _⟩ => CplL5R2N4E2Chunk_10_ok
  | ⟨11, _⟩ => CplL5R2N4E2Chunk_11_ok
  | ⟨12, _⟩ => CplL5R2N4E2Chunk_12_ok
  | ⟨13, _⟩ => CplL5R2N4E2Chunk_13_ok
  | ⟨14, _⟩ => CplL5R2N4E2Chunk_14_ok
  | ⟨15, _⟩ => CplL5R2N4E2Chunk_15_ok
  | ⟨16, _⟩ => CplL5R2N4E2Chunk_16_ok
  | ⟨17, _⟩ => CplL5R2N4E2Chunk_17_ok
  | ⟨18, _⟩ => CplL5R2N4E2Chunk_18_ok
  | ⟨19, _⟩ => CplL5R2N4E2Chunk_19_ok
  | ⟨_ + 20, _⟩ => CplL5R2N4E2Chunk_20_ok

private theorem CplL5R2N4E2_h7_W : ∀ i : Fin 7, W_CplL5R2N4E2 (CplL5R2N4E2H7U i ++ CplL5R2N4E2H7V i)
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, CplL5R2N4E2Chunk_0[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨1, by decide⟩, CplL5R2N4E2Chunk_1[23]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨3, by decide⟩, CplL5R2N4E2Chunk_3[16]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨3, _⟩ => ⟨⟨4, by decide⟩, CplL5R2N4E2Chunk_4[7]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨4, _⟩ => ⟨⟨10, by decide⟩, CplL5R2N4E2Chunk_10[21]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨5, _⟩ => ⟨⟨15, by decide⟩, CplL5R2N4E2Chunk_15[20]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨_ + 6, _⟩ => ⟨⟨18, by decide⟩, CplL5R2N4E2Chunk_18[5]'(by decide), List.getElem_mem (by decide), by rfl⟩

private theorem CplL5R2N4E2_h7_B : ∀ i j : Fin 7, H7E2Edge i j → B_CplL5R2N4E2 (CplL5R2N4E2H7U i ++ CplL5R2N4E2H7V j) := by
  intro i j h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨0, by decide⟩, CplL5R2N4E2Chunk_0[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨1, by decide⟩, CplL5R2N4E2Chunk_1[21]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨0, by decide⟩, CplL5R2N4E2Chunk_0[0]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨13, by decide⟩, CplL5R2N4E2Chunk_13[19]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨1, by decide⟩, CplL5R2N4E2Chunk_1[6]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨3, by decide⟩, CplL5R2N4E2Chunk_3[12]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨1, by decide⟩, CplL5R2N4E2Chunk_1[6]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨18, by decide⟩, CplL5R2N4E2Chunk_18[6]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨18, by decide⟩, CplL5R2N4E2Chunk_18[6]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨6, by decide⟩, CplL5R2N4E2Chunk_6[15]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨6, by decide⟩, CplL5R2N4E2Chunk_6[15]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨20, by decide⟩, CplL5R2N4E2Chunk_20[16]'(by decide), List.getElem_mem (by decide), by rfl⟩

private theorem CplL5R2N4E2_obs_diag : ∀ i : Fin 3, W_CplL5R2N4E2 (CplL5R2N4E2ObsU i ++ CplL5R2N4E2ObsV i)
  | ⟨0, _⟩ => ⟨⟨2, by decide⟩, CplL5R2N4E2Chunk_2[18]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨20, by decide⟩, CplL5R2N4E2Chunk_20[16]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨_ + 2, _⟩ => ⟨⟨18, by decide⟩, CplL5R2N4E2Chunk_18[6]'(by decide), List.getElem_mem (by decide), by rfl⟩

private theorem CplL5R2N4E2_obs_upper : ∀ i j : Fin 3, i.val < j.val → B_CplL5R2N4E2 (CplL5R2N4E2ObsU i ++ CplL5R2N4E2ObsV j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨15, by decide⟩, CplL5R2N4E2Chunk_15[20]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨3, by decide⟩, CplL5R2N4E2Chunk_3[16]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨4, by decide⟩, CplL5R2N4E2Chunk_4[7]'(by decide), List.getElem_mem (by decide), by rfl⟩

private theorem CplL5R2N4E2_obs_ann : ∀ i : Fin 3, B_CplL5R2N4E2 (CplL5R2N4E2ObsU i ++ (CplL5R2N4E2ObsM1 ++ (CplL5R2N4E2ObsM1 ++ (CplL5R2N4E2ObsM1 ++ (CplL5R2N4E2ObsM2 ++ CplL5R2N4E2ObsTail)))))
  | ⟨0, _⟩ => ⟨⟨1, by decide⟩, CplL5R2N4E2Chunk_1[6]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨2, by decide⟩, CplL5R2N4E2Chunk_2[4]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨_ + 2, _⟩ => ⟨⟨18, by decide⟩, CplL5R2N4E2Chunk_18[5]'(by decide), List.getElem_mem (by decide), by rfl⟩

private theorem CplL5R2N4E2_obs_pre : W_CplL5R2N4E2 (CplL5R2N4E2ObsPre ++ CplL5R2N4E2ObsTail) :=
  ⟨⟨2, by decide⟩, CplL5R2N4E2Chunk_2[18]'(by decide), List.getElem_mem (by decide), by rfl⟩

private theorem CplL5R2N4E2_obs_m1_eq : ∀ i : Fin 3, CplL5R2N4E2ObsUPre i ++ CplL5R2N4E2ObsM1 = CplL5R2N4E2ObsU i
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨_ + 2, _⟩ => rfl

private theorem CplL5R2N4E2_obs_p2_diag : ∀ i : Fin 3, W_CplL5R2N4E2 ((CplL5R2N4E2ObsP2 i ++ CplL5R2N4E2ObsM2) ++ CplL5R2N4E2ObsQ2 i)
  | ⟨0, _⟩ => ⟨⟨7, by decide⟩, CplL5R2N4E2Chunk_7[15]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨2, by decide⟩, CplL5R2N4E2Chunk_2[18]'(by decide), List.getElem_mem (by decide), by rfl⟩
  | ⟨_ + 2, _⟩ => ⟨⟨18, by decide⟩, CplL5R2N4E2Chunk_18[3]'(by decide), List.getElem_mem (by decide), by rfl⟩

private theorem CplL5R2N4E2_obs_p2_upper : ∀ i j : Fin 3, i.val < j.val → B_CplL5R2N4E2 ((CplL5R2N4E2ObsP2 i ++ CplL5R2N4E2ObsM2) ++ CplL5R2N4E2ObsQ2 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨1, by decide⟩, CplL5R2N4E2Chunk_1[15]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨10, by decide⟩, CplL5R2N4E2Chunk_10[22]'(by decide), List.getElem_mem (by decide), by rfl⟩
  · exact ⟨⟨18, by decide⟩, CplL5R2N4E2Chunk_18[4]'(by decide), List.getElem_mem (by decide), by rfl⟩
end

theorem theorem_CplL5R2N4E2_rK_ge_4_every_field (K : Type) [FieldK K] :
    utCplL5R2N4E2.isClosed 0 = true ∧
    (∀ w, B_CplL5R2N4E2 w ↔ W_CplL5R2N4E2 (invWord w)) ∧
    (∀ w, W_CplL5R2N4E2 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_CplL5R2N4E2 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_CplL5R2N4E2 B_CplL5R2N4E2) := by
  have htri3 := (theorem_triangular_Km_rank_ge_m K 3 W_CplL5R2N4E2 B_CplL5R2N4E2 CplL5R2N4E2ObsU CplL5R2N4E2ObsV
    CplL5R2N4E2_obs_diag CplL5R2N4E2_obs_upper).1
  have hno3 : ∀ rep : LinearRep K 3, ¬ SignedPromiseCertifies rep W_CplL5R2N4E2 B_CplL5R2N4E2 :=
    theorem_semigroup_invertibility_rank_gt K W_CplL5R2N4E2 B_CplL5R2N4E2
      CplL5R2N4E2ObsU CplL5R2N4E2ObsV CplL5R2N4E2_obs_diag CplL5R2N4E2_obs_upper
      CplL5R2N4E2ObsM1 CplL5R2N4E2ObsM2 CplL5R2N4E2ObsPre CplL5R2N4E2ObsTail CplL5R2N4E2_obs_ann CplL5R2N4E2_obs_pre
      CplL5R2N4E2ObsUPre CplL5R2N4E2ObsV
      (fun i => by rw [CplL5R2N4E2_obs_m1_eq i]; exact CplL5R2N4E2_obs_diag i)
      (fun i j hij => by rw [CplL5R2N4E2_obs_m1_eq i]; exact CplL5R2N4E2_obs_upper i j hij)
      CplL5R2N4E2ObsP2 CplL5R2N4E2ObsQ2 CplL5R2N4E2_obs_p2_diag CplL5R2N4E2_obs_p2_upper
  refine ⟨utCplL5R2N4E2_isClosed, CplL5R2N4E2_inv_iff, ?_, ?_, ?_⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := List.all_eq_true.mp (CplL5R2N4E2Chunk_all_ok c) ns hmem
    simp only [checkCplL5R2N4E2WordNat, Bool.and_eq_true] at hc
    have hpd := pd_of_checkPdNatWord hc.1.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := List.all_eq_true.mp (CplL5R2N4E2Chunk_all_ok c) ns hmem
    simp only [checkCplL5R2N4E2WordNat, Bool.and_eq_true] at hc
    have hpd := pd_of_checkPdNatWord hc.1.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩
  · intro r hr rep hcert
    by_cases hr3 : r < 3
    · exact htri3 r hr3 rep hcert
    · have heq : r = 3 := by omega
      subst heq
      exact hno3 rep hcert

theorem theorem_CplL5R2N4E2_exact_rK_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utCplL5R2N4E2.isClosed 0 = true ∧
    (∀ w, B_CplL5R2N4E2 w ↔ W_CplL5R2N4E2 (invWord w)) ∧
    (∀ w, W_CplL5R2N4E2 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_CplL5R2N4E2 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_CplL5R2N4E2 B_CplL5R2N4E2) ∧
    SignedPromiseCertifies (nfaToNonNeg K CplL5R2N4E2NFA4).rep W_CplL5R2N4E2 B_CplL5R2N4E2 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_CplL5R2N4E2 B_CplL5R2N4E2) ∧
    NonNegPromiseCertifies (nfaToNonNeg K CplL5R2N4E2NFA4) W_CplL5R2N4E2 B_CplL5R2N4E2 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_CplL5R2N4E2 B_CplL5R2N4E2) ∧
    NFAPromiseCertifies CplL5R2N4E2NFA4 W_CplL5R2N4E2 B_CplL5R2N4E2 := by
  have hbase := theorem_CplL5R2N4E2_rK_ge_4_every_field K
  have hlb := theorem_H7E2_universal_lower_bounds K W_CplL5R2N4E2 B_CplL5R2N4E2 CplL5R2N4E2H7U CplL5R2N4E2H7V CplL5R2N4E2_h7_W CplL5R2N4E2_h7_B
  have hnfa : NFAPromiseCertifies CplL5R2N4E2NFA4 W_CplL5R2N4E2 B_CplL5R2N4E2 := by
    constructor
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := List.all_eq_true.mp (CplL5R2N4E2Chunk_all_ok c) ns hmem
      simp only [checkCplL5R2N4E2WordNat, Bool.and_eq_true] at hc
      have hpd := pd_of_checkPdNatWord hc.1.1
      exact (evalNfa4Nat_iff CplL5R2N4E2Nfa4OpNat ns hpd.1).mp hc.1.2
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := List.all_eq_true.mp (CplL5R2N4E2Chunk_all_ok c) ns hmem
      simp only [checkCplL5R2N4E2WordNat, Bool.and_eq_true, Bool.not_eq_true'] at hc
      have hpd := pd_of_checkPdNatWord hc.1.1
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff CplL5R2N4E2Nfa4OpNat (invWordNat ns) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2] at ht; cases ht
  have hnn := theorem_nfa_compiles_to_nonneg K CplL5R2N4E2NFA4 W_CplL5R2N4E2 B_CplL5R2N4E2 hnfa
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2, hnn, hlb.2.1, hnn, hlb.2.2, hnfa⟩

-- 3C. SIDE A BASE: ENTIRE UNFILTERED `Full_1464` (`499 + 499 = 998` WORDS, EXACT `3 < 4`!)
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
-- SECTION 4 (PILLAR 2B — UNIVERSAL `∀ m : Nat` PARAMETRIC GLOBAL UNFILTERED SEPARATION):
--   1. Full `OrderIso` commutation with `atomPos`, `atomNeg`, `evalWord`, `ptLt`, `inPd`, `invWord`
--   2. General `DisjointFreshPairs m φ` active `+2m`-word extension (`[pos a_r, neg b_r]`)
--   3. Exact rank-preserving restriction (`restrictRep`, `restrictNonNeg`, `restrictNFA`)
--      and exact lifting (`liftRep3`, `liftNFA4`) for ALL `m : Nat`!
--   4. Machine-proved `∀ m : Nat` Side A (`r_K = 3 < 4 = r_+ = r_NFA`) AND Side B
--      (`4 = r_K = r_+ = r_NFA`, with `4 <= r_K` over EVERY `[FieldK K]`) PLUS constructive
--      non-vacuous canonical instantiations `(shiftIso m, canonicalExt m)`!
-- ============================================================================

structure OrderIso where
  f : Nat → Nat
  map_zero : f 0 = 0
  strictMono : ∀ {a b : Nat}, a < b → f a < f b

namespace OrderIso

theorem injective (φ : OrderIso) {a b : Nat} (h : φ.f a = φ.f b) : a = b := by
  by_cases h1 : a < b
  · exfalso; have hlt := φ.strictMono h1; rw [h] at hlt; exact Nat.lt_irrefl _ hlt
  · by_cases h2 : b < a
    · exfalso; have hlt := φ.strictMono h2; rw [h] at hlt; exact Nat.lt_irrefl _ hlt
    · omega

theorem lt_iff (φ : OrderIso) {a b : Nat} : φ.f a < φ.f b ↔ a < b := by
  constructor
  · intro h
    by_cases h1 : a < b
    · exact h1
    · by_cases h2 : b < a
      · exfalso; exact Nat.lt_asymm h (φ.strictMono h2)
      · have heq : a = b := by omega
        subst heq; exfalso; exact Nat.lt_irrefl _ h
  · exact φ.strictMono

theorem le_iff (φ : OrderIso) {a b : Nat} : φ.f a ≤ φ.f b ↔ a ≤ b := by
  constructor
  · intro h
    by_cases h1 : a ≤ b
    · exact h1
    · have hgt : b < a := by omega
      have hlt := φ.strictMono hgt
      omega
  · intro h
    by_cases h1 : a < b
    · exact Nat.le_of_lt (φ.strictMono h1)
    · have heq : a = b := by omega
      subst heq; exact Nat.le_refl _

theorem pos_of_pos (φ : OrderIso) {e : Nat} (he : 1 ≤ e) : 1 ≤ φ.f e := by
  have hlt : 0 < e := by omega
  have hfl := φ.strictMono hlt
  rw [φ.map_zero] at hfl
  omega

def mapStack (φ : OrderIso) (s : Stack) : Stack := s.map φ.f

def mapLetter (φ : OrderIso) : SignedLetter → SignedLetter
  | .pos e => .pos (φ.f e)
  | .neg e => .neg (φ.f e)

def mapWord (φ : OrderIso) (w : Word) : Word := w.map φ.mapLetter

theorem mapLetter_inj (φ : OrderIso) {a b : SignedLetter} (h : φ.mapLetter a = φ.mapLetter b) : a = b := by
  cases a <;> cases b <;> simp [mapLetter] at h
  · exact congrArg SignedLetter.pos (φ.injective h)
  · exact congrArg SignedLetter.neg (φ.injective h)

theorem mapWord_inj (φ : OrderIso) : ∀ {w₁ w₂ : Word}, φ.mapWord w₁ = φ.mapWord w₂ → w₁ = w₂
  | [], [], _ => rfl
  | _ :: _, [], h => by simp [mapWord] at h
  | [], _ :: _, h => by simp [mapWord] at h
  | a :: as, b :: bs, h => by
      simp [mapWord] at h
      rw [φ.mapLetter_inj h.1, φ.mapWord_inj h.2]

theorem mapLetter_valid (φ : OrderIso) {a : SignedLetter} (ha : a.valid) : (φ.mapLetter a).valid := by
  cases a with
  | pos e => exact φ.pos_of_pos ha
  | neg e => exact φ.pos_of_pos ha

theorem mapWord_valid (φ : OrderIso) {w : Word} (hw : ValidWord w) : ValidWord (φ.mapWord w) := by
  intro a ha
  unfold mapWord at ha
  rw [List.mem_map] at ha
  rcases ha with ⟨b, hb, rfl⟩
  exact φ.mapLetter_valid (hw b hb)

theorem mapLetter_inv (φ : OrderIso) : ∀ a : SignedLetter, (φ.mapLetter a).inv = φ.mapLetter a.inv
  | .pos _ => rfl
  | .neg _ => rfl

theorem mapWord_inv (φ : OrderIso) (w : Word) : invWord (φ.mapWord w) = φ.mapWord (invWord w) := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    simp only [mapWord, List.map_cons, invWord_cons, List.map_append] at ih ⊢
    rw [ih, mapLetter_inv]
    rfl

theorem mapWord_append (φ : OrderIso) (u v : Word) : φ.mapWord (u ++ v) = φ.mapWord u ++ φ.mapWord v :=
  List.map_append

theorem mapAtomPos (φ : OrderIso) {e : Nat} (he : 1 ≤ e) :
    ∀ s : Stack, atomPos (φ.f e) (φ.mapStack s) = φ.mapStack (atomPos e s)
  | [] => rfl
  | [0] => by simp [mapStack, φ.map_zero, atomPos]
  | 0 :: t :: tail => by
      simp only [mapStack, List.map_cons, φ.map_zero, atomPos]
      by_cases hlt : t < e
      · have hlt' : φ.f t < φ.f e := φ.strictMono hlt
        simp [hlt, hlt']
      · have hlt' : ¬ (φ.f t < φ.f e) := fun h => hlt (φ.lt_iff.mp h)
        by_cases heq : t = e
        · subst heq
          simp [hlt, hlt', φ.map_zero]
        · have heq' : φ.f t ≠ φ.f e := fun h => heq (φ.injective h)
          simp [hlt, hlt', heq, heq', φ.map_zero]
  | (h + 1) :: rest => by
      have hpos : 1 ≤ φ.f (h + 1) := φ.pos_of_pos (Nat.succ_le_succ (Nat.zero_le h))
      simp only [mapStack, List.map_cons]
      generalize hy : φ.f (h + 1) = y
      rw [hy] at hpos
      cases y with
      | zero => omega
      | succ k =>
        simp only [atomPos]
        by_cases hlt : e < h + 1
        · have hlt' : φ.f e < k + 1 := by rw [← hy]; exact φ.strictMono hlt
          simp [hlt, hlt', hy]
        · have hlt' : ¬ (φ.f e < k + 1) := by
            rw [← hy]; intro h'; exact hlt (φ.lt_iff.mp h')
          simp [hlt, hlt', hy]

theorem mapAtomNeg (φ : OrderIso) {e : Nat} :
    ∀ s : Stack, atomNeg (φ.f e) (φ.mapStack s) = φ.mapStack (atomNeg e s)
  | [] => rfl
  | h :: rest => by
      simp only [mapStack, List.map_cons, atomNeg]
      by_cases hgt : e < h
      · have hgt' : φ.f e < φ.f h := φ.strictMono hgt
        simp [hgt, hgt']
      · have hgt' : ¬ (φ.f e < φ.f h) := fun hh => hgt (φ.lt_iff.mp hh)
        by_cases hlt : h < e
        · have hlt' : φ.f h < φ.f e := φ.strictMono hlt
          simp [hgt, hgt', hlt, hlt', φ.map_zero]
        · have hlt' : ¬ (φ.f h < φ.f e) := fun hh => hlt (φ.lt_iff.mp hh)
          simp only [hgt, hgt', hlt, hlt', ite_false]
          cases rest with
          | nil => simp
          | cons t tail =>
            cases t with
            | zero =>
              cases tail with
              | nil => simp [φ.map_zero]
              | cons v vs =>
                simp only [List.map_cons, φ.map_zero]
                by_cases hve : v ≤ e
                · have hve' : φ.f v ≤ φ.f e := φ.le_iff.mpr hve
                  simp [hve, hve', φ.map_zero]
                · have hve' : ¬ (φ.f v ≤ φ.f e) := fun hh => hve (φ.le_iff.mp hh)
                  simp [hve, hve', φ.map_zero]
            | succ u =>
              have hu : 1 ≤ φ.f (u + 1) := φ.pos_of_pos (Nat.succ_le_succ (Nat.zero_le u))
              simp only [List.map_cons]
              generalize hz : φ.f (u + 1) = z
              rw [hz] at hu
              cases z with
              | zero => omega
              | succ ku => simp

theorem mapStepLetter (φ : OrderIso) {a : SignedLetter} (ha : a.valid) (s : Stack) :
    stepLetter (φ.mapLetter a) (φ.mapStack s) = φ.mapStack (stepLetter a s) := by
  cases a with
  | pos e => exact φ.mapAtomPos ha s
  | neg e => exact φ.mapAtomNeg s

theorem mapEvalWord (φ : OrderIso) :
    ∀ {w : Word}, ValidWord w → ∀ s : Stack, evalWord (φ.mapWord w) (φ.mapStack s) = φ.mapStack (evalWord w s)
  | [], _, _ => rfl
  | a :: rest, hw, s => by
      simp only [mapWord, List.map_cons, evalWord]
      rw [φ.mapStepLetter (hw a (List.mem_cons_self ..)) s]
      exact φ.mapEvalWord (fun b hb => hw b (List.mem_cons_of_mem _ hb)) (stepLetter a s)

theorem ptLt_iff (φ : OrderIso) : ∀ s₁ s₂ : Stack, ptLt (φ.mapStack s₁) (φ.mapStack s₂) ↔ ptLt s₁ s₂
  | [], [] => Iff.rfl
  | [], _ :: _ => Iff.rfl
  | _ :: _, [] => Iff.rfl
  | a :: as, b :: bs => by
      simp only [mapStack, List.map_cons, ptLt]
      constructor
      · rintro (hba | ⟨heq, hrest⟩)
        · exact Or.inl (φ.lt_iff.mp hba)
        · exact Or.inr ⟨φ.injective heq, (φ.ptLt_iff as bs).mp hrest⟩
      · rintro (hba | ⟨rfl, hrest⟩)
        · exact Or.inl (φ.strictMono hba)
        · exact Or.inr ⟨rfl, (φ.ptLt_iff as bs).mpr hrest⟩

theorem mapStack_inj (φ : OrderIso) : ∀ {s₁ s₂ : Stack}, φ.mapStack s₁ = φ.mapStack s₂ → s₁ = s₂
  | [], [], _ => rfl
  | _ :: _, [], h => by simp [mapStack] at h
  | [], _ :: _, h => by simp [mapStack] at h
  | a :: as, b :: bs, h => by
      simp [mapStack] at h
      rw [φ.injective h.1, φ.mapStack_inj h.2]

theorem inPd_iff (φ : OrderIso) {w : Word} (hw : ValidWord w) :
    inPd (φ.mapWord w) ↔ inPd w := by
  unfold inPd inPdStack ptLe
  have h0 : φ.mapStack [0] = [0] := by simp [mapStack, φ.map_zero]
  have hev : evalWord (φ.mapWord w) [0] = φ.mapStack (evalWord w [0]) := by
    conv => lhs; rw [← h0]
    exact φ.mapEvalWord hw [0]
  rw [hev]
  constructor
  · rintro (heq | hlt)
    · exact Or.inl (φ.mapStack_inj (by rw [h0]; exact heq))
    · exact Or.inr ((φ.ptLt_iff [0] (evalWord w [0])).mp (by rw [h0]; exact hlt))
  · rintro (heq | hlt)
    · have h := congrArg φ.mapStack heq
      rw [h0] at h
      exact Or.inl h
    · have h := (φ.ptLt_iff [0] (evalWord w [0])).mpr hlt
      rw [h0] at h
      exact Or.inr h

end OrderIso

-- 4B. Disjoint Active Fresh-Pair Extension (`∀ m : Nat`, `+2m` active `[pos a_r, neg b_r]` words!)
structure DisjointFreshPairs (m : Nat) (φ : OrderIso) where
  a : Fin (2 * m) → Nat
  b : Fin (2 * m) → Nat
  a_ge_one : ∀ r, 1 ≤ a r
  a_lt_b : ∀ r, a r < b r
  disj_a_phi : ∀ r x, a r ≠ φ.f x
  disj_b_phi : ∀ r x, b r ≠ φ.f x
  disj_ab : ∀ r₁ r₂, a r₁ ≠ b r₂
  a_inj : ∀ r₁ r₂, a r₁ = a r₂ → r₁ = r₂
  b_inj : ∀ r₁ r₂, b r₁ = b r₂ → r₁ = r₂

def freshPosWord {m : Nat} {φ : OrderIso} (ext : DisjointFreshPairs m φ) (r : Fin (2 * m)) : Word :=
  [.pos (ext.a r), .neg (ext.b r)]

def freshNegWord {m : Nat} {φ : OrderIso} (ext : DisjointFreshPairs m φ) (r : Fin (2 * m)) : Word :=
  [.pos (ext.b r), .neg (ext.a r)]

theorem freshPosWord_inv {m : Nat} {φ : OrderIso} (ext : DisjointFreshPairs m φ) (r : Fin (2 * m)) :
    invWord (freshPosWord ext r) = freshNegWord ext r := rfl

theorem freshNegWord_inv {m : Nat} {φ : OrderIso} (ext : DisjointFreshPairs m φ) (r : Fin (2 * m)) :
    invWord (freshNegWord ext r) = freshPosWord ext r := rfl

theorem freshPosWord_valid {m : Nat} {φ : OrderIso} (ext : DisjointFreshPairs m φ) (r : Fin (2 * m)) :
    ValidWord (freshPosWord ext r) := by
  intro l hl
  have ha := ext.a_ge_one r
  have hab := ext.a_lt_b r
  simp only [freshPosWord, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact ha
  · change 1 ≤ ext.b r; omega

theorem freshNegWord_valid {m : Nat} {φ : OrderIso} (ext : DisjointFreshPairs m φ) (r : Fin (2 * m)) :
    ValidWord (freshNegWord ext r) := by
  rw [← freshPosWord_inv]; exact invWord_valid (freshPosWord_valid ext r)

theorem freshPosWord_inPd {m : Nat} {φ : OrderIso} (ext : DisjointFreshPairs m φ) (r : Fin (2 * m)) :
    inPd (freshPosWord ext r) := by
  have hab : ext.a r < ext.b r := ext.a_lt_b r
  have hnot : ¬ (ext.b r < ext.a r) := by omega
  simp only [inPd, inPdStack, freshPosWord, evalWord, stepLetter, atomPos, atomNeg, ptLe, ptLt,
    hnot, ite_false, hab, ite_true]
  exact Or.inr (Or.inr ⟨trivial, trivial⟩)

theorem freshNegWord_not_inPd {m : Nat} {φ : OrderIso} (ext : DisjointFreshPairs m φ) (r : Fin (2 * m)) :
    ¬ inPd (freshNegWord ext r) := by
  have ha := ext.a_ge_one r
  have hab : ext.a r < ext.b r := ext.a_lt_b r
  simp only [inPd, inPdStack, freshNegWord, evalWord, stepLetter, atomPos, atomNeg, ptLe, ptLt,
    hab, ite_true]
  intro h
  rcases h with heq | (hlt | ⟨heq0, _⟩)
  · injection heq with h0; omega
  · omega
  · omega

theorem freshPosWord_inj {m : Nat} {φ : OrderIso} (ext : DisjointFreshPairs m φ)
    {r₁ r₂ : Fin (2 * m)} (h : freshPosWord ext r₁ = freshPosWord ext r₂) : r₁ = r₂ := by
  unfold freshPosWord at h
  injection h with h1 _
  injection h1 with ha
  exact ext.a_inj r₁ r₂ ha

theorem freshPosWord_disj_mapWord {m : Nat} {φ : OrderIso} (ext : DisjointFreshPairs m φ)
    (r : Fin (2 * m)) (w0 : Word) : freshPosWord ext r ≠ φ.mapWord w0 := by
  intro h
  cases w0 with
  | nil => simp [freshPosWord, OrderIso.mapWord] at h
  | cons l rest =>
    simp only [freshPosWord, OrderIso.mapWord, List.map_cons] at h
    injection h with h1 _
    cases l with
    | pos x =>
      simp only [OrderIso.mapLetter] at h1
      injection h1 with hax
      exact ext.disj_a_phi r x hax
    | neg x =>
      simp only [OrderIso.mapLetter] at h1
      cases h1

def W_ext (W0 : Word → Prop) {m : Nat} (φ : OrderIso) (ext : DisjointFreshPairs m φ) (w : Word) : Prop :=
  (∃ w0, W0 w0 ∧ w = φ.mapWord w0) ∨ (∃ r : Fin (2 * m), w = freshPosWord ext r)

def B_ext (B0 : Word → Prop) {m : Nat} (φ : OrderIso) (ext : DisjointFreshPairs m φ) (w : Word) : Prop :=
  (∃ b0, B0 b0 ∧ w = φ.mapWord b0) ∨ (∃ r : Fin (2 * m), w = freshNegWord ext r)

theorem W_ext_inv_iff {W0 B0 : Word → Prop} (hinv : ∀ w, B0 w ↔ W0 (invWord w))
    {m : Nat} (φ : OrderIso) (ext : DisjointFreshPairs m φ) (w : Word) :
    B_ext B0 φ ext w ↔ W_ext W0 φ ext (invWord w) := by
  constructor
  · rintro (⟨b0, hb0, rfl⟩ | ⟨r, rfl⟩)
    · exact Or.inl ⟨invWord b0, (hinv b0).mp hb0, φ.mapWord_inv b0⟩
    · exact Or.inr ⟨r, freshNegWord_inv ext r⟩
  · rintro (⟨w0, hw0, h⟩ | ⟨r, h⟩)
    · left
      refine ⟨invWord w0, (hinv (invWord w0)).mpr (by rw [invWord_invWord]; exact hw0), ?_⟩
      rw [← invWord_invWord w, h, φ.mapWord_inv]
    · right
      refine ⟨r, ?_⟩
      rw [← invWord_invWord w, h, freshPosWord_inv]

theorem W_ext_pd_sound {W0 B0 : Word → Prop}
    (hW : ∀ w, W0 w → ValidWord w ∧ inPd w)
    (hB : ∀ w, B0 w → ValidWord w ∧ ¬ inPd w)
    {m : Nat} (φ : OrderIso) (ext : DisjointFreshPairs m φ) :
    (∀ w, W_ext W0 φ ext w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_ext B0 φ ext w → ValidWord w ∧ ¬ inPd w) := by
  constructor
  · rintro w (⟨w0, hw0, rfl⟩ | ⟨r, rfl⟩)
    · have h0 := hW w0 hw0
      exact ⟨φ.mapWord_valid h0.1, (φ.inPd_iff h0.1).mpr h0.2⟩
    · exact ⟨freshPosWord_valid ext r, freshPosWord_inPd ext r⟩
  · rintro w (⟨b0, hb0, rfl⟩ | ⟨r, rfl⟩)
    · have h0 := hB b0 hb0
      exact ⟨φ.mapWord_valid h0.1, fun h => h0.2 ((φ.inPd_iff h0.1).mp h)⟩
    · exact ⟨freshNegWord_valid ext r, freshNegWord_not_inPd ext r⟩

-- 4C. Exact Rank Restriction (Lower Bounds Transfer Along ANY `OrderIso φ`!)
def restrictRep {K : Type} [FieldK K] {r : Nat} (rep : LinearRep K r) (φ : OrderIso) : LinearRep K r where
  alpha := rep.alpha
  mat := fun a => rep.mat (φ.mapLetter a)
  omega := rep.omega

theorem restrictRep_fwd {K : Type} [FieldK K] {r : Nat} (rep : LinearRep K r) (φ : OrderIso) :
    ∀ (w : Word) (v : Fin r → K),
      fwdVec { restrictRep rep φ with alpha := v } w =
      fwdVec { rep with alpha := v } (φ.mapWord w)
  | [], _ => rfl
  | a :: rest, v => by
      simp only [OrderIso.mapWord, List.map_cons, fwdVec, restrictRep]
      exact restrictRep_fwd rep φ rest (FieldK.vecMat v (rep.mat (φ.mapLetter a)))

theorem restrictRep_eval {K : Type} [FieldK K] {r : Nat} (rep : LinearRep K r) (φ : OrderIso) (w : Word) :
    evalRep (restrictRep rep φ) w = evalRep rep (φ.mapWord w) := by
  unfold evalRep
  have h := restrictRep_fwd rep φ w rep.alpha
  change FieldK.dot (fwdVec { restrictRep rep φ with alpha := rep.alpha } w) rep.omega = _
  rw [h]

theorem restrictRep_certifies {K : Type} [FieldK K] {r : Nat} (rep : LinearRep K r)
    {W0 B0 : Word → Prop} {m : Nat} (φ : OrderIso) (ext : DisjointFreshPairs m φ)
    (hcert : SignedPromiseCertifies rep (W_ext W0 φ ext) (B_ext B0 φ ext)) :
    SignedPromiseCertifies (restrictRep rep φ) W0 B0 := by
  constructor
  · intro w hw; rw [restrictRep_eval]; exact hcert.1 _ (Or.inl ⟨w, hw, rfl⟩)
  · intro b hb; rw [restrictRep_eval]; exact hcert.2 _ (Or.inl ⟨b, hb, rfl⟩)

def restrictNonNeg {K : Type} [OrderedFieldK K] {r : Nat}
    (nn : NonNegLinearRep K r) (φ : OrderIso) : NonNegLinearRep K r where
  rep := restrictRep nn.rep φ
  alpha_nonneg := nn.alpha_nonneg
  mat_nonneg := fun a i j => nn.mat_nonneg (φ.mapLetter a) i j
  omega_nonneg := nn.omega_nonneg

theorem restrictNonNeg_certifies {K : Type} [OrderedFieldK K] {r : Nat}
    (nn : NonNegLinearRep K r)
    {W0 B0 : Word → Prop} {m : Nat} (φ : OrderIso) (ext : DisjointFreshPairs m φ)
    (hcert : NonNegPromiseCertifies nn (W_ext W0 φ ext) (B_ext B0 φ ext)) :
    NonNegPromiseCertifies (restrictNonNeg nn φ) W0 B0 :=
  restrictRep_certifies nn.rep φ ext hcert

def restrictNFA {r : Nat} (A : PromiseSafeNFA r) (φ : OrderIso) : PromiseSafeNFA r where
  init := A.init
  accept := A.accept
  trans := fun q1 a q2 => A.trans q1 (φ.mapLetter a) q2

theorem restrictNFA_run {r : Nat} (A : PromiseSafeNFA r) (φ : OrderIso) :
    ∀ (w : Word) (q0 qf : Fin r), nfaRun (restrictNFA A φ) q0 w qf ↔ nfaRun A q0 (φ.mapWord w) qf
  | [], _, _ => Iff.rfl
  | a :: rest, q0, qf => by
      simp only [OrderIso.mapWord, List.map_cons, nfaRun, restrictNFA]
      constructor
      · rintro ⟨q1, ht, hr⟩; exact ⟨q1, ht, (restrictNFA_run A φ rest q1 qf).mp hr⟩
      · rintro ⟨q1, ht, hr⟩; exact ⟨q1, ht, (restrictNFA_run A φ rest q1 qf).mpr hr⟩

theorem restrictNFA_certifies {r : Nat} (A : PromiseSafeNFA r)
    {W0 B0 : Word → Prop} {m : Nat} (φ : OrderIso) (ext : DisjointFreshPairs m φ)
    (hcert : NFAPromiseCertifies A (W_ext W0 φ ext) (B_ext B0 φ ext)) :
    NFAPromiseCertifies (restrictNFA A φ) W0 B0 := by
  constructor
  · intro w hw
    rcases hcert.1 _ (Or.inl ⟨w, hw, rfl⟩) with ⟨q0, qf, hi, hr, ha⟩
    exact ⟨q0, qf, hi, (restrictNFA_run A φ w q0 qf).mpr hr, ha⟩
  · intro b hb hacc
    rcases hacc with ⟨q0, qf, hi, hr, ha⟩
    exact hcert.2 _ (Or.inl ⟨b, hb, rfl⟩) ⟨q0, qf, hi, (restrictNFA_run A φ b q0 qf).mp hr, ha⟩

-- 4D. Exact Upper-Bound Lifting (`liftNFA4` and `liftRep3`) for ALL `m : Nat`!
def liftNFA4 (A0 : PromiseSafeNFA 4) {m : Nat} (φ : OrderIso) (ext : DisjointFreshPairs m φ) :
    PromiseSafeNFA 4 where
  init := A0.init
  accept := A0.accept
  trans := fun q1 l q2 =>
    (∃ x : SignedLetter, l = φ.mapLetter x ∧ A0.trans q1 x q2) ∨
    (((∃ r : Fin (2 * m), l = .pos (ext.a r)) ∨ (∃ r : Fin (2 * m), l = .neg (ext.b r))) ∧ q1 = q2)

theorem liftNFA4_trans_mapLetter (A0 : PromiseSafeNFA 4) {m : Nat} (φ : OrderIso) (ext : DisjointFreshPairs m φ)
    (q1 q2 : Fin 4) (x : SignedLetter) :
    (liftNFA4 A0 φ ext).trans q1 (φ.mapLetter x) q2 ↔ A0.trans q1 x q2 := by
  unfold liftNFA4
  constructor
  · rintro (⟨x', hx', ht⟩ | ⟨⟨r, hr⟩ | ⟨r, hr⟩, _⟩)
    · have := φ.mapLetter_inj hx'; subst this; exact ht
    · cases x with
      | pos e => simp [OrderIso.mapLetter] at hr; exact False.elim (ext.disj_a_phi r e hr.symm)
      | neg e => simp [OrderIso.mapLetter] at hr
    · cases x with
      | pos e => simp [OrderIso.mapLetter] at hr
      | neg e => simp [OrderIso.mapLetter] at hr; exact False.elim (ext.disj_b_phi r e hr.symm)
  · intro ht; exact Or.inl ⟨x, rfl, ht⟩

theorem liftNFA4_run_mapWord (A0 : PromiseSafeNFA 4) {m : Nat} (φ : OrderIso) (ext : DisjointFreshPairs m φ) :
    ∀ (w : Word) (q0 qf : Fin 4),
      nfaRun (liftNFA4 A0 φ ext) q0 (φ.mapWord w) qf ↔ nfaRun A0 q0 w qf
  | [], _, _ => Iff.rfl
  | x :: rest, q0, qf => by
      simp only [OrderIso.mapWord, List.map_cons, nfaRun]
      constructor
      · rintro ⟨q1, ht, hr⟩
        exact ⟨q1, (liftNFA4_trans_mapLetter A0 φ ext q0 q1 x).mp ht,
          (liftNFA4_run_mapWord A0 φ ext rest q1 qf).mp hr⟩
      · rintro ⟨q1, ht, hr⟩
        exact ⟨q1, (liftNFA4_trans_mapLetter A0 φ ext q0 q1 x).mpr ht,
          (liftNFA4_run_mapWord A0 φ ext rest q1 qf).mpr hr⟩

theorem liftNFA4_certifies (A0 : PromiseSafeNFA 4)
    (hinit0 : A0.init ⟨0, by decide⟩) (hacc0 : A0.accept ⟨0, by decide⟩)
    {W0 B0 : Word → Prop} (hA0 : NFAPromiseCertifies A0 W0 B0)
    {m : Nat} (φ : OrderIso) (ext : DisjointFreshPairs m φ) :
    NFAPromiseCertifies (liftNFA4 A0 φ ext) (W_ext W0 φ ext) (B_ext B0 φ ext) := by
  constructor
  · rintro w (⟨w0, hw0, rfl⟩ | ⟨r, rfl⟩)
    · rcases hA0.1 w0 hw0 with ⟨q0, qf, hi, hr, ha⟩
      exact ⟨q0, qf, hi, (liftNFA4_run_mapWord A0 φ ext w0 q0 qf).mpr hr, ha⟩
    · refine ⟨⟨0, by decide⟩, ⟨0, by decide⟩, hinit0, ?_, hacc0⟩
      refine ⟨⟨0, by decide⟩, Or.inr ⟨Or.inl ⟨r, rfl⟩, rfl⟩, ⟨⟨0, by decide⟩, Or.inr ⟨Or.inr ⟨r, rfl⟩, rfl⟩, rfl⟩⟩
  · rintro w (⟨b0, hb0, rfl⟩ | ⟨r, rfl⟩) hacc
    · rcases hacc with ⟨q0, qf, hi, hr, ha⟩
      exact hA0.2 b0 hb0 ⟨q0, qf, hi, (liftNFA4_run_mapWord A0 φ ext b0 q0 qf).mp hr, ha⟩
    · rcases hacc with ⟨q0, qf, _, ⟨q1, ht, _⟩, _⟩
      unfold liftNFA4 at ht
      rcases ht with ⟨x, hx, _⟩ | ⟨⟨r', hr'⟩ | ⟨r', hr'⟩, _⟩
      · cases x with
        | pos e => simp [OrderIso.mapLetter] at hx; exact ext.disj_b_phi r e hx
        | neg e => simp [OrderIso.mapLetter] at hx
      · injection hr' with hba; exact ext.disj_ab r' r hba.symm
      · cases hr'

noncomputable def liftRep3 (K : Type) [FieldK K] (rep0 : LinearRep K 3)
    {m : Nat} (φ : OrderIso) (ext : DisjointFreshPairs m φ) : LinearRep K 3 where
  alpha := rep0.alpha
  omega := rep0.omega
  mat := fun l =>
    @dite _ (∃ x : SignedLetter, l = φ.mapLetter x) (Classical.propDecidable _)
      (fun h => rep0.mat (Classical.choose h))
      (fun _ =>
        @ite _ (∃ r : Fin (2 * m), l = .pos (ext.a r)) (Classical.propDecidable _)
          (fun i j =>
            if i.val == j.val then FieldK.one
            else if i.val == 0 && j.val == 2 then FieldK.one
            else FieldK.zero)
          (@ite _ (∃ r : Fin (2 * m), l = .neg (ext.b r)) (Classical.propDecidable _)
            (fun i j => if i.val == j.val then FieldK.one else FieldK.zero)
            (fun _ _ => FieldK.zero)))

theorem liftRep3_mat_mapLetter (K : Type) [FieldK K] (rep0 : LinearRep K 3)
    {m : Nat} (φ : OrderIso) (ext : DisjointFreshPairs m φ) (x : SignedLetter) :
    (liftRep3 K rep0 φ ext).mat (φ.mapLetter x) = rep0.mat x := by
  unfold liftRep3
  dsimp only
  have hex : ∃ y : SignedLetter, φ.mapLetter x = φ.mapLetter y := ⟨x, rfl⟩
  rw [dif_pos hex]
  have hch := Classical.choose_spec hex
  have heq : x = Classical.choose hex := φ.mapLetter_inj hch
  rw [← heq]

theorem liftRep3_fwd_mapWord (K : Type) [FieldK K] (rep0 : LinearRep K 3)
    {m : Nat} (φ : OrderIso) (ext : DisjointFreshPairs m φ) :
    ∀ (w : Word) (v : Fin 3 → K),
      fwdVec { liftRep3 K rep0 φ ext with alpha := v } (φ.mapWord w) =
      fwdVec { rep0 with alpha := v } w
  | [], _ => rfl
  | x :: rest, v => by
      simp only [OrderIso.mapWord, List.map_cons, fwdVec]
      change fwdVec { liftRep3 K rep0 φ ext with alpha := FieldK.vecMat v ((liftRep3 K rep0 φ ext).mat (φ.mapLetter x)) } (φ.mapWord rest) = _
      rw [liftRep3_mat_mapLetter K rep0 φ ext x]
      exact liftRep3_fwd_mapWord K rep0 φ ext rest (FieldK.vecMat v (rep0.mat x))

theorem liftRep3_eval_mapWord (K : Type) [FieldK K] (rep0 : LinearRep K 3)
    {m : Nat} (φ : OrderIso) (ext : DisjointFreshPairs m φ) (w : Word) :
    evalRep (liftRep3 K rep0 φ ext) (φ.mapWord w) = evalRep rep0 w := by
  unfold evalRep
  have h := liftRep3_fwd_mapWord K rep0 φ ext w rep0.alpha
  change FieldK.dot (fwdVec { liftRep3 K rep0 φ ext with alpha := rep0.alpha } (φ.mapWord w)) rep0.omega = _
  rw [h]

theorem liftRep3_mat_pos_a (K : Type) [FieldK K] (rep0 : LinearRep K 3)
    {m : Nat} (φ : OrderIso) (ext : DisjointFreshPairs m φ) (r : Fin (2 * m)) :
    (liftRep3 K rep0 φ ext).mat (.pos (ext.a r)) =
      fun i j =>
        if i.val == j.val then FieldK.one
        else if i.val == 0 && j.val == 2 then FieldK.one
        else FieldK.zero := by
  unfold liftRep3; dsimp only
  have hnot : ¬ (∃ x : SignedLetter, SignedLetter.pos (ext.a r) = φ.mapLetter x) := by
    rintro ⟨x, hx⟩
    cases x with
    | pos e => simp [OrderIso.mapLetter] at hx; exact ext.disj_a_phi r e hx
    | neg e => simp [OrderIso.mapLetter] at hx
  rw [dif_neg hnot, if_pos ⟨r, rfl⟩]

theorem liftRep3_mat_neg_b (K : Type) [FieldK K] (rep0 : LinearRep K 3)
    {m : Nat} (φ : OrderIso) (ext : DisjointFreshPairs m φ) (r : Fin (2 * m)) :
    (liftRep3 K rep0 φ ext).mat (.neg (ext.b r)) =
      fun i j => if i.val == j.val then FieldK.one else FieldK.zero := by
  unfold liftRep3; dsimp only
  have hnot1 : ¬ (∃ x : SignedLetter, SignedLetter.neg (ext.b r) = φ.mapLetter x) := by
    rintro ⟨x, hx⟩
    cases x with
    | pos e => simp [OrderIso.mapLetter] at hx
    | neg e => simp [OrderIso.mapLetter] at hx; exact ext.disj_b_phi r e hx
  have hnot2 : ¬ (∃ r' : Fin (2 * m), SignedLetter.neg (ext.b r) = .pos (ext.a r')) := by
    rintro ⟨r', hr'⟩; cases hr'
  rw [dif_neg hnot1, if_neg hnot2, if_pos ⟨r, rfl⟩]

theorem liftRep3_mat_pos_b (K : Type) [FieldK K] (rep0 : LinearRep K 3)
    {m : Nat} (φ : OrderIso) (ext : DisjointFreshPairs m φ) (r : Fin (2 * m)) :
    (liftRep3 K rep0 φ ext).mat (.pos (ext.b r)) = fun _ _ => FieldK.zero := by
  unfold liftRep3; dsimp only
  have hnot1 : ¬ (∃ x : SignedLetter, SignedLetter.pos (ext.b r) = φ.mapLetter x) := by
    rintro ⟨x, hx⟩
    cases x with
    | pos e => simp [OrderIso.mapLetter] at hx; exact ext.disj_b_phi r e hx
    | neg e => simp [OrderIso.mapLetter] at hx
  have hnot2 : ¬ (∃ r' : Fin (2 * m), SignedLetter.pos (ext.b r) = .pos (ext.a r')) := by
    rintro ⟨r', hr'⟩; injection hr' with hba; exact ext.disj_ab r' r hba.symm
  have hnot3 : ¬ (∃ r' : Fin (2 * m), SignedLetter.pos (ext.b r) = .neg (ext.b r')) := by
    rintro ⟨r', hr'⟩; cases hr'
  rw [dif_neg hnot1, if_neg hnot2, if_neg hnot3]

theorem liftRep3_certifies (K : Type) [FieldK K] (rep0 : LinearRep K 3)
    (hα : rep0.alpha = vec3 FieldK.one FieldK.zero FieldK.zero)
    (hω : rep0.omega = vec3 FieldK.zero FieldK.zero FieldK.one)
    {W0 B0 : Word → Prop} (hcert0 : SignedPromiseCertifies rep0 W0 B0)
    {m : Nat} (φ : OrderIso) (ext : DisjointFreshPairs m φ) :
    SignedPromiseCertifies (liftRep3 K rep0 φ ext) (W_ext W0 φ ext) (B_ext B0 φ ext) := by
  constructor
  · rintro w (⟨w0, hw0, rfl⟩ | ⟨r, rfl⟩)
    · rw [liftRep3_eval_mapWord]; exact hcert0.1 w0 hw0
    · simp only [evalRep, freshPosWord, fwdVec]
      have ha_eq : (liftRep3 K rep0 φ ext).alpha = vec3 FieldK.one FieldK.zero FieldK.zero := hα
      have ho_eq : (liftRep3 K rep0 φ ext).omega = vec3 FieldK.zero FieldK.zero FieldK.one := hω
      rw [ha_eq, ho_eq, liftRep3_mat_pos_a, liftRep3_mat_neg_b]
      have hv1 : FieldK.vecMat (vec3 (FieldK.one : K) FieldK.zero FieldK.zero)
          (fun i j => if i.val == j.val then FieldK.one else if i.val == 0 && j.val == 2 then FieldK.one else FieldK.zero) =
          vec3 FieldK.one FieldK.zero FieldK.one := by
        funext j
        have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
        rcases hj with h0 | h1 | h2
        · have : j = 0 := Fin.ext h0; subst this
          rw [FieldK.vecMat3_eq]; simp [vec3, FieldK.one_mul, FieldK.zero_mul, FieldK.add_zero]
        · have : j = 1 := Fin.ext h1; subst this
          rw [FieldK.vecMat3_eq]; simp [vec3, FieldK.mul_zero, FieldK.zero_mul, FieldK.add_zero]
        · have : j = 2 := Fin.ext h2; subst this
          rw [FieldK.vecMat3_eq]; simp [vec3, FieldK.one_mul, FieldK.zero_mul, FieldK.add_zero]
      have hv2 : FieldK.vecMat (vec3 (FieldK.one : K) FieldK.zero FieldK.one)
          (fun i j => if i.val == j.val then FieldK.one else FieldK.zero) =
          vec3 FieldK.one FieldK.zero FieldK.one := by
        funext j
        have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
        rcases hj with h0 | h1 | h2
        · have : j = 0 := Fin.ext h0; subst this
          rw [FieldK.vecMat3_eq]; simp [vec3, FieldK.one_mul, FieldK.mul_zero, FieldK.add_zero]
        · have : j = 1 := Fin.ext h1; subst this
          rw [FieldK.vecMat3_eq]; simp [vec3, FieldK.mul_zero, FieldK.zero_mul, FieldK.add_zero]
        · have : j = 2 := Fin.ext h2; subst this
          rw [FieldK.vecMat3_eq]; simp [vec3, FieldK.one_mul, FieldK.mul_zero, FieldK.zero_add]
      rw [hv1, hv2, FieldK.dot3_eq]
      simp only [vec3, FieldK.mul_zero, FieldK.zero_add, FieldK.mul_one]
      exact FieldK.zero_ne_one.symm
  · rintro w (⟨b0, hb0, rfl⟩ | ⟨r, rfl⟩)
    · rw [liftRep3_eval_mapWord]; exact hcert0.2 b0 hb0
    · simp only [evalRep, freshNegWord, fwdVec]
      rw [liftRep3_mat_pos_b, FieldK.dot3_eq]
      have hz : FieldK.vecMat (liftRep3 K rep0 φ ext).alpha (fun _ _ => (FieldK.zero : K)) =
          vec3 FieldK.zero FieldK.zero FieldK.zero := by
        funext j
        rw [FieldK.vecMat3_eq]
        simp only [FieldK.mul_zero, FieldK.add_zero]
        have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
        rcases hj with h0 | h1 | h2
        · have : j = 0 := Fin.ext h0; subst this; rfl
        · have : j = 1 := Fin.ext h1; subst this; rfl
        · have : j = 2 := Fin.ext h2; subst this; rfl
      have hz2 : FieldK.vecMat (vec3 (FieldK.zero : K) FieldK.zero FieldK.zero)
          ((liftRep3 K rep0 φ ext).mat (.neg (ext.a r))) =
          vec3 FieldK.zero FieldK.zero FieldK.zero := by
        funext j
        rw [FieldK.vecMat3_eq]
        simp only [vec3, FieldK.zero_mul, FieldK.add_zero]
        have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
        rcases hj with h0 | h1 | h2
        · have : j = 0 := Fin.ext h0; subst this; rfl
        · have : j = 1 := Fin.ext h1; subst this; rfl
        · have : j = 2 := Fin.ext h2; subst this; rfl
      rw [hz, hz2]
      simp only [vec3, FieldK.zero_mul, FieldK.add_zero]

-- 4E. UNIVERSAL `∀ m : Nat` PARAMETRIC GLOBAL UNFILTERED SEPARATION THEOREMS!

/-- `[机证]` PILLAR 2B (SIDE A) — UNIVERSAL `∀ m : Nat` INFINITE PARAMETRIC GLOBAL UNFILTERED
    EXACT `r_K = 3 < 4 = r_+ = r_NFA` SEPARATION OVER EVERY `[OrderedFieldK K]`!
    For EVERY `m : Nat`, EVERY order-isomorphism `φ`, and EVERY disjoint `+2m` active fresh-pair
    extension `ext` (including the exact FIFO `RationalNet` traces of `utParamSideA m = utTuple utNestLK4D5E1 utMC2 m`):
      * `utParamSideA m` is closed with strictly growing AST size `42 + 13 * m`,
      * `W_ext` preserves exact involution symmetry and `100%` `P_d`-soundness,
      * `W_ext` strictly grows by `+2 * m` pairwise-distinct fresh active words disjoint from `φ(W_Full1464)`,
      * `r_K = 3` (exact), `r_+ = 4` (exact), `r_NFA = 4` (exact)! -/
theorem theorem_parametric_all_m_SideA_exact_3_vs_4 (m : Nat) (φ : OrderIso)
    (ext : DisjointFreshPairs m φ) (K : Type) [OrderedFieldK K] :
    (utParamSideA m).isClosed 0 = true ∧
    (utParamSideA m).astSize = 42 + 13 * m ∧
    (∀ w, B_ext B_Full1464 φ ext w ↔ W_ext W_Full1464 φ ext (invWord w)) ∧
    (∀ w, W_ext W_Full1464 φ ext w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_ext B_Full1464 φ ext w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r₁ r₂ : Fin (2 * m), freshPosWord ext r₁ = freshPosWord ext r₂ → r₁ = r₂) ∧
    (∀ (r : Fin (2 * m)) (w0 : Word), freshPosWord ext r ≠ φ.mapWord w0) ∧
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep (W_ext W_Full1464 φ ext) (B_ext B_Full1464 φ ext)) ∧
    SignedPromiseCertifies (liftRep3 K (full1464Rep3 K) φ ext) (W_ext W_Full1464 φ ext) (B_ext B_Full1464 φ ext) ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn (W_ext W_Full1464 φ ext) (B_ext B_Full1464 φ ext)) ∧
    NonNegPromiseCertifies (nfaToNonNeg K (liftNFA4 full1464NFA4 φ ext)) (W_ext W_Full1464 φ ext) (B_ext B_Full1464 φ ext) ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A (W_ext W_Full1464 φ ext) (B_ext B_Full1464 φ ext)) ∧
    NFAPromiseCertifies (liftNFA4 full1464NFA4 φ ext) (W_ext W_Full1464 φ ext) (B_ext B_Full1464 φ ext) := by
  have hb := theorem_Full1464_exact_rK_3_vs_rplus_rNFA_4 K
  have hpd := W_ext_pd_sound hb.2.2.1 hb.2.2.2.1 φ ext
  have hnfa := liftNFA4_certifies full1464NFA4 rfl (Or.inl rfl) hb.2.2.2.2.2.2.2.2.2 φ ext
  have hnn := theorem_nfa_compiles_to_nonneg K (liftNFA4 full1464NFA4 φ ext) (W_ext W_Full1464 φ ext) (B_ext B_Full1464 φ ext) hnfa
  have hrep := liftRep3_certifies K (full1464Rep3 K) rfl rfl hb.2.2.2.2.2.1 φ ext
  refine ⟨utParamSideA_isClosed m, utParamSideA_astSize m,
    W_ext_inv_iff hb.2.1 φ ext, hpd.1, hpd.2,
    fun _ _ h => freshPosWord_inj ext h, freshPosWord_disj_mapWord ext,
    fun r hr rep hc => hb.2.2.2.2.1 r hr (restrictRep rep φ) (restrictRep_certifies rep φ ext hc),
    hrep,
    fun r hr nn hc => hb.2.2.2.2.2.2.1 r hr (restrictNonNeg nn φ) (restrictNonNeg_certifies nn φ ext hc),
    hnn,
    fun r hr A hc => hb.2.2.2.2.2.2.2.2.1 r hr (restrictNFA A φ) (restrictNFA_certifies A φ ext hc),
    hnfa⟩

/-- `[机证]` PILLAR 2B (SIDE B — ARBITRARY FIELD): FOR ALL `m : Nat`, EVERY `[FieldK K]`
    satisfies `4 <= r_K` on the `utParamSideB m` parametric extension! -/
theorem theorem_parametric_all_m_SideB_rK_ge_4_every_field (m : Nat) (φ : OrderIso)
    (ext : DisjointFreshPairs m φ) (K : Type) [FieldK K] :
    (utParamSideB m).isClosed 0 = true ∧
    (utParamSideB m).astSize = 42 + 13 * m ∧
    (∀ w, B_ext B_E2_Full1681 φ ext w ↔ W_ext W_E2_Full1681 φ ext (invWord w)) ∧
    (∀ w, W_ext W_E2_Full1681 φ ext w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_ext B_E2_Full1681 φ ext w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep (W_ext W_E2_Full1681 φ ext) (B_ext B_E2_Full1681 φ ext)) := by
  have hb := theorem_E2_Full1681_rK_ge_4_every_field K
  have hpd := W_ext_pd_sound hb.2.2.1 hb.2.2.2.1 φ ext
  exact ⟨utParamSideB_isClosed m, utParamSideB_astSize m,
    W_ext_inv_iff hb.2.1 φ ext, hpd.1, hpd.2,
    fun r hr rep hc => hb.2.2.2.2 r hr (restrictRep rep φ) (restrictRep_certifies rep φ ext hc)⟩

/-- `[机证]` PILLAR 2B (SIDE B) — UNIVERSAL `∀ m : Nat` INFINITE PARAMETRIC GLOBAL UNFILTERED
    EXACT `ω = 3 < 4 = r_K = r_+ = r_NFA` CLOSURE OVER EVERY `[OrderedFieldK K]`! -/
theorem theorem_parametric_all_m_SideB_exact_4 (m : Nat) (φ : OrderIso)
    (ext : DisjointFreshPairs m φ) (K : Type) [OrderedFieldK K] :
    (utParamSideB m).isClosed 0 = true ∧
    (utParamSideB m).astSize = 42 + 13 * m ∧
    (∀ w, B_ext B_E2_Full1681 φ ext w ↔ W_ext W_E2_Full1681 φ ext (invWord w)) ∧
    (∀ w, W_ext W_E2_Full1681 φ ext w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_ext B_E2_Full1681 φ ext w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r₁ r₂ : Fin (2 * m), freshPosWord ext r₁ = freshPosWord ext r₂ → r₁ = r₂) ∧
    (∀ (r : Fin (2 * m)) (w0 : Word), freshPosWord ext r ≠ φ.mapWord w0) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep (W_ext W_E2_Full1681 φ ext) (B_ext B_E2_Full1681 φ ext)) ∧
    SignedPromiseCertifies (nfaToNonNeg K (liftNFA4 e2Full1681NFA4 φ ext)).rep (W_ext W_E2_Full1681 φ ext) (B_ext B_E2_Full1681 φ ext) ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn (W_ext W_E2_Full1681 φ ext) (B_ext B_E2_Full1681 φ ext)) ∧
    NonNegPromiseCertifies (nfaToNonNeg K (liftNFA4 e2Full1681NFA4 φ ext)) (W_ext W_E2_Full1681 φ ext) (B_ext B_E2_Full1681 φ ext) ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A (W_ext W_E2_Full1681 φ ext) (B_ext B_E2_Full1681 φ ext)) ∧
    NFAPromiseCertifies (liftNFA4 e2Full1681NFA4 φ ext) (W_ext W_E2_Full1681 φ ext) (B_ext B_E2_Full1681 φ ext) := by
  have hb := theorem_E2_Full1681_exact_rK_rplus_rNFA_4 K
  have hpd := W_ext_pd_sound hb.2.2.1 hb.2.2.2.1 φ ext
  have hnfa := liftNFA4_certifies e2Full1681NFA4 rfl (Or.inl rfl) hb.2.2.2.2.2.2.2.2.2 φ ext
  have hnn := theorem_nfa_compiles_to_nonneg K (liftNFA4 e2Full1681NFA4 φ ext) (W_ext W_E2_Full1681 φ ext) (B_ext B_E2_Full1681 φ ext) hnfa
  refine ⟨utParamSideB_isClosed m, utParamSideB_astSize m,
    W_ext_inv_iff hb.2.1 φ ext, hpd.1, hpd.2,
    fun _ _ h => freshPosWord_inj ext h, freshPosWord_disj_mapWord ext,
    fun r hr rep hc => hb.2.2.2.2.1 r hr (restrictRep rep φ) (restrictRep_certifies rep φ ext hc),
    hnn,
    fun r hr nn hc => hb.2.2.2.2.2.2.1 r hr (restrictNonNeg nn φ) (restrictNonNeg_certifies nn φ ext hc),
    hnn,
    fun r hr A hc => hb.2.2.2.2.2.2.2.2.1 r hr (restrictNFA A φ) (restrictNFA_certifies A φ ext hc),
    hnfa⟩

-- 4F. Constructive Non-Vacuous Canonical Witness `(shiftIso m, canonicalExt m)` FOR EVERY `m : Nat`!
def shiftIso (m : Nat) : OrderIso where
  f := fun n => match n with | 0 => 0 | k + 1 => k + 1 + 4 * m
  map_zero := rfl
  strictMono := by
    intro a b hab
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ kb => dsimp only; omega
    | succ ka =>
      cases b with
      | zero => omega
      | succ kb => dsimp only; omega

def canonicalExt (m : Nat) : DisjointFreshPairs m (shiftIso m) where
  a := fun r => 2 * r.val + 1
  b := fun r => 2 * r.val + 2
  a_ge_one := fun _ => by omega
  a_lt_b := fun _ => by omega
  disj_a_phi := fun r x => by
    have hr := r.isLt
    cases x with
    | zero => dsimp only [shiftIso]; omega
    | succ k => dsimp only [shiftIso]; omega
  disj_b_phi := fun r x => by
    have hr := r.isLt
    cases x with
    | zero => dsimp only [shiftIso]; omega
    | succ k => dsimp only [shiftIso]; omega
  disj_ab := fun r₁ r₂ => by omega
  a_inj := fun r₁ r₂ h => Fin.ext (by omega)
  b_inj := fun r₁ r₂ h => Fin.ext (by omega)

/-- `[机证]` CONSTRUCTIVE NON-VACUOUS `∀ m : Nat` COROLLARY (BOTH SIDES SIMULTANEOUSLY):
    Explicitly instantiates BOTH `utParamSideA m` (exact `r_K = 3 < 4 = r_+ = r_NFA`) AND
    `utParamSideB m` (exact `4 = r_K = r_+ = r_NFA`) for EVERY `m : Nat` via `(shiftIso m, canonicalExt m)`! -/
theorem theorem_parametric_all_m_canonical_both_sides (m : Nat) (K : Type) [OrderedFieldK K] :
    ((utParamSideA m).isClosed 0 = true ∧ (utParamSideA m).astSize = 42 + 13 * m ∧
      (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep (W_ext W_Full1464 (shiftIso m) (canonicalExt m)) (B_ext B_Full1464 (shiftIso m) (canonicalExt m))) ∧
      SignedPromiseCertifies (liftRep3 K (full1464Rep3 K) (shiftIso m) (canonicalExt m)) (W_ext W_Full1464 (shiftIso m) (canonicalExt m)) (B_ext B_Full1464 (shiftIso m) (canonicalExt m)) ∧
      (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn (W_ext W_Full1464 (shiftIso m) (canonicalExt m)) (B_ext B_Full1464 (shiftIso m) (canonicalExt m))) ∧
      NonNegPromiseCertifies (nfaToNonNeg K (liftNFA4 full1464NFA4 (shiftIso m) (canonicalExt m))) (W_ext W_Full1464 (shiftIso m) (canonicalExt m)) (B_ext B_Full1464 (shiftIso m) (canonicalExt m))) ∧
    ((utParamSideB m).isClosed 0 = true ∧ (utParamSideB m).astSize = 42 + 13 * m ∧
      (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep (W_ext W_E2_Full1681 (shiftIso m) (canonicalExt m)) (B_ext B_E2_Full1681 (shiftIso m) (canonicalExt m))) ∧
      SignedPromiseCertifies (nfaToNonNeg K (liftNFA4 e2Full1681NFA4 (shiftIso m) (canonicalExt m))).rep (W_ext W_E2_Full1681 (shiftIso m) (canonicalExt m)) (B_ext B_E2_Full1681 (shiftIso m) (canonicalExt m)) ∧
      (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn (W_ext W_E2_Full1681 (shiftIso m) (canonicalExt m)) (B_ext B_E2_Full1681 (shiftIso m) (canonicalExt m))) ∧
      NonNegPromiseCertifies (nfaToNonNeg K (liftNFA4 e2Full1681NFA4 (shiftIso m) (canonicalExt m))) (W_ext W_E2_Full1681 (shiftIso m) (canonicalExt m)) (B_ext B_E2_Full1681 (shiftIso m) (canonicalExt m))) := by
  have hA := theorem_parametric_all_m_SideA_exact_3_vs_4 m (shiftIso m) (canonicalExt m) K
  have hB := theorem_parametric_all_m_SideB_exact_4 m (shiftIso m) (canonicalExt m) K
  exact ⟨⟨hA.1, hA.2.1, hA.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.1⟩,
         ⟨hB.1, hB.2.1, hB.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.1⟩⟩


-- ============================================================================
-- SECTION 5: UNIFIED TRACK 55E MASTER THEOREM OVER EVERY `[OrderedFieldK K]`
-- ============================================================================

theorem track55e_master (K : Type) [OrderedFieldK K] :
    -- Pillar 1: Exact tight `ω = 3 < 4 = r_K = r_+ = r_NFA` on ENTIRE UNFILTERED `E2_Full_1681` (`950` words)
    ((∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_E2_Full1681 B_E2_Full1681) ∧
     SignedPromiseCertifies (nfaToNonNeg K e2Full1681NFA4).rep W_E2_Full1681 B_E2_Full1681 ∧
     NFAPromiseCertifies e2Full1681NFA4 W_E2_Full1681 B_E2_Full1681) ∧
    -- Pillar 2A: 2nd & 3rd independent Side B exact `4 = r_K = r_+ = r_NFA` closures (`982`w & `1,034`w) + Side A `Full_1464` (`998`w)
    ((∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_CplXL5N4E2 B_CplXL5N4E2) ∧
     NFAPromiseCertifies CplXL5N4E2NFA4 W_CplXL5N4E2 B_CplXL5N4E2) ∧
    ((∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_CplL5R2N4E2 B_CplL5R2N4E2) ∧
     NFAPromiseCertifies CplL5R2N4E2NFA4 W_CplL5R2N4E2 B_CplL5R2N4E2) ∧
    (SignedPromiseCertifies (full1464Rep3 K) W_Full1464 B_Full1464 ∧
     (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_Full1464 B_Full1464) ∧
     NFAPromiseCertifies full1464NFA4 W_Full1464 B_Full1464) ∧
    -- All 4 new atlas UTLC terms closed
    (utCplXL5N4E2.isClosed 0 = true ∧ utCplL5R2N4E2.isClosed 0 = true ∧
     utNestLK4D6E1.isClosed 0 = true ∧ utCplH7jK1N4E1.isClosed 0 = true) ∧
    -- Pillar 2B: Universal `∀ m : Nat` infinite parametric separation on BOTH Side A (`3 < 4`) AND Side B (`4 = 4`)!
    (∀ m : Nat,
      (utParamSideA m).isClosed 0 = true ∧ (utParamSideA m).astSize = 42 + 13 * m ∧
      (utParamSideB m).isClosed 0 = true ∧ (utParamSideB m).astSize = 42 + 13 * m ∧
      (∀ (φ : OrderIso) (ext : DisjointFreshPairs m φ),
        (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep (W_ext W_Full1464 φ ext) (B_ext B_Full1464 φ ext)) ∧
        SignedPromiseCertifies (liftRep3 K (full1464Rep3 K) φ ext) (W_ext W_Full1464 φ ext) (B_ext B_Full1464 φ ext) ∧
        (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn (W_ext W_Full1464 φ ext) (B_ext B_Full1464 φ ext)) ∧
        NFAPromiseCertifies (liftNFA4 full1464NFA4 φ ext) (W_ext W_Full1464 φ ext) (B_ext B_Full1464 φ ext) ∧
        (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep (W_ext W_E2_Full1681 φ ext) (B_ext B_E2_Full1681 φ ext)) ∧
        SignedPromiseCertifies (nfaToNonNeg K (liftNFA4 e2Full1681NFA4 φ ext)).rep (W_ext W_E2_Full1681 φ ext) (B_ext B_E2_Full1681 φ ext) ∧
        NFAPromiseCertifies (liftNFA4 e2Full1681NFA4 φ ext) (W_ext W_E2_Full1681 φ ext) (B_ext B_E2_Full1681 φ ext))) := by
  have h1 := theorem_E2_Full1681_exact_rK_rplus_rNFA_4 K
  have h2 := theorem_CplXL5N4E2_exact_rK_rplus_rNFA_4 K
  have h3 := theorem_CplL5R2N4E2_exact_rK_rplus_rNFA_4 K
  have h4 := theorem_Full1464_exact_rK_3_vs_rplus_rNFA_4 K
  refine ⟨⟨h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2⟩,
          ⟨h2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2⟩,
          ⟨h3.2.2.2.2.1, h3.2.2.2.2.2.2.2.2.2⟩,
          ⟨h4.2.2.2.2.2.1, h4.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.2⟩,
          ⟨utCplXL5N4E2_isClosed, utCplL5R2N4E2_isClosed, utNestLK4D6E1_isClosed, utCplH7jK1N4E1_isClosed⟩,
          ?_⟩
  intro m
  refine ⟨utParamSideA_isClosed m, utParamSideA_astSize m, utParamSideB_isClosed m, utParamSideB_astSize m, ?_⟩
  intro φ ext
  have hA := theorem_parametric_all_m_SideA_exact_3_vs_4 m φ ext K
  have hB := theorem_parametric_all_m_SideB_exact_4 m φ ext K
  exact ⟨hA.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2,
         hB.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.2⟩

end Track55E
