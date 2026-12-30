/-!
# Sprint 71L1 Pillar 2 (38th Atlas Family -- NEW All-Time `3,774`w Record & SMASHING `65,000+` Words (`66,430` Total!)):
# `Cpl_R5L7_zc6e4(8973)` (`48`c / `56` AST, `3,774` Unfiltered Words)
# Exact Side-B Closure `omega = 3 < 4 = r_K = r_+ = r_NFA` Over Every `[OrderedFieldK K]` -- Pure-Kernel Constructive Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  100% constructive foundations (strictly `[propext, Quot.sound]` only!).
* **MAXIMAL `K_4`-FREE COUPLED-LEFT-QUINTIC ACTIVE-`e4` SIDE-B CLOSURE**:
  `utCplR5L7Zc6E4 = (lam x. (R_5 x)(L_7 x)) zc6_e4` (`48`c / `56` AST, zero Church numerals!) activates
  `EmThreeFactorObsSchema 4` (`1^5`, `mid = [1, 1, 1, 1, 1, 79, -70]`) at step `8,973` (`1,887` pos + `1,887` neg
  = `3,774` unfiltered words, strictly `K_4`-free `omega = 3`, setting a new all-time single-family record and lifting
  the cumulative Pure-Kernel Atlas to `38 / 38` families & `66,430 > 65,000` unfiltered words!).
* Verified via pure-kernel compressed Radix Prefix Trie (`WordTrie`, `16` chunks) + zero-check signed-pair
  `T2048` NFA4 engine (`130` custom matrices, `init = 1, acc = 3`, `1,300` full, `1,188` zero, `±1 = I_4`).
-/

namespace Track71L1Atlas38SideB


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
  | zero => exact False.elim (by omega)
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
          | zero => exact False.elim (by omega)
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
          | zero => exact False.elim (by omega)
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
  | zero => exact False.elim (by omega)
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
          · exact False.elim (by omega)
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
-- SECTION 2: CONSTRUCTIVE ARBITRARY-FIELD LINEAR ALGEBRA, NONNEG REPS & NFAs
--   (100% CONSTRUCTIVE: ZERO choice PRINCIPLES, ZERO noncomputable DEFS!)
-- ============================================================================

theorem fin_forall_dn : ∀ {n : Nat} {P : Fin n → Prop},
    (∀ i : Fin n, ¬¬ P i) → ¬¬ (∀ i : Fin n, P i)
  | 0, _, _ => fun h => h (fun i => False.elim (Nat.not_lt_zero _ i.isLt))
  | n + 1, P, hdn => fun hno =>
      hdn ⟨0, Nat.zero_lt_succ n⟩ fun h0 =>
      fin_forall_dn (P := fun i => P i.succ) (fun i => hdn i.succ) fun hrest =>
      hno fun ⟨v, hv⟩ => match v, hv with
        | 0, _ => h0
        | k + 1, hk => hrest ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem fin3_lt_cases {P : Fin 3 → Fin 3 → Prop}
    (h01 : P ⟨0, by decide⟩ ⟨1, by decide⟩)
    (h02 : P ⟨0, by decide⟩ ⟨2, by decide⟩)
    (h12 : P ⟨1, by decide⟩ ⟨2, by decide⟩) :
    ∀ i j : Fin 3, i.val < j.val → P i j
  | ⟨0, _⟩, ⟨1, _⟩, _ => h01
  | ⟨0, _⟩, ⟨2, _⟩, _ => h02
  | ⟨1, _⟩, ⟨2, _⟩, _ => h12
  | ⟨0, _⟩, ⟨0, _⟩, h => False.elim (Nat.lt_irrefl 0 h)
  | ⟨1, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_lt_zero 1 h)
  | ⟨1, _⟩, ⟨1, _⟩, h => False.elim (Nat.lt_irrefl 1 h)
  | ⟨2, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_lt_zero 2 h)
  | ⟨2, _⟩, ⟨1, _⟩, h => False.elim (Nat.not_lt_zero 1 (Nat.lt_of_succ_lt_succ h))
  | ⟨2, _⟩, ⟨2, _⟩, h => False.elim (Nat.lt_irrefl 2 h)
  | ⟨_ + 3, hi⟩, _, _ => False.elim (by omega)
  | _, ⟨_ + 3, hj⟩, _ => False.elim (by omega)

theorem fin_exists_choice : ∀ {n : Nat} {α : Type} {P : Fin n → α → Prop},
    (∀ i : Fin n, ∃ a : α, P i a) → ∃ f : Fin n → α, ∀ i : Fin n, P i (f i)
  | 0, _, _, _ =>
      ⟨fun i => False.elim (Nat.not_lt_zero _ i.isLt), fun i => False.elim (Nat.not_lt_zero _ i.isLt)⟩
  | n + 1, _, P, h => by
      rcases h ⟨0, Nat.zero_lt_succ n⟩ with ⟨a0, ha0⟩
      rcases fin_exists_choice (P := fun i => P i.succ) (fun i => h i.succ) with ⟨f, hf⟩
      refine ⟨fun ⟨v, hv⟩ => match v, hv with
        | 0, _ => a0
        | k + 1, hk => f ⟨k, Nat.lt_of_succ_lt_succ hk⟩, ?_⟩
      intro ⟨v, hv⟩
      cases v with
      | zero => exact ha0
      | succ k => exact hf ⟨k, Nat.lt_of_succ_lt_succ hv⟩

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
        exact Fin.ext (congrArg (@Fin.val (m + 1)) hEq)
      exact Nat.succ_le_succ (fin_inj_le g hginj)

theorem fin_inj_surj : ∀ {r : Nat} (f : Fin r → Fin r), (∀ i j, f i = f j → i = j) →
    ∀ y : Fin r, ∃ x : Fin r, f x = y
  | 0, _, _, y => False.elim (Nat.not_lt_zero _ y.isLt)
  | r + 1, f, hinj, y => by
      let p : Fin (r + 1) := f ⟨r, Nat.lt_succ_self r⟩
      by_cases hyp : y.val = p.val
      · exact ⟨⟨r, Nat.lt_succ_self r⟩, (Fin.ext hyp).symm⟩
      · let g (i : Fin r) : Fin r :=
          let yi := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          if hy : yi.val < p.val then ⟨yi.val, by omega⟩ else ⟨yi.val - 1, by
            have hne : yi.val ≠ p.val := fun h => by
              have := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨r, Nat.lt_succ_self r⟩ (Fin.ext h)
              have : i.val = r := congrArg Fin.val this; omega
            omega⟩
        have hginj : ∀ i j : Fin r, g i = g j → i = j := by
          intro i j hij
          let yi := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          let yj := f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
          have hnei : yi.val ≠ p.val := fun h => by
            have := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨r, Nat.lt_succ_self r⟩ (Fin.ext h)
            have : i.val = r := congrArg Fin.val this; omega
          have hnej : yj.val ≠ p.val := fun h => by
            have := hinj ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ⟨r, Nat.lt_succ_self r⟩ (Fin.ext h)
            have : j.val = r := congrArg Fin.val this; omega
          have hval : (g i).val = (g j).val := congrArg Fin.val hij
          have hy_eq : yi = yj := by
            apply Fin.ext
            dsimp only [g] at hval
            by_cases h1 : yi.val < p.val <;> by_cases h2 : yj.val < p.val <;> simp [yi, yj, h1, h2] at hval <;> omega
          have hEq := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hy_eq
          exact Fin.ext (congrArg (@Fin.val (r + 1)) hEq)
        let y' : Fin r := if hy : y.val < p.val then ⟨y.val, by omega⟩ else ⟨y.val - 1, by omega⟩
        rcases fin_inj_surj g hginj y' with ⟨x, hx⟩
        refine ⟨⟨x.val, Nat.lt_succ_of_lt x.isLt⟩, ?_⟩
        let yx := f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
        have hnex : yx.val ≠ p.val := fun h => by
          have := hinj ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ⟨r, Nat.lt_succ_self r⟩ (Fin.ext h)
          have : x.val = r := congrArg Fin.val this; omega
        have hval : (g x).val = y'.val := congrArg Fin.val hx
        apply Fin.ext
        change yx.val = y.val
        dsimp only [g, y'] at hval
        by_cases h1 : yx.val < p.val <;> by_cases h2 : y.val < p.val <;> simp [yx, h1, h2] at hval <;> omega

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

theorem mul_ne_zero {a b : K} (ha : a ≠ zero) (hb : b ≠ zero) : mul a b ≠ zero := by
  intro h
  have h2 := congrArg (mul (inv a)) h
  rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h2
  exact hb h2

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
      have h0 : skipFin ⟨q + 1, hq⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by simp [skipFin]
      have hsucc : ∀ k : Fin r, skipFin ⟨q + 1, hq⟩ k.succ = (skipFin p' k).succ := by
        intro k
        by_cases hk : k.val < q
        · have hk1 : k.val + 1 < q + 1 := by omega
          apply Fin.ext; simp [skipFin, p', Fin.succ, hk, hk1]
        · have hk1 : ¬ (k.val + 1 < q + 1) := by omega
          apply Fin.ext; simp [skipFin, p', Fin.succ, hk, hk1]
      rw [h0, sumFin_ext r _ _ (fun k => congrArg f (hsucc k))]
      have hp_eq : p'.succ = ⟨q + 1, hq⟩ := Fin.ext rfl
      rw [hp_eq, ← add_assoc, add_comm (f ⟨0, _⟩) (f ⟨q + 1, hq⟩), add_assoc]

theorem not_not_exists_nz_of_sumFin_ne_zero : ∀ {r : Nat} (f : Fin r → K),
    sumFin r f ≠ zero → ¬¬ ∃ p : Fin r, f p ≠ zero
  | 0, _, h => False.elim (h rfl)
  | r + 1, f, h => fun hno =>
      have h0_nn : ¬¬ (f ⟨0, Nat.zero_lt_succ r⟩ = zero) :=
        fun hne => hno ⟨⟨0, Nat.zero_lt_succ r⟩, hne⟩
      have hrest_nn : ¬¬ (sumFin r (fun i => f i.succ) = zero) :=
        fun hne => not_not_exists_nz_of_sumFin_ne_zero (fun i => f i.succ) hne
          (fun ⟨p, hp⟩ => hno ⟨p.succ, hp⟩)
      h0_nn fun h0 => hrest_nn fun hrest =>
        h (by change add (f ⟨0, Nat.zero_lt_succ r⟩) (sumFin r (fun i => f i.succ)) = zero
              rw [h0, hrest, zero_add])

theorem triangular_mxm_dim_ge : ∀ (r m : Nat) (x y : Fin m → Fin r → K),
    (∀ i : Fin m, dot (x i) (y i) ≠ zero) →
    (∀ i j : Fin m, i.val < j.val → dot (x i) (y j) = zero) →
    m ≤ r
  | 0, 0, _, _, _, _ => Nat.le_refl 0
  | 0, m + 1, x, y, hdiag, _ => False.elim (hdiag ⟨0, Nat.zero_lt_succ m⟩ rfl)
  | r + 1, 0, _, _, _, _ => Nat.zero_le (r + 1)
  | r + 1, m + 1, x, y, hdiag, hupper => by
      by_cases hle : m + 1 ≤ r + 1
      · exact hle
      · exfalso
        let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
        have hlast_nz : dot (x last) (y last) ≠ zero := hdiag last
        exact not_not_exists_nz_of_sumFin_ne_zero _ hlast_nz fun ⟨p, hp_prod⟩ => by
          have hyp_nz : y last p ≠ zero := fun hy0 => hp_prod (by rw [hy0, mul_zero])
          let invYp : K := inv (y last p)
          let emb (i : Fin m) : Fin (m + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          let x' (i : Fin m) (k : Fin r) : K := x (emb i) (skipFin p k)
          let y' (j : Fin m) (k : Fin r) : K :=
            add (y (emb j) (skipFin p k))
              (neg (mul (mul (y (emb j) p) invYp) (y last (skipFin p k))))
          have hdot_eq : ∀ i j : Fin m, dot (x' i) (y' j) = dot (x (emb i)) (y (emb j)) := by
            intro i j
            have hzero_last : dot (x (emb i)) (y last) = zero := hupper (emb i) last i.isLt
            unfold dot at hzero_last
            rw [sumFin_split_pivot p] at hzero_last
            let Si : K := sumFin r (fun k => mul (x (emb i) (skipFin p k)) (y last (skipFin p k)))
            have hSi : Si = neg (mul (x (emb i) p) (y last p)) := by
              have h1 : add Si (mul (x (emb i) p) (y last p)) = zero := by rw [add_comm]; exact hzero_last
              exact eq_neg_of_add_eq_zero h1
            let c : K := mul (y (emb j) p) invYp
            have hterm : ∀ k : Fin r,
                mul (x' i k) (y' j k) =
                add (mul (x (emb i) (skipFin p k)) (y (emb j) (skipFin p k)))
                  (mul (neg c) (mul (x (emb i) (skipFin p k)) (y last (skipFin p k)))) := by
              intro k
              dsimp only [x', y', c]
              rw [left_distrib, mul_neg, neg_mul]; congr 1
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
          exact hle (Nat.succ_le_succ hih)

def stdBasis {r : Nat} (p : Fin r) : Fin r → K :=
  fun k => if k.val = p.val then one else zero

theorem skipFin_val_ne {r : Nat} (p : Fin (r + 1)) (k : Fin r) :
    (skipFin p k).val ≠ p.val := by
  unfold skipFin
  by_cases h : k.val < p.val <;> simp [h] <;> omega

theorem dot_stdBasis : ∀ {r : Nat} (p : Fin r) (z : Fin r → K),
    dot (stdBasis p) z = z p
  | 0, p, _ => False.elim (Nat.not_lt_zero _ p.isLt)
  | r + 1, p, z => by
      unfold dot
      rw [sumFin_split_pivot p]
      have hp : mul (stdBasis p p) (z p) = z p := by
        unfold stdBasis; simp only [ite_true, one_mul]
      have hrest : sumFin r (fun k => mul (stdBasis p (skipFin p k)) (z (skipFin p k))) = zero := by
        have hzero : ∀ k : Fin r, mul (stdBasis p (skipFin p k)) (z (skipFin p k)) = zero := by
          intro k
          have hne : (skipFin p k).val ≠ p.val := skipFin_val_ne p k
          unfold stdBasis; rw [if_neg hne, zero_mul]
        rw [sumFin_ext r _ _ hzero, sumFin_zero]
      rw [hp, hrest, add_zero]

theorem dot_eq_zero_of_right_zero {r : Nat} (x z : Fin r → K)
    (hz : ∀ p : Fin r, z p = zero) : dot x z = zero := by
  unfold dot
  rw [sumFin_ext r _ (fun _ => zero) (fun p => by rw [hz p, mul_zero]), sumFin_zero]

theorem triangular_right_annihilator_dn {r : Nat}
    (x y : Fin r → Fin r → K) (z : Fin r → K)
    (hdiag : ∀ i : Fin r, dot (x i) (y i) ≠ zero)
    (hupper : ∀ i j : Fin r, i.val < j.val → dot (x i) (y j) = zero)
    (hann : ∀ i : Fin r, dot (x i) z = zero) :
    ¬¬ (∀ p : Fin r, z p = zero) := by
  apply fin_forall_dn
  intro p hzp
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

theorem intCast_zero : intCast K (Int.ofNat 0) = FieldK.zero := rfl
theorem intCast_one : intCast K (Int.ofNat 1) = FieldK.one := FieldK.zero_add FieldK.one

theorem intCast_add_nat (a : Int) (n : Nat) :
    intCast K (Int.add a (Int.ofNat n)) = FieldK.add (intCast K a) (natCast K n) := by
  induction n with
  | zero =>
    have h0 : Int.add a (Int.ofNat 0) = a := Int.add_zero a
    rw [h0]; exact (FieldK.add_zero _).symm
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
    rw [h0]; exact (FieldK.mul_zero _).symm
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

structure DecidableNFA (r : Nat) where
  initB : Fin r → Bool
  acceptB : Fin r → Bool
  transB : Fin r → SignedLetter → Fin r → Bool

def DecidableNFA.toNFA {r : Nat} (D : DecidableNFA r) : PromiseSafeNFA r where
  init := fun q => D.initB q = true
  accept := fun q => D.acceptB q = true
  trans := fun q1 a q2 => D.transB q1 a q2 = true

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

def decNfaToNonNeg (K : Type) [OrderedFieldK K] {r : Nat} (D : DecidableNFA r) :
    NonNegLinearRep K r where
  rep := {
    alpha := fun q => if D.initB q then FieldK.one else FieldK.zero
    mat := fun a q1 q2 => if D.transB q1 a q2 then FieldK.one else FieldK.zero
    omega := fun q => if D.acceptB q then FieldK.one else FieldK.zero
  }
  alpha_nonneg := fun q => by cases h : D.initB q <;> simp [h, OrderedFieldK.zero_le_one, OrderedFieldK.le_refl]
  mat_nonneg := fun a q1 q2 => by cases h : D.transB q1 a q2 <;> simp [h, OrderedFieldK.zero_le_one, OrderedFieldK.le_refl]
  omega_nonneg := fun q => by cases h : D.acceptB q <;> simp [h, OrderedFieldK.zero_le_one, OrderedFieldK.le_refl]

theorem theorem_decNfa_compiles_to_nonneg (K : Type) [OrderedFieldK K] {r : Nat}
    (D : DecidableNFA r) (W_pos B_neg : Word → Prop)
    (hcert : NFAPromiseCertifies D.toNFA W_pos B_neg) :
    NonNegPromiseCertifies (decNfaToNonNeg K D) W_pos B_neg := by
  let nn := decNfaToNonNeg K D
  have hbwd_nz : ∀ (w : Word) (q : Fin r),
      (∃ qf, nfaRun D.toNFA q w qf ∧ D.acceptB qf = true) →
      bwdVec nn.rep w q ≠ FieldK.zero := by
    intro w
    induction w with
    | nil =>
      rintro q ⟨qf, rfl, hacc⟩
      change (if D.acceptB q then (FieldK.one : K) else FieldK.zero) ≠ FieldK.zero
      rw [hacc]; simp only [ite_true]; exact FieldK.zero_ne_one.symm
    | cons a rest ih =>
      rintro q ⟨qf, ⟨q1, ht, hrun⟩, hacc⟩
      change FieldK.sumFin r (fun q' => FieldK.mul (nn.rep.mat a q q') (bwdVec nn.rep rest q')) ≠ FieldK.zero
      have hnn_terms : ∀ q', OrderedFieldK.le FieldK.zero (FieldK.mul (nn.rep.mat a q q') (bwdVec nn.rep rest q')) :=
        fun q' => OrderedFieldK.mul_nonneg (nn.mat_nonneg a q q') (bwdVec_nonneg nn rest q')
      have hb1 : bwdVec nn.rep rest q1 ≠ FieldK.zero := ih q1 ⟨qf, hrun, hacc⟩
      have hterm_nz : FieldK.mul (nn.rep.mat a q q1) (bwdVec nn.rep rest q1) ≠ FieldK.zero := by
        change FieldK.mul (if D.transB q a q1 then FieldK.one else FieldK.zero) (bwdVec nn.rep rest q1) ≠ FieldK.zero
        rw [ht]; simp only [ite_true, FieldK.one_mul]; exact hb1
      exact OrderedFieldK.sumFin_ne_zero_of_witness hnn_terms hterm_nz
  have hbwd_z : ∀ (w : Word) (q : Fin r),
      (¬ ∃ qf, nfaRun D.toNFA q w qf ∧ D.acceptB qf = true) →
      bwdVec nn.rep w q = FieldK.zero := by
    intro w
    induction w with
    | nil =>
      intro q hno
      change (if D.acceptB q then (FieldK.one : K) else FieldK.zero) = FieldK.zero
      cases hacc : D.acceptB q with
      | false => rfl
      | true => exact False.elim (hno ⟨q, rfl, hacc⟩)
    | cons a rest ih =>
      intro q hno
      change FieldK.sumFin r (fun q' => FieldK.mul (nn.rep.mat a q q') (bwdVec nn.rep rest q')) = FieldK.zero
      have hzero : ∀ q' : Fin r, FieldK.mul (nn.rep.mat a q q') (bwdVec nn.rep rest q') = FieldK.zero := by
        intro q'
        change FieldK.mul (if D.transB q a q' then FieldK.one else FieldK.zero) (bwdVec nn.rep rest q') = FieldK.zero
        cases ht : D.transB q a q' with
        | false => simp only [Bool.false_eq_true, ite_false, FieldK.zero_mul]
        | true =>
          simp only [ite_true, FieldK.one_mul]
          exact ih q' (fun ⟨qf, hrun, hacc⟩ => hno ⟨qf, ⟨q', ht, hrun⟩, hacc⟩)
      rw [FieldK.sumFin_ext r _ (fun _ => FieldK.zero) hzero, FieldK.sumFin_zero]
  constructor
  · intro w hw
    rcases hcert.1 w hw with ⟨q0, qf, hi, hrun, hacc⟩
    have hsplit := evalRep_split nn.rep [] w
    simp only [List.nil_append, fwdVec] at hsplit
    rw [hsplit]
    unfold FieldK.dot
    have hnn_terms : ∀ q, OrderedFieldK.le FieldK.zero (FieldK.mul (nn.rep.alpha q) (bwdVec nn.rep w q)) :=
      fun q => OrderedFieldK.mul_nonneg (nn.alpha_nonneg q) (bwdVec_nonneg nn w q)
    have hb0 : bwdVec nn.rep w q0 ≠ FieldK.zero := hbwd_nz w q0 ⟨qf, hrun, hacc⟩
    have hterm_nz : FieldK.mul (nn.rep.alpha q0) (bwdVec nn.rep w q0) ≠ FieldK.zero := by
      change FieldK.mul (if D.initB q0 then FieldK.one else FieldK.zero) (bwdVec nn.rep w q0) ≠ FieldK.zero
      rw [hi]; simp only [ite_true, FieldK.one_mul]; exact hb0
    exact OrderedFieldK.sumFin_ne_zero_of_witness hnn_terms hterm_nz
  · intro w hw
    have hno := hcert.2 w hw
    have hsplit := evalRep_split nn.rep [] w
    simp only [List.nil_append, fwdVec] at hsplit
    rw [hsplit]
    unfold FieldK.dot
    have hzero : ∀ q0 : Fin r, FieldK.mul (nn.rep.alpha q0) (bwdVec nn.rep w q0) = FieldK.zero := by
      intro q0
      change FieldK.mul (if D.initB q0 then FieldK.one else FieldK.zero) (bwdVec nn.rep w q0) = FieldK.zero
      cases hi : D.initB q0 with
      | false => simp only [Bool.false_eq_true, ite_false, FieldK.zero_mul]
      | true =>
        simp only [ite_true, FieldK.one_mul]
        exact hbwd_z w q0 (fun ⟨qf, hrun, hacc⟩ => hno ⟨q0, qf, hi, hrun, hacc⟩)
    rw [FieldK.sumFin_ext r _ (fun _ => FieldK.zero) hzero, FieldK.sumFin_zero]

theorem theorem_triangular_Km_rank_ge_m_nfa (m : Nat)
    (W_pos B_neg : Word → Prop) (u v : Fin m → Word)
    (hdiag : ∀ i : Fin m, W_pos (u i ++ v i))
    (hupper : ∀ i j : Fin m, i.val < j.val → B_neg (u i ++ v j)) :
    ∀ r : Nat, r < m → ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_pos B_neg := by
  intro r hrm A ⟨hpos, hneg⟩
  have hex : ∀ i : Fin m, ∃ q : Fin r,
      (∃ q0, A.init q0 ∧ nfaRun A q0 (u i) q) ∧ (∃ qf, nfaRun A q (v i) qf ∧ A.accept qf) := by
    intro i
    rcases hpos _ (hdiag i) with ⟨q0, qf, hi, hr, ha⟩
    rcases (nfaRun_append A q0 qf (u i) (v i)).mp hr with ⟨qm, hru, hrv⟩
    exact ⟨qm, ⟨q0, hi, hru⟩, ⟨qf, hrv, ha⟩⟩
  rcases fin_exists_choice hex with ⟨q, hq_spec⟩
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
  · exact theorem_triangular_Km_rank_ge_m_nfa m W_pos B_neg u v hdiag hupper

theorem theorem_nonneg_promise_ge_chromatic_dn (K : Type) [OrderedFieldK K]
    {r n : Nat} (nn : NonNegLinearRep K r)
    (W_pos B_neg : Word → Prop)
    (u v : Fin n → Word) (E : Fin n → Fin n → Prop)
    (hcert : NonNegPromiseCertifies nn W_pos B_neg)
    (hdiag : ∀ i, W_pos (u i ++ v i))
    (hedge : ∀ i j, E i j → B_neg (u i ++ v j)) :
    ¬¬ ∃ c : Fin n → Fin r, ∀ i j, E i j → c i ≠ c j := by
  have hdn : ∀ i : Fin n, ¬¬ ∃ q : Fin r,
      fwdVec nn.rep (u i) q ≠ FieldK.zero ∧ bwdVec nn.rep (v i) q ≠ FieldK.zero := by
    intro i hno
    have hnz : FieldK.dot (fwdVec nn.rep (u i)) (bwdVec nn.rep (v i)) ≠ FieldK.zero := by
      rw [← evalRep_split]; exact hcert.1 _ (hdiag i)
    exact FieldK.not_not_exists_nz_of_sumFin_ne_zero _ hnz fun ⟨q, hq⟩ =>
      hno ⟨q, fun h0 => hq (by rw [h0, FieldK.zero_mul]), fun h0 => hq (by rw [h0, FieldK.mul_zero])⟩
  intro hnoCol
  exact fin_forall_dn hdn fun hex => by
    rcases fin_exists_choice hex with ⟨c, hc⟩
    apply hnoCol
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

theorem theorem_nfa_promise_ge_chromatic
    {r n : Nat} (A : PromiseSafeNFA r)
    (W_pos B_neg : Word → Prop)
    (u v : Fin n → Word) (E : Fin n → Fin n → Prop)
    (hcert : NFAPromiseCertifies A W_pos B_neg)
    (hdiag : ∀ i, W_pos (u i ++ v i))
    (hedge : ∀ i j, E i j → B_neg (u i ++ v j)) :
    ∃ c : Fin n → Fin r, ∀ i j, E i j → c i ≠ c j := by
  have hex : ∀ i : Fin n, ∃ q : Fin r,
      (∃ q0, A.init q0 ∧ nfaRun A q0 (u i) q) ∧ (∃ qf, nfaRun A q (v i) qf ∧ A.accept qf) := by
    intro i
    rcases hcert.1 _ (hdiag i) with ⟨q0, qf, hi, hr, ha⟩
    rcases (nfaRun_append A q0 qf (u i) (v i)).mp hr with ⟨qm, hru, hrv⟩
    exact ⟨qm, ⟨q0, hi, hru⟩, ⟨qf, hrv, ha⟩⟩
  rcases fin_exists_choice hex with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  intro i j hij heq
  rcases (hc i).1 with ⟨q0, hi, hru⟩
  rcases (hc j).2 with ⟨qf, hrv, ha⟩
  rw [← heq] at hrv
  exact hcert.2 _ (hedge i j hij) ⟨q0, qf, hi, (nfaRun_append A q0 qf (u i) (v j)).mpr ⟨c i, hru, hrv⟩, ha⟩

inductive UTerm where
  | var (idx : Nat)
  | lam (body : UTerm)
  | app (fn arg : UTerm)
  deriving DecidableEq, Repr

def UTerm.isClosed : UTerm → Nat → Bool
  | .var i, d => Nat.blt i d
  | .lam b, d => b.isClosed (d + 1)
  | .app f a, d => match f.isClosed d with | true => a.isClosed d | false => false

def UTerm.astSize : UTerm → Nat
  | .var _ => 1
  | .lam b => 1 + b.astSize
  | .app f a => 1 + f.astSize + a.astSize


-- ============================================================================
-- SECTION 3: STRICT GMP ARITHMETIC, `Mat3Op` WFA3 & `DecidableNFA 4` EVALUATORS
-- ============================================================================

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
  | .id => if i.val = j.val then FieldK.one else FieldK.zero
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

def nfa4OfOpDec (acc : Mask4) (opFn : SignedLetter → Nfa4Op) : DecidableNFA 4 where
  initB := fun q => m4_1.get q
  acceptB := fun q => acc.get q
  transB := fun q1 a q2 => nfa4OpTrans (opFn a) q1 q2

def nfa4OfOp (acc : Mask4) (opFn : SignedLetter → Nfa4Op) : PromiseSafeNFA 4 :=
  (nfa4OfOpDec acc opFn).toNFA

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
    exact ⟨q0, qf, h0, hrun, hacc⟩
  · rintro ⟨q0, qf, hi, hrun, hacc⟩
    exact ⟨qf, (evalNfa4Aux_get acc opFn w m4_1 qf).mpr ⟨q0, hi, hrun⟩, hacc⟩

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




-- ============================================================================
-- SECTION 4: OCTAL TABLES & RADIX-TRIE 12-BIT `T2048` SIGNED NFA4 ENGINE
-- ============================================================================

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


-- SECTION 7: RADIX-TRIE 12-BIT UNPACKER + ZERO-CHECK SIGNED `T2048` NFA4 ENGINE
--   (`3.13x` PURE-KERNEL PREFIX SHARING + FUSED `div/mod 2` + ZERO TABLE CHECK!)
-- ============================================================================

def B96_65 : Nat := 79228162514264337593543950336

def unpack72WordAcc : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | k + 8, n, acc =>
      withStrictNat (Nat.mod n B96_65) fun c =>
      withStrictNat (Nat.div n B96_65) fun n' =>
      withStrictNat (Nat.mod c 4096) fun a0 =>
      withStrictNat (Nat.div c 4096) fun c1 =>
      withStrictNat (Nat.mod c1 4096) fun a1 =>
      withStrictNat (Nat.div c1 4096) fun c2 =>
      withStrictNat (Nat.mod c2 4096) fun a2 =>
      withStrictNat (Nat.div c2 4096) fun c3 =>
      withStrictNat (Nat.mod c3 4096) fun a3 =>
      withStrictNat (Nat.div c3 4096) fun c4 =>
      withStrictNat (Nat.mod c4 4096) fun a4 =>
      withStrictNat (Nat.div c4 4096) fun c5 =>
      withStrictNat (Nat.mod c5 4096) fun a5 =>
      withStrictNat (Nat.div c5 4096) fun c6 =>
      withStrictNat (Nat.mod c6 4096) fun a6 =>
      withStrictNat (Nat.div c6 4096) fun a7 =>
        unpack72WordAcc k n' (a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: acc)
  | k + 1, n, acc =>
      withStrictNat (Nat.mod n 4096) fun a0 =>
      withStrictNat (Nat.div n 4096) fun n' =>
        unpack72WordAcc k n' (a0 :: acc)

def unpack72Word (v : Nat) : List Nat :=
  unpack72WordAcc (Nat.mod v 1024) (Nat.div v 1024) []

theorem evalNfa4AuxNat_append (f : Nat → Nfa4Op) (ns1 ns2 : List Nat) (m : Mask4) :
    evalNfa4AuxNat f m (ns1 ++ ns2) = evalNfa4AuxNat f (evalNfa4AuxNat f m ns1) ns2 := by
  induction ns1 generalizing m with
  | nil => rfl
  | cons k rest ih =>
      simp only [List.cons_append, evalNfa4AuxNat_cons]
      exact ih (stepMask4 (f k) m)

theorem evalNfa4AuxNat_m4_0_of_mem (f : Nat → Nfa4Op) :
    ∀ (ns : List Nat) (m : Mask4), (∃ k ∈ ns, f k = .zero) → evalNfa4AuxNat f m ns = m4_0
  | [], _, ⟨_, hmem, _⟩ => by cases hmem
  | a :: rest, m, ⟨k, hmem, hfz⟩ => by
      rw [evalNfa4AuxNat_cons]
      cases hmem with
      | head => rw [hfz]; exact evalNfa4AuxNat_m4_0 f rest
      | tail _ hrest => exact evalNfa4AuxNat_m4_0_of_mem f rest _ ⟨k, hrest, hfz⟩

theorem hit_m4_0 (acc : Mask4) : acc.hit m4_0 = false := by
  rcases acc with ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

/-- Zero-`blt` stack step for `+1` (`k = 2`). -/
def fastAtomPos1 : Stack → Stack
  | [] => []
  | [0] => [1, 0]
  | 0 :: 0 :: tail => 0 :: tail
  | 0 :: 1 :: tail => 1 :: 0 :: tail
  | 0 :: (t + 2) :: tail => 1 :: 0 :: (t + 2) :: tail
  | 1 :: rest => 1 :: 1 :: rest
  | (h + 2) :: rest => (h + 2) :: rest

/-- Zero-`blt` stack step for `-1` (`k = 1`). -/
def fastAtomNeg1 : Stack → Stack
  | [] => []
  | 0 :: rest => 0 :: 0 :: rest
  | 1 :: [] => [1]
  | 1 :: [0] => [0]
  | 1 :: 0 :: 0 :: tail => 0 :: 1 :: 0 :: tail
  | 1 :: 0 :: 1 :: tail => 0 :: 1 :: 1 :: tail
  | 1 :: 0 :: (v + 2) :: tail => 0 :: (v + 2) :: tail
  | 1 :: (u + 1) :: tail => (u + 1) :: tail
  | (h + 2) :: rest => (h + 2) :: rest

theorem fastAtomPos1_eq : ∀ s, fastAtomPos1 s = fastAtomPos 1 s
  | [] => rfl
  | [0] => rfl
  | 0 :: 0 :: _ => rfl
  | 0 :: 1 :: _ => rfl
  | 0 :: (t + 2) :: _ => by
      have h1 : Nat.blt (t + 2) 1 = false := by cases h : Nat.blt (t + 2) 1; rfl; have := Nat.blt_eq.mp h; omega
      have h2 : Nat.beq (t + 2) 1 = false := by cases h : Nat.beq (t + 2) 1; rfl; have := Nat.beq_eq.mp h; omega
      simp only [fastAtomPos1, fastAtomPos, h1, h2]
  | 1 :: _ => rfl
  | (h + 2) :: _ => by
      have h1 : Nat.blt 1 (h + 2) = true := Nat.blt_eq.mpr (by omega)
      simp only [fastAtomPos1, fastAtomPos, h1]

theorem fastAtomNeg1_eq : ∀ s, fastAtomNeg1 s = fastAtomNeg 1 s
  | [] => rfl
  | 0 :: _ => rfl
  | 1 :: [] => rfl
  | 1 :: [0] => rfl
  | 1 :: 0 :: 0 :: _ => rfl
  | 1 :: 0 :: 1 :: _ => rfl
  | 1 :: 0 :: (v + 2) :: _ => by
      have h1 : Nat.ble (v + 2) 1 = false := by cases h : Nat.ble (v + 2) 1; rfl; have := Nat.ble_eq.mp h; omega
      simp only [fastAtomNeg1, fastAtomNeg, show Nat.blt 1 1 = false from rfl, h1]
  | 1 :: (_ + 1) :: _ => rfl
  | (h + 2) :: _ => by
      have h1 : Nat.blt 1 (h + 2) = true := Nat.blt_eq.mpr (by omega)
      simp only [fastAtomNeg1, fastAtomNeg, h1]

structure T2048 (α : Type) where
  lo : T1024 α
  hi : T1024 α

def getT2048 {α : Type} (t : T2048 α) (d : α) (k : Nat) : α :=
  match Nat.blt k 1024 with
  | true => getT1024 t.lo d k
  | false => withStrictNat (Nat.sub k 1024) fun k' => getT1024 t.hi d k'

def getT512Unchecked {α : Type} (t : T512 α) (k : Nat) : α :=
  withStrictNat (Nat.mod k 64) fun r =>
  match Nat.div k 64 with
  | 0 => getT64 t.c0 r | 1 => getT64 t.c1 r | 2 => getT64 t.c2 r | 3 => getT64 t.c3 r
  | 4 => getT64 t.c4 r | 5 => getT64 t.c5 r | 6 => getT64 t.c6 r | _ => getT64 t.c7 r

/-- Signed-pair NFA4 table entry for unsigned letter `a`: `posOp` for `+a` (`k=2a`), `negOp` for `-a` (`k=2a-1`).
    Guarantees inverse duality `(invNat k)` SYMBOLICALLY with ZERO table-consistency kernel scan! -/
structure Nfa4SignedOp where
  posOp : Nfa4Op
  negOp : Nfa4Op

def signedOpAt (fS : Nat → Nfa4SignedOp) (k : Nat) : Nfa4Op :=
  match k with
  | 0 => .id
  | k' + 1 =>
      match Nat.beq (Nat.mod (k' + 1) 2) 0 with
      | true => (fS (Nat.div (k' + 1) 2)).posOp
      | false => (fS (Nat.add (Nat.div (k' + 1) 2) 1)).negOp

theorem signedOpAt_even (fS : Nat → Nfa4SignedOp) {k : Nat} (hk : 1 ≤ k)
    (he : Nat.beq (Nat.mod k 2) 0 = true) :
    signedOpAt fS k = (fS (Nat.div k 2)).posOp ∧
    signedOpAt fS (invNat k) = (fS (Nat.div k 2)).negOp := by
  have hm : k % 2 = 0 := Nat.beq_eq.mp he
  cases k with
  | zero => exact False.elim (by omega)
  | succ k' =>
      constructor
      · dsimp only [signedOpAt]; rw [he]
      · have hnz : Nat.beq (k' + 1) 0 = false := rfl
        have hinv : invNat (k' + 1) = k' := by
          unfold invNat; rw [hnz, he]; change (k' + 1) - 1 = k'; omega
        rw [hinv]
        cases k' with
        | zero => exact False.elim (by omega)
        | succ k'' =>
            have hodd : Nat.beq (Nat.mod (k'' + 1) 2) 0 = false := by
              cases hb : Nat.beq (Nat.mod (k'' + 1) 2) 0
              · rfl
              · have h0 := Nat.beq_eq.mp hb; change (k'' + 1) % 2 = 0 at h0; omega
            have hdiv : Nat.add (Nat.div (k'' + 1) 2) 1 = Nat.div (k'' + 2) 2 := by
              change (k'' + 1) / 2 + 1 = (k'' + 2) / 2; omega
            dsimp only [signedOpAt]; rw [hodd, hdiv]

theorem signedOpAt_odd (fS : Nat → Nfa4SignedOp) {k : Nat} (hk : 1 ≤ k)
    (ho : Nat.beq (Nat.mod k 2) 0 = false) :
    signedOpAt fS k = (fS (Nat.add (Nat.div k 2) 1)).negOp ∧
    signedOpAt fS (invNat k) = (fS (Nat.add (Nat.div k 2) 1)).posOp := by
  have hm : k % 2 ≠ 0 := fun h => by
    have h1 : Nat.beq (Nat.mod k 2) 0 = true := Nat.beq_eq.mpr h
    rw [h1] at ho; cases ho
  cases k with
  | zero => exact False.elim (by omega)
  | succ k' =>
      constructor
      · dsimp only [signedOpAt]; rw [ho]
      · have hnz : Nat.beq (k' + 1) 0 = false := rfl
        have hinv : invNat (k' + 1) = k' + 2 := by
          unfold invNat; rw [hnz, ho]; rfl
        rw [hinv]
        have hev : Nat.beq (Nat.mod (k' + 2) 2) 0 = true := Nat.beq_eq.mpr (show (k' + 2) % 2 = 0 by omega)
        have hdiv : Nat.div (k' + 2) 2 = Nat.add (Nat.div (k' + 1) 2) 1 := by
          change (k' + 2) / 2 = (k' + 1) / 2 + 1; omega
        dsimp only [signedOpAt]; rw [hev, hdiv]

/-- Zero-lookup reverse NFA4 evaluator on pre-extracted `List Nfa4Op` (with `m4_0` short-circuit!). -/
def evalNfa4Ops : Mask4 → List Nfa4Op → Mask4
  | m, [] => m
  | m, op :: rest =>
      let m' := stepMask4 op m
      if m'.isZero then m4_0 else evalNfa4Ops m' rest

theorem evalNfa4Ops_m4_0 : ∀ ops : List Nfa4Op, evalNfa4Ops m4_0 ops = m4_0
  | [] => rfl
  | op :: rest => by
      dsimp only [evalNfa4Ops]
      have h0 : stepMask4 op m4_0 = m4_0 := by cases op <;> rfl
      rw [h0]; rfl

theorem evalNfa4Ops_cons (op : Nfa4Op) (ops : List Nfa4Op) (m : Mask4) :
    evalNfa4Ops m (op :: ops) = evalNfa4Ops (stepMask4 op m) ops := by
  dsimp only [evalNfa4Ops]
  cases hz : (stepMask4 op m).isZero with
  | true =>
      have hm0 : stepMask4 op m = m4_0 := Mask4.eq_m4_0_of_isZero hz
      rw [hm0]; simp only [ite_true]; exact (evalNfa4Ops_m4_0 ops).symm
  | false => simp only [Bool.false_eq_true, ite_false]

def withStrictStack {α : Type} (s : Stack) (k : Stack → α) : α :=
  match s with
  | [] => k []
  | h :: t => k (h :: t)

theorem withStrictStack_eq {α : Type} (s : Stack) (k : Stack → α) :
    withStrictStack s k = k s := by cases s <;> rfl

def withStrictMask4 {α : Type} (m : Mask4) (k : Mask4 → α) : α :=
  match m with
  | ⟨b0, b1, b2, b3⟩ => k ⟨b0, b1, b2, b3⟩

theorem withStrictMask4_eq {α : Type} (m : Mask4) (k : Mask4 → α) :
    withStrictMask4 m k = k m := by cases m; rfl

def strictStepMask4 {α : Type} (op : Nfa4Op) (m : Mask4) (k : Mask4 → α) : α :=
  match op with
  | .id => k m
  | .zero => k m4_0
  | .full => withStrictMask4 (stepMask4 .full m) k
  | .mat r0 r1 r2 r3 => withStrictMask4 (stepMask4 (.mat r0 r1 r2 r3) m) k

theorem strictStepMask4_eq {α : Type} (op : Nfa4Op) (m : Mask4) (k : Mask4 → α) :
    strictStepMask4 op m k = k (stepMask4 op m) := by
  cases op with
  | id => rfl
  | zero => rfl
  | full => exact withStrictMask4_eq (stepMask4 .full m) k
  | mat r0 r1 r2 r3 => exact withStrictMask4_eq (stepMask4 (.mat r0 r1 r2 r3) m) k

/-- Fused strict-stack & strict-Mask4 forward pass sharing ONE `Nat.div/mod 2`! -/
def fwdSignedKilled (fS : Nat → Nfa4SignedOp) :
    List Nat → Bool → Stack → Mask4 → (Bool × Stack × Mask4)
  | [], ok, stk, m4 => (ok, stk, m4)
  | 0 :: rest, _, stk, m4 =>
      withStrictStack (fastAtomPos 0 stk) fun stk' => fwdSignedKilled fS rest false stk' m4
  | 1 :: rest, ok, stk, m4 =>
      withStrictStack (fastAtomNeg1 stk) fun stk' => fwdSignedKilled fS rest ok stk' m4
  | 2 :: rest, ok, stk, m4 =>
      withStrictStack (fastAtomPos1 stk) fun stk' => fwdSignedKilled fS rest ok stk' m4
  | (n + 3) :: rest, ok, stk, m4 =>
      withStrictNat (Nat.div (n + 3) 2) fun q =>
      match Nat.beq (Nat.mod (n + 3) 2) 0 with
      | true =>
          withStrictStack (fastAtomPos q stk) fun stk' =>
          strictStepMask4 (fS q).posOp m4 fun m4' =>
            fwdSignedKilled fS rest ok stk' m4'
      | false =>
          withStrictNat (Nat.add q 1) fun a =>
          withStrictStack (fastAtomNeg a stk) fun stk' =>
          strictStepMask4 (fS a).negOp m4 fun m4' =>
            fwdSignedKilled fS rest ok stk' m4'

def fwdSignedUnkilled (fS : Nat → Nfa4SignedOp) :
    List Nat → Bool → Stack → Mask4 → List Nfa4Op → (Bool × Stack × Mask4 × Bool × List Nfa4Op)
  | [], ok, stk, m4, ops => (ok, stk, m4, false, ops)
  | 0 :: rest, _, stk, m4, ops =>
      withStrictStack (fastAtomPos 0 stk) fun stk' => fwdSignedUnkilled fS rest false stk' m4 ops
  | 1 :: rest, ok, stk, m4, ops =>
      withStrictStack (fastAtomNeg1 stk) fun stk' => fwdSignedUnkilled fS rest ok stk' m4 ops
  | 2 :: rest, ok, stk, m4, ops =>
      withStrictStack (fastAtomPos1 stk) fun stk' => fwdSignedUnkilled fS rest ok stk' m4 ops
  | (n + 3) :: rest, ok, stk, m4, ops =>
      withStrictNat (Nat.div (n + 3) 2) fun q =>
      match Nat.beq (Nat.mod (n + 3) 2) 0 with
      | true =>
          withStrictStack (fastAtomPos q stk) fun stk' =>
          match fS q with
          | ⟨opN, .zero⟩ =>
              strictStepMask4 opN m4 fun m4' =>
              let (ok2, stk2, m42) := fwdSignedKilled fS rest ok stk' m4'
              (ok2, stk2, m42, true, [])
          | ⟨opN, .id⟩ =>
              strictStepMask4 opN m4 fun m4' =>
                fwdSignedUnkilled fS rest ok stk' m4' ops
          | ⟨opN, invN⟩ =>
              strictStepMask4 opN m4 fun m4' =>
                fwdSignedUnkilled fS rest ok stk' m4' (invN :: ops)
      | false =>
          withStrictNat (Nat.add q 1) fun a =>
          withStrictStack (fastAtomNeg a stk) fun stk' =>
          match fS a with
          | ⟨.zero, opN⟩ =>
              strictStepMask4 opN m4 fun m4' =>
              let (ok2, stk2, m42) := fwdSignedKilled fS rest ok stk' m4'
              (ok2, stk2, m42, true, [])
          | ⟨.id, opN⟩ =>
              strictStepMask4 opN m4 fun m4' =>
                fwdSignedUnkilled fS rest ok stk' m4' ops
          | ⟨invN, opN⟩ =>
              strictStepMask4 opN m4 fun m4' =>
                fwdSignedUnkilled fS rest ok stk' m4' (invN :: ops)

def fwdSignedSeg (fS : Nat → Nfa4SignedOp) (ns : List Nat) (ok : Bool) (stk : Stack) (m4 : Mask4)
    (rk : Bool) (ops : List Nfa4Op) : (Bool × Stack × Mask4 × Bool × List Nfa4Op) :=
  match rk with
  | true =>
      let (ok2, stk2, m42) := fwdSignedKilled fS ns ok stk m4
      (ok2, stk2, m42, true, [])
  | false => fwdSignedUnkilled fS ns ok stk m4 ops

theorem fwdSignedKilled_spec (fS : Nat → Nfa4SignedOp) (h1 : fS 1 = ⟨.id, .id⟩) :
    ∀ (ns : List Nat) (ok : Bool) (stk : Stack) (m4 : Mask4),
      let r := fwdSignedKilled fS ns ok stk m4
      r.1 = (ok && ns.all (fun k => Nat.ble 1 k)) ∧
      r.2.1 = evalWord (decWord ns) stk ∧
      r.2.2 = evalNfa4AuxNat (signedOpAt fS) m4 ns
  | [], ok, stk, m4 => by simp [fwdSignedKilled, decWord, evalWord, evalNfa4AuxNat]
  | 0 :: rest, ok, stk, m4 => by
      dsimp only [fwdSignedKilled]; rw [withStrictStack_eq]
      have ih := fwdSignedKilled_spec fS h1 rest false (fastAtomPos 0 stk) m4
      refine ⟨?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 0 = false from rfl]
      · rw [ih.2.1, fastAtomPos_eq]; rfl
      · rw [ih.2.2, evalNfa4AuxNat_cons]; rfl
  | 1 :: rest, ok, stk, m4 => by
      dsimp only [fwdSignedKilled]; rw [withStrictStack_eq]
      have ih := fwdSignedKilled_spec fS h1 rest ok (fastAtomNeg1 stk) m4
      refine ⟨?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 1 = true from rfl]
      · rw [ih.2.1, fastAtomNeg1_eq, fastAtomNeg_eq]; rfl
      · rw [ih.2.2, evalNfa4AuxNat_cons]; dsimp only [signedOpAt]; rw [h1]; rfl
  | 2 :: rest, ok, stk, m4 => by
      dsimp only [fwdSignedKilled]; rw [withStrictStack_eq]
      have ih := fwdSignedKilled_spec fS h1 rest ok (fastAtomPos1 stk) m4
      refine ⟨?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 2 = true from rfl]
      · rw [ih.2.1, fastAtomPos1_eq, fastAtomPos_eq]; rfl
      · rw [ih.2.2, evalNfa4AuxNat_cons]; dsimp only [signedOpAt]; rw [h1]; rfl
  | (n + 3) :: rest, ok, stk, m4 => by
      dsimp only [fwdSignedKilled]; rw [withStrictNat_eq]
      have hb : Nat.ble 1 (n + 3) = true := Nat.ble_eq.mpr (by omega)
      cases hp : Nat.beq (Nat.mod (n + 3) 2) 0 with
      | true =>
          dsimp only; rw [withStrictStack_eq, strictStepMask4_eq]
          have hs := signedOpAt_even fS (k := n + 3) (by omega) hp
          have ih := fwdSignedKilled_spec fS h1 rest ok (fastAtomPos (Nat.div (n + 3) 2) stk) (stepMask4 (fS (Nat.div (n + 3) 2)).posOp m4)
          refine ⟨?_, ?_, ?_⟩
          · rw [ih.1]; simp [List.all, hb]
          · rw [ih.2.1, fastAtomPos_eq]; unfold decWord; rw [List.map_cons, evalWord]; unfold decLetter; rw [hp]; rfl
          · rw [ih.2.2, evalNfa4AuxNat_cons, hs.1]
      | false =>
          dsimp only; rw [withStrictNat_eq, withStrictStack_eq, strictStepMask4_eq]
          have hs := signedOpAt_odd fS (k := n + 3) (by omega) hp
          have ih := fwdSignedKilled_spec fS h1 rest ok (fastAtomNeg (Nat.add (Nat.div (n + 3) 2) 1) stk) (stepMask4 (fS (Nat.add (Nat.div (n + 3) 2) 1)).negOp m4)
          refine ⟨?_, ?_, ?_⟩
          · rw [ih.1]; simp [List.all, hb]
          · rw [ih.2.1, fastAtomNeg_eq]; unfold decWord; rw [List.map_cons, evalWord]; unfold decLetter; rw [hp]; rfl
          · rw [ih.2.2, evalNfa4AuxNat_cons, hs.1]

theorem fwdSignedUnkilled_spec (fS : Nat → Nfa4SignedOp) (h1 : fS 1 = ⟨.id, .id⟩) :
    ∀ (ns : List Nat) (ok : Bool) (stk : Stack) (m4 : Mask4) (ops : List Nfa4Op),
      let r := fwdSignedUnkilled fS ns ok stk m4 ops
      r.1 = (ok && ns.all (fun k => Nat.ble 1 k)) ∧
      r.2.1 = evalWord (decWord ns) stk ∧
      r.2.2.1 = evalNfa4AuxNat (signedOpAt fS) m4 ns ∧
      (r.2.2.2.1 = true → ∃ k ∈ ns, signedOpAt fS (invNat k) = .zero) ∧
      (r.2.2.2.1 = false → ∀ m, evalNfa4Ops m r.2.2.2.2 = evalNfa4Ops (evalNfa4AuxNat (signedOpAt fS) m (invWordNat ns)) ops)
  | [], ok, stk, m4, ops => by
      simp [fwdSignedUnkilled, decWord, evalWord, evalNfa4AuxNat, invWordNat]
  | 0 :: rest, ok, stk, m4, ops => by
      dsimp only [fwdSignedUnkilled]; rw [withStrictStack_eq]
      have ih := fwdSignedUnkilled_spec fS h1 rest false (fastAtomPos 0 stk) m4 ops
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 0 = false from rfl]
      · rw [ih.2.1, fastAtomPos_eq]; rfl
      · rw [ih.2.2.1, evalNfa4AuxNat_cons]; rfl
      · intro ht; rcases ih.2.2.2.1 ht with ⟨j, hj, hz⟩; exact ⟨j, List.Mem.tail _ hj, hz⟩
      · intro hf0 m
        rw [ih.2.2.2.2 hf0 m]
        have happ : invWordNat (0 :: rest) = invWordNat rest ++ [invNat 0] := by simp [invWordNat, List.reverse_cons]
        rw [happ, evalNfa4AuxNat_append, evalNfa4AuxNat_cons]; rfl
  | 1 :: rest, ok, stk, m4, ops => by
      dsimp only [fwdSignedUnkilled]; rw [withStrictStack_eq]
      have ih := fwdSignedUnkilled_spec fS h1 rest ok (fastAtomNeg1 stk) m4 ops
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 1 = true from rfl]
      · rw [ih.2.1, fastAtomNeg1_eq, fastAtomNeg_eq]; rfl
      · rw [ih.2.2.1, evalNfa4AuxNat_cons]; dsimp only [signedOpAt]; rw [h1]; rfl
      · intro ht; rcases ih.2.2.2.1 ht with ⟨j, hj, hz⟩; exact ⟨j, List.Mem.tail _ hj, hz⟩
      · intro hf0 m
        rw [ih.2.2.2.2 hf0 m]
        have happ : invWordNat (1 :: rest) = invWordNat rest ++ [invNat 1] := by simp [invWordNat, List.reverse_cons]
        have hinv1 : signedOpAt fS (invNat 1) = .id := by change (fS 1).posOp = .id; rw [h1]
        rw [happ, evalNfa4AuxNat_append, evalNfa4AuxNat_cons, hinv1]; rfl
  | 2 :: rest, ok, stk, m4, ops => by
      dsimp only [fwdSignedUnkilled]; rw [withStrictStack_eq]
      have ih := fwdSignedUnkilled_spec fS h1 rest ok (fastAtomPos1 stk) m4 ops
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 2 = true from rfl]
      · rw [ih.2.1, fastAtomPos1_eq, fastAtomPos_eq]; rfl
      · rw [ih.2.2.1, evalNfa4AuxNat_cons]; dsimp only [signedOpAt]; rw [h1]; rfl
      · intro ht; rcases ih.2.2.2.1 ht with ⟨j, hj, hz⟩; exact ⟨j, List.Mem.tail _ hj, hz⟩
      · intro hf0 m
        rw [ih.2.2.2.2 hf0 m]
        have happ : invWordNat (2 :: rest) = invWordNat rest ++ [invNat 2] := by simp [invWordNat, List.reverse_cons]
        have hinv2 : signedOpAt fS (invNat 2) = .id := by change (fS 1).negOp = .id; rw [h1]
        rw [happ, evalNfa4AuxNat_append, evalNfa4AuxNat_cons, hinv2]; rfl
  | (n + 3) :: rest, ok, stk, m4, ops => by
      dsimp only [fwdSignedUnkilled]; rw [withStrictNat_eq]
      have hb : Nat.ble 1 (n + 3) = true := Nat.ble_eq.mpr (by omega)
      have step_op : ∀ (opN invN : Nfa4Op) (stk' : Stack)
          (hstk : stk' = stepLetter (decLetter (n + 3)) stk)
          (hfwd : signedOpAt fS (n + 3) = opN)
          (hinv : signedOpAt fS (invNat (n + 3)) = invN),
          let r :=
            match invN with
            | .zero =>
                strictStepMask4 opN m4 fun m4' =>
                let (ok2, stk2, m42) := fwdSignedKilled fS rest ok stk' m4'
                (ok2, stk2, m42, true, [])
            | .id => strictStepMask4 opN m4 fun m4' => fwdSignedUnkilled fS rest ok stk' m4' ops
            | invN => strictStepMask4 opN m4 fun m4' => fwdSignedUnkilled fS rest ok stk' m4' (invN :: ops)
          r.1 = (ok && ((n + 3) :: rest).all (fun k => Nat.ble 1 k)) ∧
          r.2.1 = evalWord (decWord ((n + 3) :: rest)) stk ∧
          r.2.2.1 = evalNfa4AuxNat (signedOpAt fS) m4 ((n + 3) :: rest) ∧
          (r.2.2.2.1 = true → ∃ k ∈ (n + 3) :: rest, signedOpAt fS (invNat k) = .zero) ∧
          (r.2.2.2.1 = false → ∀ m, evalNfa4Ops m r.2.2.2.2 = evalNfa4Ops (evalNfa4AuxNat (signedOpAt fS) m (invWordNat ((n + 3) :: rest))) ops) := by
        intro opN invN stk' hstk hfwd hinv
        cases invN with
        | zero =>
            dsimp only; rw [strictStepMask4_eq]
            have ih := fwdSignedKilled_spec fS h1 rest ok stk' (stepMask4 opN m4)
            refine ⟨?_, ?_, ?_, fun _ => ⟨n + 3, List.Mem.head _, hinv⟩, fun hf => by cases hf⟩
            · rw [ih.1]; simp [List.all, hb]
            · rw [ih.2.1, hstk]; rfl
            · rw [ih.2.2, evalNfa4AuxNat_cons, hfwd]
        | id =>
            dsimp only; rw [strictStepMask4_eq]
            have ih := fwdSignedUnkilled_spec fS h1 rest ok stk' (stepMask4 opN m4) ops
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · rw [ih.1]; simp [List.all, hb]
            · rw [ih.2.1, hstk]; rfl
            · rw [ih.2.2.1, evalNfa4AuxNat_cons, hfwd]
            · intro ht; rcases ih.2.2.2.1 ht with ⟨j, hj, hz⟩; exact ⟨j, List.Mem.tail _ hj, hz⟩
            · intro hf0 m
              rw [ih.2.2.2.2 hf0 m]
              have happ : invWordNat ((n + 3) :: rest) = invWordNat rest ++ [invNat (n + 3)] := by simp [invWordNat, List.reverse_cons]
              rw [happ, evalNfa4AuxNat_append, evalNfa4AuxNat_cons, hinv]; rfl
        | full =>
            dsimp only; rw [strictStepMask4_eq]
            have ih := fwdSignedUnkilled_spec fS h1 rest ok stk' (stepMask4 opN m4) (.full :: ops)
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · rw [ih.1]; simp [List.all, hb]
            · rw [ih.2.1, hstk]; rfl
            · rw [ih.2.2.1, evalNfa4AuxNat_cons, hfwd]
            · intro ht; rcases ih.2.2.2.1 ht with ⟨j, hj, hz⟩; exact ⟨j, List.Mem.tail _ hj, hz⟩
            · intro hf0 m
              rw [ih.2.2.2.2 hf0 m, evalNfa4Ops_cons]
              have happ : invWordNat ((n + 3) :: rest) = invWordNat rest ++ [invNat (n + 3)] := by simp [invWordNat, List.reverse_cons]
              rw [happ, evalNfa4AuxNat_append, evalNfa4AuxNat_cons, hinv]; rfl
        | mat r0 r1 r2 r3 =>
            dsimp only; rw [strictStepMask4_eq]
            have ih := fwdSignedUnkilled_spec fS h1 rest ok stk' (stepMask4 opN m4) ((.mat r0 r1 r2 r3) :: ops)
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · rw [ih.1]; simp [List.all, hb]
            · rw [ih.2.1, hstk]; rfl
            · rw [ih.2.2.1, evalNfa4AuxNat_cons, hfwd]
            · intro ht; rcases ih.2.2.2.1 ht with ⟨j, hj, hz⟩; exact ⟨j, List.Mem.tail _ hj, hz⟩
            · intro hf0 m
              rw [ih.2.2.2.2 hf0 m, evalNfa4Ops_cons]
              have happ : invWordNat ((n + 3) :: rest) = invWordNat rest ++ [invNat (n + 3)] := by simp [invWordNat, List.reverse_cons]
              rw [happ, evalNfa4AuxNat_append, evalNfa4AuxNat_cons, hinv]; rfl
      cases hp : Nat.beq (Nat.mod (n + 3) 2) 0 with
      | true =>
          dsimp only; rw [withStrictStack_eq]
          have hs := signedOpAt_even fS (k := n + 3) (by omega) hp
          have hstk : fastAtomPos (Nat.div (n + 3) 2) stk = stepLetter (decLetter (n + 3)) stk := by
            rw [fastAtomPos_eq]; unfold decLetter; rw [hp]; rfl
          cases hfe : fS (Nat.div (n + 3) 2) with
          | mk opN invN =>
              rw [hfe] at hs
              have hres := step_op opN invN (fastAtomPos (Nat.div (n + 3) 2) stk) hstk hs.1 hs.2
              cases invN <;> exact hres
      | false =>
          dsimp only; rw [withStrictNat_eq, withStrictStack_eq]
          have hs := signedOpAt_odd fS (k := n + 3) (by omega) hp
          have hstk : fastAtomNeg (Nat.add (Nat.div (n + 3) 2) 1) stk = stepLetter (decLetter (n + 3)) stk := by
            rw [fastAtomNeg_eq]; unfold decLetter; rw [hp]; rfl
          cases hfe : fS (Nat.add (Nat.div (n + 3) 2) 1) with
          | mk invN opN =>
              rw [hfe] at hs
              have hres := step_op opN invN (fastAtomNeg (Nat.add (Nat.div (n + 3) 2) 1) stk) hstk hs.1 hs.2
              cases invN <;> exact hres

/-- Left-child / right-sibling binary Radix Prefix Trie (`WordTrie`): zero nested `List`s! -/
inductive WordTrie where
  | nil : WordTrie
  | node (edge : Nat) (here : Bool) (child : WordTrie) (sib : WordTrie) : WordTrie

/-- Exact word membership in a Radix Prefix Trie. -/
inductive TrieMem : List Nat → WordTrie → Prop where
  | here (e : Nat) (c s : WordTrie) : TrieMem (unpack72Word e) (.node e true c s)
  | child (e : Nat) (h : Bool) (c s : WordTrie) (w : List Nat) :
      TrieMem w c → TrieMem (unpack72Word e ++ w) (.node e h c s)
  | sib (e : Nat) (h : Bool) (c s : WordTrie) (w : List Nat) :
      TrieMem w s → TrieMem w (.node e h c s)

def checkLeafState (acc : Mask4) (ok : Bool) (stk : Stack) (m4 : Mask4) (rk : Bool) (ops : List Nfa4Op) : Bool :=
  if ok then
    match stackCmp3 [0] stk with
    | .neg =>
        if acc.hit m4 then
          if rk then true else !(acc.hit (evalNfa4Ops m4_1 ops))
        else false
    | _ => false
  else false

/-- Pure-kernel structural Radix-Trie verifier (`3.13x` prefix sharing!). -/
def checkTrieNfa4 (acc : Mask4) (fS : Nat → Nfa4SignedOp) :
    WordTrie → Bool → Stack → Mask4 → Bool → List Nfa4Op → Bool
  | .nil, _, _, _, _, _ => true
  | .node e here child sib, ok, stk, m4, rk, ops =>
      match fwdSignedSeg fS (unpack72Word e) ok stk m4 rk ops with
      | (ok', stk', m4', rk', ops') =>
          let okHere := if here then checkLeafState acc ok' stk' m4' rk' ops' else true
          if okHere then
            if checkTrieNfa4 acc fS child ok' stk' m4' rk' ops' then
              checkTrieNfa4 acc fS sib ok stk m4 rk ops
            else false
          else false

theorem decWord_append (ns1 ns2 : List Nat) :
    decWord (ns1 ++ ns2) = decWord ns1 ++ decWord ns2 :=
  List.map_append

theorem invWordNat_append (ns1 ns2 : List Nat) :
    invWordNat (ns1 ++ ns2) = invWordNat ns2 ++ invWordNat ns1 := by
  simp [invWordNat, List.reverse_append, List.map_append]

theorem checkTrieNfa4_sound_aux (acc : Mask4) (fS : Nat → Nfa4SignedOp) (h1 : fS 1 = ⟨.id, .id⟩) :
    ∀ (t : WordTrie) (pref : List Nat) (ok : Bool) (stk : Stack) (m4 : Mask4) (rk : Bool) (ops : List Nfa4Op),
      ok = pref.all (fun k => Nat.ble 1 k) →
      stk = evalWord (decWord pref) [0] →
      m4 = evalNfa4AuxNat (signedOpAt fS) m4_1 pref →
      (rk = true → ∃ k ∈ pref, signedOpAt fS (invNat k) = .zero) →
      (rk = false → ∀ m, evalNfa4Ops m ops = evalNfa4AuxNat (signedOpAt fS) m (invWordNat pref)) →
      checkTrieNfa4 acc fS t ok stk m4 rk ops = true →
      ∀ w, TrieMem w t →
        checkPdNatWord (pref ++ w) = true ∧
        evalNfa4Nat acc (signedOpAt fS) (pref ++ w) = true ∧
        evalNfa4Nat acc (signedOpAt fS) (invWordNat (pref ++ w)) = false := by
  intro t
  induction t with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ w hw; cases hw
  | node e here child sib ihC ihS =>
      intro pref ok stk m4 rk ops hok hstk hm4 hrkt hrkf hchk w hw
      dsimp only [checkTrieNfa4] at hchk
      rcases hseg : fwdSignedSeg fS (unpack72Word e) ok stk m4 rk ops with ⟨ok', stk', m4', rk', ops'⟩
      rw [hseg] at hchk; dsimp only at hchk
      have hInv' :
          ok' = (pref ++ unpack72Word e).all (fun k => Nat.ble 1 k) ∧
          stk' = evalWord (decWord (pref ++ unpack72Word e)) [0] ∧
          m4' = evalNfa4AuxNat (signedOpAt fS) m4_1 (pref ++ unpack72Word e) ∧
          (rk' = true → ∃ k ∈ pref ++ unpack72Word e, signedOpAt fS (invNat k) = .zero) ∧
          (rk' = false → ∀ m, evalNfa4Ops m ops' = evalNfa4AuxNat (signedOpAt fS) m (invWordNat (pref ++ unpack72Word e))) := by
        cases rk with
        | true =>
            dsimp only [fwdSignedSeg] at hseg
            rcases hk : fwdSignedKilled fS (unpack72Word e) ok stk m4 with ⟨a, b, c⟩
            rw [hk] at hseg; cases hseg
            have hs := fwdSignedKilled_spec fS h1 (unpack72Word e) ok stk m4
            rw [hk] at hs; dsimp only at hs
            refine ⟨?_, ?_, ?_, ?_, fun hf => by cases hf⟩
            · rw [hs.1, hok, List.all_append]
            · rw [hs.2.1, hstk, decWord_append, evalWord_append]
            · rw [hs.2.2, hm4, evalNfa4AuxNat_append]
            · intro _; rcases hrkt rfl with ⟨k, hkm, hkz⟩; exact ⟨k, List.mem_append_left _ hkm, hkz⟩
        | false =>
            dsimp only [fwdSignedSeg] at hseg
            have hs := fwdSignedUnkilled_spec fS h1 (unpack72Word e) ok stk m4 ops
            rw [hseg] at hs; dsimp only at hs
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · rw [hs.1, hok, List.all_append]
            · rw [hs.2.1, hstk, decWord_append, evalWord_append]
            · rw [hs.2.2.1, hm4, evalNfa4AuxNat_append]
            · intro ht; rcases hs.2.2.2.1 ht with ⟨k, hkm, hkz⟩; exact ⟨k, List.mem_append_right _ hkm, hkz⟩
            · intro hf m
              rw [hs.2.2.2.2 hf m, hrkf rfl, invWordNat_append, evalNfa4AuxNat_append]
      cases hHereB : (if here then checkLeafState acc ok' stk' m4' rk' ops' else true) with
      | false => rw [hHereB] at hchk; cases hchk
      | true =>
          rw [hHereB] at hchk; simp only [ite_true] at hchk
          cases hCB : checkTrieNfa4 acc fS child ok' stk' m4' rk' ops' with
          | false => rw [hCB] at hchk; cases hchk
          | true =>
              rw [hCB] at hchk; simp only [ite_true] at hchk
              cases hw with
              | here =>
                  simp only [ite_true] at hHereB
                  unfold checkLeafState at hHereB
                  cases ok' with
                  | false => cases hHereB
                  | true =>
                      simp only [ite_true] at hHereB
                      cases hcmp : stackCmp3 [0] stk' with
                      | zero => rw [hcmp] at hHereB; cases hHereB
                      | pos => rw [hcmp] at hHereB; cases hHereB
                      | neg =>
                          rw [hcmp] at hHereB
                          cases hacc : acc.hit m4' with
                          | false => rw [hacc] at hHereB; cases hHereB
                          | true =>
                              rw [hacc] at hHereB; simp only [ite_true] at hHereB
                              refine ⟨?_, ?_, ?_⟩
                              · unfold checkPdNatWord isStrictPdBool
                                rw [← hInv'.1, ← hInv'.2.1, hcmp]; rfl
                              · unfold evalNfa4Nat; rw [← hInv'.2.2.1]; exact hacc
                              · cases rk' with
                                | true =>
                                    rcases hInv'.2.2.2.1 rfl with ⟨k, hkm, hkz⟩
                                    have hmI : invNat k ∈ invWordNat (pref ++ unpack72Word e) := by
                                      unfold invWordNat; exact List.mem_map_of_mem (List.mem_reverse.mpr hkm)
                                    have hn0 := evalNfa4AuxNat_m4_0_of_mem (signedOpAt fS)
                                      (invWordNat (pref ++ unpack72Word e)) m4_1 ⟨invNat k, hmI, hkz⟩
                                    unfold evalNfa4Nat; rw [hn0]; exact hit_m4_0 acc
                                | false =>
                                    simp only [Bool.false_eq_true, ite_false, Bool.not_eq_true'] at hHereB
                                    unfold evalNfa4Nat; rw [← hInv'.2.2.2.2 rfl m4_1]; exact hHereB
              | child _ _ _ _ w' hw' =>
                  have hc := ihC (pref ++ unpack72Word e) ok' stk' m4' rk' ops'
                    hInv'.1 hInv'.2.1 hInv'.2.2.1 hInv'.2.2.2.1 hInv'.2.2.2.2 hCB w' hw'
                  simpa [List.append_assoc] using hc
              | sib _ _ _ _ _ hw' =>
                  exact ihS pref ok stk m4 rk ops hok hstk hm4 hrkt hrkf hchk w hw'

theorem checkTrieNfa4_sound (acc : Mask4) (fS : Nat → Nfa4SignedOp) (h1 : fS 1 = ⟨.id, .id⟩)
    {t : WordTrie} (hchk : checkTrieNfa4 acc fS t true [0] m4_1 false [] = true)
    {ns : List Nat} (hmem : TrieMem ns t) :
    checkPdNatWord ns = true ∧
    evalNfa4Nat acc (signedOpAt fS) ns = true ∧
    evalNfa4Nat acc (signedOpAt fS) (invWordNat ns) = false := by
  have h := checkTrieNfa4_sound_aux acc fS h1 t [] true [0] m4_1 false []
    rfl rfl rfl (fun hf => by cases hf) (fun _ _ => rfl) hchk ns hmem
  simpa using h




-- ============================================================================
-- SECTION 5: CONSTRUCTIVE UNIVERSAL `EmThreeFactorObsSchema` & `e_m` DICHOTOMY
--   (ZERO choice PRINCIPLES! Direct `fin_inj_surj` proof for NFA4 + `¬¬` peel for `r_K`!)
-- ============================================================================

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

theorem theorem_triangular_factor_right_injective_dn {K : Type} [FieldK K] {r : Nat}
    (rep : LinearRep K r) (W B : Word → Prop) (hcert : SignedPromiseCertifies rep W B)
    (m : Word) (u v : Fin r → Word)
    (hdiag : ∀ i : Fin r, W ((u i ++ m) ++ v i))
    (hupper : ∀ i j : Fin r, i.val < j.val → B ((u i ++ m) ++ v j)) :
    ∀ z : Fin r → K, (∀ p : Fin r, matVecWord rep m z p = FieldK.zero) →
      ¬¬ (∀ p : Fin r, z p = FieldK.zero) := by
  intro z hmz
  apply FieldK.triangular_right_annihilator_dn
    (fun i => fwdVec rep (u i ++ m)) (fun j => bwdVec rep (v j)) z
  · intro i; rw [← evalRep_split]; exact hcert.1 _ (hdiag i)
  · intro i j hij; rw [← evalRep_split]; exact hcert.2 _ (hupper i j hij)
  · intro i
    rw [fwdVec_append_vecMatWord, dot_vecMatWord]
    exact FieldK.dot_eq_zero_of_right_zero _ _ hmz

theorem theorem_factor_list_peel_zero_dn {K : Type} [FieldK K] {r : Nat}
    (rep : LinearRep K r) (W B : Word → Prop) (hcert : SignedPromiseCertifies rep W B)
    (fs : List Word) (tail : Word)
    (hfactors : ∀ m ∈ fs, ∃ (um vm : Fin r → Word),
      (∀ i : Fin r, W ((um i ++ m) ++ vm i)) ∧
      (∀ i j : Fin r, i.val < j.val → B ((um i ++ m) ++ vm j)))
    (hzero : ∀ p : Fin r, bwdVec rep (fs.flatten ++ tail) p = FieldK.zero) :
    ¬¬ (∀ p : Fin r, bwdVec rep tail p = FieldK.zero) := by
  induction fs with
  | nil => exact fun hno => hno hzero
  | cons m rest ih =>
    rcases hfactors m (List.mem_cons_self ..) with ⟨um, vm, hdm, hum⟩
    have hinj := theorem_triangular_factor_right_injective_dn rep W B hcert m um vm hdm hum
    have hzero' : ∀ p : Fin r, matVecWord rep m (bwdVec rep (rest.flatten ++ tail)) p = FieldK.zero := by
      intro p
      have hp := hzero p
      simpa [List.flatten, List.append_assoc, bwdVec_append] using hp
    intro hno
    exact hinj _ hzero' fun hrest0 =>
      ih (fun m' hm' => hfactors m' (List.mem_cons_of_mem _ hm')) hrest0 hno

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
    have hb0 : ¬¬ (∀ p : Fin r, bwdVec rep (fs.flatten ++ tail) p = FieldK.zero) :=
      FieldK.triangular_right_annihilator_dn
        (fun i => fwdVec rep (u i)) (fun j => bwdVec rep (v j))
        (bwdVec rep (fs.flatten ++ tail))
        (fun i => by rw [← evalRep_split]; exact hcert.1 _ (hdiag i))
        (fun i j hij => by rw [← evalRep_split]; exact hcert.2 _ (hupper i j hij))
        (fun i => by rw [← evalRep_split]; exact hcert.2 _ (hann i))
    exact hb0 fun h0 =>
      theorem_factor_list_peel_zero_dn rep W B hcert fs tail hfactors h0 fun htail0 =>
        hcert.1 _ hpre (by rw [evalRep_split]; exact FieldK.dot_eq_zero_of_right_zero _ _ htail0)

theorem theorem_factor_list_peel_nfa {r : Nat}
    (A : PromiseSafeNFA r) (W B : Word → Prop) (hcert : NFAPromiseCertifies A W B)
    (fs : List Word) (tail : Word)
    (hfactors : ∀ m ∈ fs, ∃ (um vm : Fin r → Word),
      (∀ i : Fin r, W ((um i ++ m) ++ vm i)) ∧
      (∀ i j : Fin r, i.val < j.val → B ((um i ++ m) ++ vm j)))
    (hdead : ∀ s : Fin r, ¬ ∃ qf, nfaRun A s (fs.flatten ++ tail) qf ∧ A.accept qf) :
    ∀ s : Fin r, ¬ ∃ qf, nfaRun A s tail qf ∧ A.accept qf := by
  induction fs with
  | nil => exact hdead
  | cons m rest ih =>
    rcases hfactors m (List.mem_cons_self ..) with ⟨um, vm, hdm, hum⟩
    have hex : ∀ i : Fin r, ∃ ab : Fin r × Fin r,
        (∃ q0, A.init q0 ∧ nfaRun A q0 (um i) ab.1) ∧
        nfaRun A ab.1 m ab.2 ∧
        (∃ qf, nfaRun A ab.2 (vm i) qf ∧ A.accept qf) := by
      intro i
      rcases hcert.1 _ (hdm i) with ⟨q0, qf, hi, hr, ha⟩
      rcases (nfaRun_append A q0 qf (um i ++ m) (vm i)).mp hr with ⟨b, hrum, hrv⟩
      rcases (nfaRun_append A q0 b (um i) m).mp hrum with ⟨a, hru, hrm⟩
      exact ⟨(a, b), ⟨q0, hi, hru⟩, hrm, ⟨qf, hrv, ha⟩⟩
    rcases fin_exists_choice hex with ⟨ab, hab⟩
    have hbinj : ∀ i j : Fin r, (ab i).2 = (ab j).2 → i = j := by
      intro i j heq
      by_cases hlt : i.val < j.val
      · exfalso
        rcases (hab i).1 with ⟨q0, hi, hru⟩
        rcases (hab j).2.2 with ⟨qf, hrv, ha⟩
        have hrum := (nfaRun_append A q0 (ab i).2 (um i) m).mpr ⟨(ab i).1, hru, (hab i).2.1⟩
        rw [heq] at hrum
        exact hcert.2 _ (hum i j hlt) ⟨q0, qf, hi, (nfaRun_append A q0 qf (um i ++ m) (vm j)).mpr ⟨(ab j).2, hrum, hrv⟩, ha⟩
      · by_cases hgt : j.val < i.val
        · exfalso
          rcases (hab j).1 with ⟨q0, hi, hru⟩
          rcases (hab i).2.2 with ⟨qf, hrv, ha⟩
          have hrum := (nfaRun_append A q0 (ab j).2 (um j) m).mpr ⟨(ab j).1, hru, (hab j).2.1⟩
          rw [← heq] at hrum
          exact hcert.2 _ (hum j i hgt) ⟨q0, qf, hi, (nfaRun_append A q0 qf (um j ++ m) (vm i)).mpr ⟨(ab i).2, hrum, hrv⟩, ha⟩
        · exact Fin.ext (by omega)
    apply ih (fun m' hm' => hfactors m' (List.mem_cons_of_mem _ hm'))
    intro s ⟨qf, hr_rest, ha⟩
    rcases fin_inj_surj (fun i => (ab i).2) hbinj s with ⟨i, hi_eq⟩
    rw [← hi_eq] at hr_rest
    have hr_full : nfaRun A (ab i).1 (m ++ (rest.flatten ++ tail)) qf :=
      (nfaRun_append A (ab i).1 qf m (rest.flatten ++ tail)).mpr ⟨(ab i).2, (hab i).2.1, hr_rest⟩
    have hflat : (m :: rest).flatten ++ tail = m ++ (rest.flatten ++ tail) := by
      simp [List.flatten, List.append_assoc]
    exact hdead (ab i).1 ⟨qf, hflat.symm ▸ hr_full, ha⟩

theorem theorem_general_factor_list_obs_forces_nfa_gt_r (r : Nat)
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
    ∀ r' < r + 1, ∀ A : PromiseSafeNFA r', ¬ NFAPromiseCertifies A W B := by
  intro r' hr' A hcert
  by_cases hlt : r' < r
  · exact theorem_triangular_Km_rank_ge_m_nfa r W B u v hdiag hupper r' hlt A hcert
  · have heq : r = r' := by omega
    rcases heq with rfl
    have hex : ∀ i : Fin r, ∃ q : Fin r,
        (∃ q0, A.init q0 ∧ nfaRun A q0 (u i) q) ∧ (∃ qf, nfaRun A q (v i) qf ∧ A.accept qf) := by
      intro i
      rcases hcert.1 _ (hdiag i) with ⟨q0, qf, hi, hr, ha⟩
      rcases (nfaRun_append A q0 qf (u i) (v i)).mp hr with ⟨qm, hru, hrv⟩
      exact ⟨qm, ⟨q0, hi, hru⟩, ⟨qf, hrv, ha⟩⟩
    rcases fin_exists_choice hex with ⟨q, hq⟩
    have hinj : ∀ i j : Fin r, q i = q j → i = j := by
      intro i j heq
      by_cases hlt' : i.val < j.val
      · exfalso
        rcases (hq i).1 with ⟨s0, hs0, hru⟩
        rcases (hq j).2 with ⟨sf, hrv, hsf⟩
        rw [← heq] at hrv
        exact hcert.2 _ (hupper i j hlt') ⟨s0, sf, hs0, (nfaRun_append A s0 sf (u i) (v j)).mpr ⟨q i, hru, hrv⟩, hsf⟩
      · by_cases hgt' : j.val < i.val
        · exfalso
          rcases (hq j).1 with ⟨s0, hs0, hru⟩
          rcases (hq i).2 with ⟨sf, hrv, hsf⟩
          rw [heq] at hrv
          exact hcert.2 _ (hupper j i hgt') ⟨s0, sf, hs0, (nfaRun_append A s0 sf (u j) (v i)).mpr ⟨q j, hru, hrv⟩, hsf⟩
        · exact Fin.ext (by omega)
    have hdead : ∀ s : Fin r, ¬ ∃ qf, nfaRun A s (fs.flatten ++ tail) qf ∧ A.accept qf := by
      intro s ⟨qf, hr_fs, ha⟩
      rcases fin_inj_surj q hinj s with ⟨i, hi_eq⟩
      rcases (hq i).1 with ⟨q0, hi, hru⟩
      rw [← hi_eq] at hr_fs
      exact hcert.2 _ (hann i) ⟨q0, qf, hi, (nfaRun_append A q0 qf (u i) (fs.flatten ++ tail)).mpr ⟨q i, hru, hr_fs⟩, ha⟩
    have hdead_tail := theorem_factor_list_peel_nfa A W B hcert fs tail hfactors hdead
    rcases hcert.1 _ hpre with ⟨q0, qf, _, hr_pt, ha⟩
    rcases (nfaRun_append A q0 qf pre tail).mp hr_pt with ⟨s, _, hr_t⟩
    exact hdead_tail s ⟨qf, hr_t, ha⟩

theorem mem_replicate_eq {α : Type} (x : α) : ∀ (n : Nat) (y : α), y ∈ List.replicate n x → y = x
  | 0, _, h => by cases h
  | n + 1, y, h => by
      cases h with
      | head => rfl
      | tail _ hrest => exact mem_replicate_eq x n y hrest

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

private theorem em_obs_factors_spec {m : Nat} {W B : Word → Prop} (S : EmThreeFactorObsSchema m W B) :
    ∀ f ∈ (List.replicate (m + 1) S.m1 ++ [S.m2, S.m3]),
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

theorem theorem_general_em_3factor_obs_forces_rK_ge_4_every_field
    (K : Type) [FieldK K] (m : Nat) (W B : Word → Prop)
    (S : EmThreeFactorObsSchema m W B) :
    ∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B :=
  theorem_general_factor_list_obs_forces_rK_gt_r K 3 W B S.u S.v S.hdiag S.hupper
    (List.replicate (m + 1) S.m1 ++ [S.m2, S.m3]) S.pre S.tail S.hann S.hpre (em_obs_factors_spec S)

theorem theorem_general_em_3factor_obs_forces_nfa_ge_4
    (m : Nat) (W B : Word → Prop)
    (S : EmThreeFactorObsSchema m W B) :
    ∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B :=
  theorem_general_factor_list_obs_forces_nfa_gt_r 3 W B S.u S.v S.hdiag S.hupper
    (List.replicate (m + 1) S.m1 ++ [S.m2, S.m3]) S.pre S.tail S.hann S.hpre (em_obs_factors_spec S)

theorem theorem_general_em_3factor_obs_forces_all_ranks_ge_4
    (K : Type) [OrderedFieldK K] (m : Nat) (W B : Word → Prop)
    (S : EmThreeFactorObsSchema m W B) :
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B) := by
  have h4 := theorem_general_em_3factor_obs_forces_rK_ge_4_every_field K m W B S
  exact ⟨h4, fun r hr nn hcert => h4 r hr nn.rep hcert,
    theorem_general_em_3factor_obs_forces_nfa_ge_4 m W B S⟩

structure DormantSideASchema (W B : Word → Prop) where
  n : Nat
  uG : Fin n → Word
  vG : Fin n → Word
  Edge : Fin n → Fin n → Prop
  hnot3 : ∀ c : Fin n → Fin 3, (∀ i j, Edge i j → c i ≠ c j) → False
  hdiagG : ∀ i : Fin n, W (uG i ++ vG i)
  hedgeG : ∀ i j : Fin n, Edge i j → B (uG i ++ vG j)
  u3 : Fin 3 → Word
  v3 : Fin 3 → Word
  hdiag3 : ∀ i : Fin 3, W (u3 i ++ v3 i)
  hupper3 : ∀ i j : Fin 3, i.val < j.val → B (u3 i ++ v3 j)
  opM : SignedLetter → Mat3Op
  hW_M : ∀ w, W w → evalMat3Int opM w ≠ Int.ofNat 0
  hB_M : ∀ w, B w → evalMat3Int opM w = Int.ofNat 0
  A4 : DecidableNFA 4
  hA4 : NFAPromiseCertifies A4.toNFA W B

structure ActiveEmSideBSchema (m : Nat) (W B : Word → Prop) where
  obs : EmThreeFactorObsSchema m W B
  A4 : DecidableNFA 4
  hA4 : NFAPromiseCertifies A4.toNFA W B

theorem theorem_universal_dormant_vs_active_em_dichotomy (K : Type) [OrderedFieldK K] :
    (∀ (W B : Word → Prop) (DA : DormantSideASchema W B),
      (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
      SignedPromiseCertifies (intMat3Rep K DA.opM) W B ∧
      (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
      NonNegPromiseCertifies (decNfaToNonNeg K DA.A4) W B ∧
      (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B) ∧
      NFAPromiseCertifies DA.A4.toNFA W B) ∧
    (∀ (m : Nat) (W B : Word → Prop) (AB : ActiveEmSideBSchema m W B),
      (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
      SignedPromiseCertifies (decNfaToNonNeg K AB.A4).rep W B ∧
      (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
      NonNegPromiseCertifies (decNfaToNonNeg K AB.A4) W B ∧
      (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B) ∧
      NFAPromiseCertifies AB.A4.toNFA W B) := by
  constructor
  · intro W B DA
    have hrk3 := (theorem_triangular_Km_rank_ge_m K 3 W B DA.u3 DA.v3 DA.hdiag3 DA.hupper3).1
    have hrep3 : SignedPromiseCertifies (intMat3Rep K DA.opM) W B := by
      constructor
      · intro w hw
        rw [intMat3Rep_eval]
        exact OrderedFieldK.intCast_ne_zero_of_ne_zero (DA.hW_M w hw)
      · intro w hw
        rw [intMat3Rep_eval, DA.hB_M w hw]; rfl
    have hnn4 : ∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B := by
      intro r hr nn hcert
      exact theorem_nonneg_promise_ge_chromatic_dn K nn W B DA.uG DA.vG DA.Edge hcert DA.hdiagG DA.hedgeG fun ⟨c, hc⟩ =>
        DA.hnot3 (fun i => ⟨(c i).val, by have := (c i).isLt; omega⟩)
          (fun i j hij heq => hc i j hij (Fin.ext (by simpa using congrArg Fin.val heq)))
    have hnfa4 : ∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B := by
      intro r hr A hA
      rcases theorem_nfa_promise_ge_chromatic A W B DA.uG DA.vG DA.Edge hA DA.hdiagG DA.hedgeG with ⟨c, hc⟩
      exact DA.hnot3 (fun i => ⟨(c i).val, by have := (c i).isLt; omega⟩)
        (fun i j hij heq => hc i j hij (Fin.ext (by simpa using congrArg Fin.val heq)))
    exact ⟨hrk3, hrep3, hnn4, theorem_decNfa_compiles_to_nonneg K DA.A4 W B DA.hA4, hnfa4, DA.hA4⟩
  · intro m W B AB
    have hall := theorem_general_em_3factor_obs_forces_all_ranks_ge_4 K m W B AB.obs
    have hnn := theorem_decNfa_compiles_to_nonneg K AB.A4 W B AB.hA4
    exact ⟨hall.1, hnn, hall.2.1, hnn, hall.2.2, AB.hA4⟩



-- ============================================================================

-- ============================================================================
-- SECTION 6: 38TH ATLAS FAMILY `Cpl_R5L7_zc6e4(8973)` (`48`c / `56` AST, `3,774` WORDS)
--   COUPLED-LEFT-QUINTIC ACTIVE-`e4` `1^5` OBSTRUCTION SIDE-B CLOSURE (`4 = r_K = r_+ = r_NFA`)
--   COMPLETES `38 / 38` GLOBAL UNFILTERED ATLAS (`66,430 > 65,000` UNFILTERED WORDS!)
-- ============================================================================

def utZc6E4Body : UTerm := (.lam (.lam (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 5)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.app (.var 5) (.app (.var 6) (.var 0))))))) (.app (.var 1) (.var 0)))))))))))
def utDriverR5L7 : UTerm :=
  (.lam (.app (.app (.var 0) (.app (.var 0) (.app (.var 0) (.app (.var 0) (.var 0))))) (.app (.app (.app (.app (.app (.app (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0))))

/-- `48`-cell / `56`-AST zero-Church closed UTLC term `utCplR5L7Zc6E4` (coupled-left-quintic active-`e4` Side-B family). -/
def utCplR5L7Zc6E4 : UTerm := .app utDriverR5L7 utZc6E4Body

theorem utCplR5L7Zc6E4_isClosed : utCplR5L7Zc6E4.isClosed 0 = true := rfl
theorem utCplR5L7Zc6E4_astSize : utCplR5L7Zc6E4.astSize = 56 := rfl

private def a38_d8 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_0_0_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨(.mat m4_0 m4_9 m4_0 m4_2), .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_0_0_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_0_0_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_0_0_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a38_8_0_0_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_0_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_0_0_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_10 m4_0 m4_11 m4_4)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a38_8_0_1_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a38_8_0_1_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_4 m4_1 m4_9), (.mat m4_13 m4_2 m4_2 m4_1)⟩
private def a38_8_0_1_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_1 m4_8 m4_1), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_0_1_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a38_8_0_1_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_0 m4_5 m4_9 m4_5), .full⟩
private def a38_8_0_1_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_2 m4_0 m4_1), (.mat m4_15 m4_8 m4_7 m4_11)⟩
private def a38_8_0_1_6 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_4 m4_4 m4_12 m4_1), (.mat m4_0 m4_4 m4_3 m4_0)⟩ ⟨(.mat m4_1 m4_0 m4_5 m4_8), (.mat m4_3 m4_7 m4_4 m4_8)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_0_1_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_1 m4_13 m4_10 m4_1), (.mat m4_9 m4_13 m4_2 m4_8)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_0_2_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_8 m4_1 m4_1), (.mat m4_5 m4_4 m4_8 m4_6)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_0_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨(.mat m4_4 m4_1 m4_3 m4_1), (.mat m4_2 m4_6 m4_1 m4_8)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_0_2_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_1 m4_0 m4_4 m4_8), (.mat m4_9 m4_2 m4_4 m4_4)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_0_2_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_8 m4_0 m4_0), (.mat m4_10 m4_0 m4_13 m4_0)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_0_2_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_0_2_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_0_2_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_0_2_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a38_8_0_3_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_0_3_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_0_3_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a38_8_0_3_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a38_8_0_3_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_0_3_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩
private def a38_8_0_3_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_0_4_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_0_4_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_0 m4_4 m4_0 m4_4), (.mat m4_3 m4_3 m4_7 m4_9)⟩
private def a38_8_0_4_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_0_4_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a38_8_0_4_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩
private def a38_8_0_4_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a38_8_0_4_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_0_4_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_0_5_0 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_4 m4_0 m4_1), (.mat m4_0 m4_3 m4_3 m4_9)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_0_5_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_0_5_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_0_5_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_2 m4_6 m4_1 m4_15)⟩ ⟨.zero, .full⟩
private def a38_8_0_5_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_0_5_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨(.mat m4_12 m4_11 m4_15 m4_1), .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_13 m4_1 m4_7 m4_10), .id⟩
private def a38_8_0_5_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, (.mat m4_9 m4_15 m4_15 m4_15)⟩ ⟨.id, .id⟩ ⟨(.mat m4_15 m4_14 m4_0 m4_0), .id⟩ ⟨(.mat m4_0 m4_2 m4_0 m4_4), .id⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_15 m4_9 m4_5 m4_12)⟩ ⟨(.mat m4_0 m4_0 m4_1 m4_2), (.mat m4_13 m4_5 m4_9 m4_9)⟩ ⟨.id, (.mat m4_15 m4_15 m4_12 m4_6)⟩
private def a38_8_0_5_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, (.mat m4_0 m4_2 m4_8 m4_15)⟩ ⟨.id, .id⟩ ⟨.full, .full⟩ ⟨(.mat m4_4 m4_0 m4_8 m4_0), (.mat m4_12 m4_13 m4_9 m4_15)⟩ ⟨.id, (.mat m4_2 m4_7 m4_3 m4_12)⟩ ⟨.zero, .full⟩
private def a38_8_0_6_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_0_6_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_13 m4_0 m4_0 m4_7), .full⟩ ⟨(.mat m4_0 m4_2 m4_4 m4_0), .full⟩
private def a38_8_0_6_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨(.mat m4_7 m4_0 m4_7 m4_2), .full⟩ ⟨(.mat m4_1 m4_9 m4_5 m4_1), .full⟩
private def a38_8_0_6_5 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_2 m4_15 m4_1 m4_2), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_0_6_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_7 m4_13 m4_13), (.mat m4_10 m4_12 m4_3 m4_1)⟩ ⟨.id, (.mat m4_4 m4_15 m4_4 m4_15)⟩ ⟨(.mat m4_2 m4_14 m4_15 m4_15), .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_13 m4_7 m4_7 m4_5)⟩ ⟨(.mat m4_12 m4_8 m4_7 m4_7), .id⟩
private def a38_8_0_6_7 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_7 m4_13 m4_5 m4_1), .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨(.mat m4_0 m4_15 m4_11 m4_7), (.mat m4_3 m4_5 m4_12 m4_5)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_0_7_0 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_12 m4_8 m4_10), (.mat m4_14 m4_14 m4_1 m4_2)⟩ ⟨.full, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_0_7_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.id, .id⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_0_7_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_6 m4_0 m4_15 m4_4), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_0_7_4 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_4 m4_0 m4_15), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_9 m4_12 m4_4 m4_12), .full⟩ ⟨(.mat m4_6 m4_15 m4_6 m4_6), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_0_7_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_14 m4_13 m4_15 m4_13), .full⟩ ⟨(.mat m4_10 m4_13 m4_10 m4_2), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_0_7_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_0_7_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_12 m4_7 m4_7 m4_2), .id⟩ ⟨(.mat m4_13 m4_13 m4_11 m4_13), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_1_0_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_5 m4_15 m4_2 m4_14)⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_0 m4_5 m4_0 m4_5)⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a38_8_1_0_1 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.id, (.mat m4_10 m4_7 m4_11 m4_6)⟩ ⟨.id, (.mat m4_7 m4_5 m4_5 m4_7)⟩ ⟨.id, (.mat m4_7 m4_15 m4_15 m4_3)⟩ ⟨.full, .id⟩ ⟨.id, (.mat m4_15 m4_1 m4_15 m4_9)⟩ ⟨(.mat m4_12 m4_15 m4_4 m4_11), (.mat m4_11 m4_15 m4_1 m4_10)⟩ ⟨.zero, .full⟩
private def a38_8_1_0_2 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.id, .full⟩ ⟨.id, .full⟩ ⟨.full, .id⟩ ⟨.id, (.mat m4_5 m4_14 m4_7 m4_0)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_1_0_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_6 m4_13 m4_13), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_1_0_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_13 m4_14 m4_15 m4_0), .id⟩ ⟨(.mat m4_13 m4_7 m4_15 m4_0), .full⟩
private def a38_8_1_0_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_14 m4_15 m4_9 m4_6)⟩ ⟨.zero, .full⟩
private def a38_8_1_1_0 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_1_1_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨(.mat m4_10 m4_15 m4_15 m4_15), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_1_1_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩
private def a38_8_1_1_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_6 m4_14 m4_14 m4_15), (.mat m4_4 m4_4 m4_4 m4_11)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_1_1_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_11 m4_13 m4_3 m4_12)⟩ ⟨(.mat m4_6 m4_11 m4_1 m4_15), (.mat m4_0 m4_7 m4_8 m4_7)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_1_1_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, (.mat m4_11 m4_11 m4_10 m4_14)⟩ ⟨.id, (.mat m4_2 m4_3 m4_13 m4_0)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, (.mat m4_1 m4_8 m4_11 m4_1)⟩
private def a38_8_1_1_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_15 m4_15 m4_14), (.mat m4_0 m4_13 m4_9 m4_7)⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_1_1_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_1_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨(.mat m4_11 m4_6 m4_8 m4_15), (.mat m4_6 m4_0 m4_5 m4_5)⟩ ⟨(.mat m4_8 m4_7 m4_15 m4_15), .full⟩ ⟨(.mat m4_0 m4_15 m4_14 m4_15), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_1_2_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩
private def a38_8_1_2_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_8), .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_1_2_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_14 m4_6 m4_15 m4_10), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_1_2_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_7 m4_1 m4_0 m4_15), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_1_3_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_1_3_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_15 m4_8 m4_7 m4_12)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_1_3_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_15 m4_13 m4_15), (.mat m4_14 m4_15 m4_2 m4_10)⟩ ⟨.zero, .full⟩
private def a38_8_1_3_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨.id, (.mat m4_2 m4_0 m4_5 m4_0)⟩ ⟨.full, (.mat m4_11 m4_11 m4_8 m4_15)⟩ ⟨.id, .id⟩ ⟨.full, .id⟩
private def a38_8_1_3_5 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_2 m4_11 m4_15 m4_13), .id⟩ ⟨(.mat m4_7 m4_7 m4_7 m4_0), (.mat m4_12 m4_10 m4_6 m4_6)⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.id, .full⟩ ⟨.id, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩
private def a38_8_1_4_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_1_4_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_1_4_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, (.mat m4_13 m4_9 m4_9 m4_13)⟩ ⟨(.mat m4_4 m4_15 m4_13 m4_14), (.mat m4_5 m4_4 m4_13 m4_15)⟩ ⟨(.mat m4_15 m4_1 m4_1 m4_15), (.mat m4_11 m4_9 m4_11 m4_11)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_1_4_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_1_4_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩
private def a38_8_1_4_7 : T8 Nfa4SignedOp := T8.mk ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_4 m4_13 m4_15 m4_15)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_1_5_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨(.mat m4_2 m4_3 m4_15 m4_10), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_1_5_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_6 m4_6 m4_15 m4_6), .full⟩ ⟨(.mat m4_8 m4_3 m4_15 m4_8), .full⟩
private def a38_8_1_5_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_15 m4_12 m4_4 m4_13)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_1_5_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_1 m4_0), (.mat m4_7 m4_8 m4_15 m4_15)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨(.mat m4_8 m4_5 m4_7 m4_10), (.mat m4_9 m4_6 m4_7 m4_3)⟩ ⟨.zero, .full⟩
private def a38_8_1_6_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_1_6_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a38_8_1_6_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a38_8_1_6_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_1_6_6 : T8 Nfa4SignedOp := T8.mk ⟨.full, (.mat m4_12 m4_1 m4_9 m4_8)⟩ ⟨(.mat m4_6 m4_15 m4_14 m4_14), (.mat m4_13 m4_5 m4_11 m4_0)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_1_7_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_1_7_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_2_0_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩
private def a38_8_2_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, (.mat m4_8 m4_14 m4_0 m4_14)⟩ ⟨(.mat m4_4 m4_7 m4_11 m4_15), (.mat m4_5 m4_5 m4_5 m4_5)⟩ ⟨.full, .id⟩ ⟨(.mat m4_9 m4_6 m4_15 m4_13), (.mat m4_15 m4_7 m4_15 m4_9)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩
private def a38_8_2_0_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_2_0_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_2_1_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_11 m4_7 m4_11), .id⟩
private def a38_8_2_1_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩
private def a38_8_2_1_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_2_1_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_2_1_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_2_1_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a38_8_2_2_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_2_2_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_2_2_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_2_3_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩
private def a38_8_2_3_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_2_4_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, (.mat m4_8 m4_1 m4_8 m4_5)⟩ ⟨(.mat m4_4 m4_11 m4_15 m4_5), (.mat m4_5 m4_5 m4_1 m4_5)⟩ ⟨.full, .zero⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩
private def a38_8_2_4_1 : T8 Nfa4SignedOp := T8.mk ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩
private def a38_8_2_4_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_2_4_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a38_8_2_4_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_2_4_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_2_4_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a38_8_2_5_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩
private def a38_8_2_5_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_2_5_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_2_5_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_2_5_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a38_8_2_6_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_2_6_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_4 m4_13 m4_4 m4_2)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_2_6_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_2_6_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_2_6_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_2_6_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a38_8_2_7_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_2_7_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_2_7_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_2_7_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_2_7_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a38_8_3_0_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a38_8_3_0_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_3_0_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a38_8_3_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a38_8_3_0_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a38_8_3_0_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a38_8_3_1_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a38_8_3_1_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a38_8_3_1_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_3_1_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_3_1_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a38_8_3_2_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_3_2_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_3_2_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a38_8_3_2_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a38_8_3_2_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a38_8_3_3_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_3_3_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a38_8_3_3_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a38_8_3_4_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a38_8_3_4_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a38_8_3_4_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_3_4_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_3_4_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_3_4_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a38_8_3_5_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a38_d64 : T64 Nfa4SignedOp := T64.mk a38_d8 a38_d8 a38_d8 a38_d8 a38_d8 a38_d8 a38_d8 a38_d8
private def a38_64_0_0 : T64 Nfa4SignedOp := T64.mk a38_8_0_0_0 a38_8_0_0_1 a38_8_0_0_2 a38_8_0_0_3 a38_8_0_0_4 a38_8_0_0_5 a38_8_0_0_6 a38_8_0_0_4
private def a38_64_0_1 : T64 Nfa4SignedOp := T64.mk a38_8_0_1_0 a38_8_0_1_1 a38_8_0_1_2 a38_8_0_1_3 a38_8_0_1_4 a38_8_0_1_5 a38_8_0_1_6 a38_8_0_1_7
private def a38_64_0_2 : T64 Nfa4SignedOp := T64.mk a38_8_0_2_0 a38_8_0_2_1 a38_8_0_2_2 a38_8_0_2_3 a38_8_0_2_4 a38_8_0_2_5 a38_8_0_2_6 a38_8_0_2_7
private def a38_64_0_3 : T64 Nfa4SignedOp := T64.mk a38_8_0_3_0 a38_8_0_3_1 a38_8_0_3_2 a38_8_0_3_3 a38_8_0_3_0 a38_8_0_3_5 a38_8_0_3_6 a38_8_0_3_7
private def a38_64_0_4 : T64 Nfa4SignedOp := T64.mk a38_8_0_4_0 a38_8_0_4_1 a38_8_0_4_2 a38_8_0_4_3 a38_8_0_4_4 a38_8_0_4_5 a38_8_0_4_6 a38_8_0_4_7
private def a38_64_0_5 : T64 Nfa4SignedOp := T64.mk a38_8_0_5_0 a38_8_0_5_1 a38_8_0_5_2 a38_8_0_5_3 a38_8_0_5_4 a38_8_0_5_5 a38_8_0_5_6 a38_8_0_5_7
private def a38_64_0_6 : T64 Nfa4SignedOp := T64.mk a38_8_0_6_0 a38_8_0_0_4 a38_8_0_6_2 a38_8_0_6_3 a38_8_0_4_3 a38_8_0_6_5 a38_8_0_6_6 a38_8_0_6_7
private def a38_64_0_7 : T64 Nfa4SignedOp := T64.mk a38_8_0_7_0 a38_8_0_7_1 a38_8_0_0_4 a38_8_0_7_3 a38_8_0_7_4 a38_8_0_7_5 a38_8_0_7_6 a38_8_0_7_7
private def a38_64_1_0 : T64 Nfa4SignedOp := T64.mk a38_8_1_0_0 a38_8_1_0_1 a38_8_1_0_2 a38_8_1_0_3 a38_8_1_0_4 a38_8_0_0_4 a38_8_0_0_4 a38_8_1_0_7
private def a38_64_1_1 : T64 Nfa4SignedOp := T64.mk a38_8_1_1_0 a38_8_1_1_1 a38_8_1_1_2 a38_8_1_1_3 a38_8_1_1_4 a38_8_1_1_5 a38_8_1_1_6 a38_8_1_1_7
private def a38_64_1_2 : T64 Nfa4SignedOp := T64.mk a38_8_0_3_5 a38_8_1_2_1 a38_8_0_3_5 a38_8_0_0_4 a38_8_1_2_4 a38_8_1_2_5 a38_8_1_2_6 a38_8_1_2_7
private def a38_64_1_3 : T64 Nfa4SignedOp := T64.mk a38_8_0_0_4 a38_8_1_3_1 a38_8_1_3_2 a38_8_1_3_3 a38_8_1_3_4 a38_8_1_3_5 a38_8_0_0_4 a38_8_0_4_3
private def a38_64_1_4 : T64 Nfa4SignedOp := T64.mk a38_8_1_4_0 a38_8_1_4_1 a38_8_1_4_2 a38_8_1_4_3 a38_8_0_0_4 a38_8_0_0_4 a38_8_1_4_6 a38_8_1_4_7
private def a38_64_1_5 : T64 Nfa4SignedOp := T64.mk a38_8_1_5_0 a38_8_1_5_1 a38_8_0_0_4 a38_8_1_5_3 a38_8_0_0_4 a38_8_0_0_4 a38_8_0_0_4 a38_8_1_5_7
private def a38_64_1_6 : T64 Nfa4SignedOp := T64.mk a38_8_1_6_0 a38_8_1_6_1 a38_8_0_0_4 a38_8_1_6_3 a38_8_1_6_4 a38_8_0_1_0 a38_8_1_6_6 a38_8_0_0_4
private def a38_64_1_7 : T64 Nfa4SignedOp := T64.mk a38_8_0_0_4 a38_8_0_0_4 a38_8_1_7_2 a38_8_1_7_3 a38_8_0_0_4 a38_8_0_0_4 a38_8_0_0_4 a38_8_0_0_4
private def a38_64_2_0 : T64 Nfa4SignedOp := T64.mk a38_8_2_0_0 a38_8_0_0_4 a38_8_0_0_4 a38_8_0_0_4 a38_8_0_4_3 a38_8_2_0_5 a38_8_2_0_6 a38_8_2_0_7
private def a38_64_2_1 : T64 Nfa4SignedOp := T64.mk a38_8_1_4_1 a38_8_2_1_1 a38_8_2_1_2 a38_8_0_0_1 a38_8_2_1_4 a38_8_2_1_5 a38_8_2_1_6 a38_8_2_1_7
private def a38_64_2_2 : T64 Nfa4SignedOp := T64.mk a38_8_0_0_4 a38_8_0_3_5 a38_8_2_2_2 a38_8_0_0_4 a38_8_2_2_4 a38_8_2_2_5 a38_8_0_0_4 a38_8_1_4_1
private def a38_64_2_3 : T64 Nfa4SignedOp := T64.mk a38_8_0_3_5 a38_8_0_0_4 a38_8_2_3_2 a38_8_0_4_3 a38_8_0_0_4 a38_8_2_2_2 a38_8_2_3_6 a38_8_2_2_2
private def a38_64_2_4 : T64 Nfa4SignedOp := T64.mk a38_8_2_4_0 a38_8_2_4_1 a38_8_2_4_2 a38_8_0_1_0 a38_8_2_4_4 a38_8_2_4_5 a38_8_2_4_6 a38_8_2_4_7
private def a38_64_2_5 : T64 Nfa4SignedOp := T64.mk a38_8_0_1_0 a38_8_0_0_1 a38_8_2_5_2 a38_8_2_4_5 a38_8_2_5_4 a38_8_2_5_5 a38_8_2_5_6 a38_8_2_5_7
private def a38_64_2_6 : T64 Nfa4SignedOp := T64.mk a38_8_2_6_0 a38_8_2_6_1 a38_8_2_6_2 a38_8_2_6_3 a38_8_2_6_0 a38_8_1_4_1 a38_8_2_6_6 a38_8_2_6_7
private def a38_64_2_7 : T64 Nfa4SignedOp := T64.mk a38_8_2_7_0 a38_8_2_7_1 a38_8_2_2_2 a38_8_0_4_6 a38_8_2_7_4 a38_8_2_2_5 a38_8_2_7_6 a38_8_2_7_7
private def a38_64_3_0 : T64 Nfa4SignedOp := T64.mk a38_8_0_4_0 a38_8_0_0_5 a38_8_3_0_2 a38_8_3_0_3 a38_8_3_0_4 a38_8_3_0_5 a38_8_3_0_6 a38_8_3_0_7
private def a38_64_3_1 : T64 Nfa4SignedOp := T64.mk a38_d8 a38_8_0_4_7 a38_8_3_1_2 a38_8_3_1_3 a38_8_3_1_4 a38_8_3_1_5 a38_8_2_4_2 a38_8_3_1_7
private def a38_64_3_2 : T64 Nfa4SignedOp := T64.mk a38_8_3_2_0 a38_8_0_4_7 a38_8_3_2_2 a38_d8 a38_8_3_2_4 a38_8_2_4_2 a38_8_3_2_6 a38_8_3_2_7
private def a38_64_3_3 : T64 Nfa4SignedOp := T64.mk a38_8_3_3_0 a38_8_0_4_7 a38_8_3_3_2 a38_8_3_3_2 a38_8_2_4_2 a38_8_3_3_5 a38_8_3_3_2 a38_8_2_4_2
private def a38_64_3_4 : T64 Nfa4SignedOp := T64.mk a38_8_2_7_1 a38_8_3_3_2 a38_8_3_4_2 a38_8_3_4_3 a38_8_3_4_4 a38_8_3_4_5 a38_8_3_4_6 a38_8_3_4_7
private def a38_64_3_5 : T64 Nfa4SignedOp := T64.mk a38_8_3_0_3 a38_8_3_5_1 a38_d8 a38_d8 a38_d8 a38_d8 a38_d8 a38_d8
private def a38_d512 : T512 Nfa4SignedOp := T512.mk a38_d64 a38_d64 a38_d64 a38_d64 a38_d64 a38_d64 a38_d64 a38_d64
private def a38_512_0 : T512 Nfa4SignedOp := T512.mk a38_64_0_0 a38_64_0_1 a38_64_0_2 a38_64_0_3 a38_64_0_4 a38_64_0_5 a38_64_0_6 a38_64_0_7
private def a38_512_1 : T512 Nfa4SignedOp := T512.mk a38_64_1_0 a38_64_1_1 a38_64_1_2 a38_64_1_3 a38_64_1_4 a38_64_1_5 a38_64_1_6 a38_64_1_7
private def a38_512_2 : T512 Nfa4SignedOp := T512.mk a38_64_2_0 a38_64_2_1 a38_64_2_2 a38_64_2_3 a38_64_2_4 a38_64_2_5 a38_64_2_6 a38_64_2_7
private def a38_512_3 : T512 Nfa4SignedOp := T512.mk a38_64_3_0 a38_64_3_1 a38_64_3_2 a38_64_3_3 a38_64_3_4 a38_64_3_5 a38_d64 a38_d64
private def a38_1024_0 : T1024 Nfa4SignedOp := T1024.mk a38_512_0 a38_512_1
private def a38_1024_1 : T1024 Nfa4SignedOp := T1024.mk a38_512_2 a38_512_3
private def a38Tbl : T2048 Nfa4SignedOp := T2048.mk a38_1024_0 a38_1024_1

def atlas38Signed (a : Nat) : Nfa4SignedOp :=
  match Nat.blt a 512 with
  | true => getT512Unchecked a38_512_0 a
  | false => getT2048 a38Tbl ⟨.id, .id⟩ a

def atlas38Nfa4OpNat (k : Nat) : Nfa4Op := signedOpAt atlas38Signed k
def atlas38NFA4Dec : DecidableNFA 4 := nfa4OfOpDec m4_3 (fun l => atlas38Nfa4OpNat (encLetter l))
def atlas38NFA4 : PromiseSafeNFA 4 := atlas38NFA4Dec.toNFA

def atlas38Trie_0 : WordTrie := (.node 16784386 true (.node 2361759842958982514694 false (.node 446848623619 true (.node 1025 false (.node 1180879921479503852550 true (.node 162298900584238812321054604739593 true (.node 4836884158379996202677255 true (.node 162298900584238812321398302813193 true (.node 4836884158379996202677255 true (.node 3139317302581665983992683252603231679397465009787794099216 true .nil .nil) (.node 142215397725188 true (.node 4836884158379996202677255 true (.node 3139317302581665983999327769989387966628350129309092940816 true .nil .nil) (.node 2757490373294885097419616353011617500171 true .nil (.node 16681739988786180 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 3139317302581665983999327769989387966628350129309092940816 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil) (.node 580825075180278789 false (.node 11297403165125994117843824706494024566967308 true .nil (.node 3179144256515 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 19286395848410464972631817511351328280211610229339655313034257 true .nil (.node 11265 true (.node 162298900584238812321810703451145 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 88951845712774809113026390624832057047354489263758285480178162741655724181425174 true .nil (.node 103755140594457574927713994692222953648611022316507286369582438142008620369316886 true .nil .nil))) (.node 65140977254970513622597774029394665914253475953900522511 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) (.node 30084602452060069987079651472481807200255032501890332484044374779153582735319072438802388656289140035599847798322824503740479871517785274065482369943220038321890119412672269000571577948799927349 false (.node 1889207979609066786011513117768714722936304647988535270975147207711260746669723805667717592105917434046184591526282589480791570504633121035705021871031938133716013 false (.node 13897990619627239123886756342180995423483923932693995589925670135412990073410049685408535884863775896109891370241957550207139311335958154970856500020471639631185263642754640933024456237051785283792292427305963811295741838555951151385150530 false (.node 33557506 true .nil (.node 319720211447957622988713303639400210984626410509 false (.node 10861284780211309868619850509227656914520189060114479937676164913004864015302521716905899727239082092661983302694604204726689957435527560574497098721926824615862484629277269289900305289573591957590434935823479188272470418486514458517121399346542052580889911460187825165591291578107109022408946219494254660068268353576870249794704711384030206831279249076448495575830885856125650025 false (.node 33557506 true .nil (.node 33670468160340089643965702881361423798037145581890488907620360296727721276973542052187479542704661031297270293535 true .nil .nil)) (.node 8286186498 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 1176577 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044112589834 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640939442018042721399202197558184601864545809223903441357845 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 3369006082 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525445554265748619031542636141293734279808567587985208914350650247758190846411803 false (.node 33557506 true .nil (.node 19056809630868293225092488744223132433419 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068330761689036263658569126730127355059199364395437075 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666291625559604602857219544104836614821497872 true .nil (.node 1637041892743899154061548239663184056027988499049414329634511578171122954100776307857720258311224291160975997962674704308055204580503997533928271383593 true .nil .nil)) .nil) (.node 16470211552221529221396842822449605422469467536728734683598664223703863498406454901789660039670152008212250798713129884531013149623339453478 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 579417287870770181 false (.node 11262005821975649039856262690562978888027148 true .nil (.node 2423037023235 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 19286395848410464972596420168200983202224048213408609634094097 true .nil (.node 11265 true (.node 162298900584238812321398302813193 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 766434888325602074788540999398471346287287555776842767 true .nil (.node 22219841473529393454058060654688129281063143776511652154578660113779731 true .nil .nil)) .nil) (.node 229155598766715238183372190296800343384631249519487005756432 true .nil .nil)) (.node 142215397852164 true (.node 4836884158379996202677255 true (.node 187117892657617687225301728844010112680694468576270 false (.node 33557506 true .nil (.node 88951845708028541800219487588709013988741430883652253636195070555210651678018582 true .nil .nil)) .nil) (.node 164359234171800917233205816329225 false (.node 33557506 true .nil (.node 88951845708028541800219487588709013988741430883652253636195070555210651678018582 true .nil .nil)) (.node 26677126300781572 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 187117892657617687225301728844010112680694468576270 false (.node 33557506 true .nil (.node 88951845708028541800219487588709013988741430883652253636195070555210651678018582 true .nil .nil)) .nil) .nil)) .nil) .nil))) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 721810441219 true (.node 1025 false (.node 1180879921479503852550 true (.node 162298900584238812321398302813193 true (.node 4836884158379996202677255 true (.node 3139317302581665983992683252603231679397465009787794099216 true .nil .nil) (.node 142215397700612 true (.node 4836884158379996202677255 true (.node 3139317302581665983999327769989387966628350129309092940816 true .nil .nil) (.node 2757490373294885097419616353011617500171 true .nil (.node 14851843343784964 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 3139317302581665983999327769989387966628350129309092940816 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil) (.node 2115556639409325397581598123403025915201948206983652116777425418707275860025443849243363820733918116348333002313757242138345754676877365900532462992417705098030611067950 false (.node 653735872688933973765335883470157335912765797878222867143946940511486701198637795779842195453276220402358817074047047283601068172931942438650757625205640669649076009316532868547997038025568318641712909446009848982887877606907688504774543639852368311897290626598734494157197715722601953307089953346060855494647745806461504352158173419663243664799116922378326240973658907912151951762514188740991011046869586300805966590462414837077980284132506419506501280546166826270529952376997625600386621611860301497530567259380381473771649750210186410707410722724666870145082536561065855001271193165371677439259586150048398576876026393938903116342555464671889072994071747385809188876477886053868710658221635411560606647485414763248703790355439081158048177360407057725768913979267836639540281504435657751278270840200165062250796228091158196686892283814844198132424009585058062312308671268440621581313385664835788513088908441337196367563312217329643132205108487419056519228988874518190929621270838328116351841335567162064831755761322836592813503781916564546175165633406338777304297647192978740717801433901484516595325292033339497572035441516764182621068927582587157972451514576577145740201509404487830630514914302995729995444427368584130530040641076050374774485612255988596001479019194640569884554861161183413750407513395703460822977209440588444582128330875934985422147825806976533158986325688089610865369558040377689856499883934921693560045926218962766857551427269059945011865150353012414945299613617564 true .nil (.node 63154434900136108921241121762134907501761436408575520248605328126713173188579091479 false (.node 1889207979609066786011513117768714722936304647988535270975147207711260746669723805667717592105917434046184591526282589480791570504633121035705021871031938134131757 false (.node 13897990619627239123886756342180995423483923932693995589925670135412990073410049685408535884863775896109891370241957550207139311335958154970856500020471639631185263642754640933024456237051785283792292427305963811295741838555951151385150530 false (.node 33557506 true .nil (.node 319720211447957622988713303639400210984627151885 false (.node 182222120795117671308766853881022393228798748222377614642059556797103812635357712189221131398231163910322108857700756777207898380926651957711421916631090272774441930922064670766824040309118700168357566452256648213151903064558646157664785415059194869232947516788446543373360866524883839204503731056838521190971912913923524784779716599107533730533047518073376923150759151479564951881780331 true .nil (.node 11995055106 true .nil .nil)) .nil)) (.node 1688577 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044113693706 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 4803873794 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525445554265748619031542636141293734279808567587985208914350650247758190846411803 false (.node 33557506 true .nil (.node 19056809630868293225092488744223133537291 true .nil .nil)) (.node 11265 true (.node 215732242341683068330761689036263658569126730127355059199364395437075 true .nil .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil)) (.node 580825075180258309 false (.node 11297403165125994117843824706494024566967308 true .nil (.node 2801086444547 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 19286395848410464972631817511351328280211610229339655313034257 true .nil (.node 11265 true (.node 162298900584238812321810703451145 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 88951845712774809113026390624832057047354489263758285480178162741655724181425174 true .nil (.node 103755140594457574927713994692222953648611022316507286369582438142008620369316886 true .nil .nil))) (.node 65140977254970513622597774029394665914253475953900522511 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 1065508514819 true (.node 1025 false (.node 1180879921479503852550 true (.node 3139317302581665983992683252603231679397465009787794099216 true .nil .nil) (.node 18554336630111789909542731664705436828321715726223755397248017264178342442015321617016991064408595672223765007427689181981615201618314710856586881914968477571089029798147711571771182177055333189788389462592300969665992892273726 false (.node 1127510460758394683601734945581352234120645009720109634421303129078632667821514450464812831892096517548627529246647142942785996455374534715461194627798383500327256583078496685054518126208485929851881630285960929814931626690601389762172059106020348327531992847495575889237921878874629996452473976114146894753719495680932965047609017209041912922631996456643232908298460984049414877668541630451898076105165846430370719981101624307347632142694974974235366994169181924595518017903268310996335482278830557538503974659948840657499014088498991304194104258895892789618130290558480931769258325928670744028684756241168446706604348783791831597179669396165267097991910598875250045644167682001764490549890808747836062445259992014045141804211256701131158870725496422282517656404013781420100962857562462065154374250328028221671398131509289281909472206759735467778103142565464279585532186665038387943168082960153831568009175858730150252224274881880477330662838827644965426924005495021800295376580818073178273911251561938155775106045490554662178963657438879517337112128392919146158004474098103047981499272162551523125362802598652744673336059144237643767311584924483546295777369467963521334901353417998889786331810387374819014827162261593357800698886989383030797024357105454226765357361779930682397235088902976497535607160059313774385424776829334614230697950676898442501489969016579333317734033164151724563964999054160931741758210065197716883103756487170268260640314248414157717529544866121375852231642777215057413364671200799083409528015736612969134812673250757157666595451396326290523591636776717251177960482693283470359510572618070184394080391036686387783664635222968154554898717449329981125960461731769665499376306987499505257424096732 true .nil (.node 63154434900136108921241121762134907501761436408575520248605328126713173188579507223 false (.node 1889207979609066786011513117768714722936304647988535270975147207711260746669723805667717592105917434046184591526282589480791570504633121035705021871031938134752301 false (.node 233169590591460030265098870692140471314801264346376625915230391806572983667456260142831054784110698784629207255085294082656020968374618532907533205847457119966555504151441445935792835571565004891804589188076452950291900705690320552237368560585796 true .nil (.node 2429953 true (.node 17213426691 true .nil .nil) .nil)) (.node 6901646338 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233813026322835781798082822798871438974977353139805814755890738481893587030289933836225566 true .nil .nil)) .nil) .nil)) .nil)) .nil)) (.node 142215397680132 true (.node 4836884158379996202677255 true (.node 3139317302581665983999327769989387966628350129309092940816 true .nil .nil) (.node 2757490373294885097419616353011617500171 true .nil (.node 13162546731410436 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 3139317302581665983999327769989387966628350129309092940816 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 1477909152771 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 659790778130837986697683518805477582054800859635374589358219492131536207456139831803187905456325747854090507835888642574987478749127465010607577965493845735813586699470214507706494067308126653827715909611970318973941176241311939072381013532063931018778872072784970578552218926507197953951251923223020437057935105111 true .nil .nil)) (.node 82621019951492927819475472058929174790488325639100457368906871853058703445105017571527057585692465981942661229969189894399951632974996073417325640654176113826385867344033131844038976395910367172583219411104754163045121638077752855484675159856484798731334288077498220313341780860407386627004387710126693994211019981693619412268242718701297652276461522963157695454246204518 true .nil .nil)) (.node 20464743714060796452848687555700651239189121644345045362740598673974406900964608853435521018989550011914552240960841472347830498431990106076151047756397583471849150636939068758529650582314193424073800384338850148525877292606667778302843172024696240012871487496821376623763452203260006453649941482409183009695007434708056 false (.node 1059555595677521928771189287885637964297071999096935755523225288732742276630224214152295449 true .nil (.node 33630884484099 true .nil .nil)) (.node 2773744894594849724375244997640 false (.node 33557506 true .nil (.node 206212958211 false (.node 45307028921396332498769908584484065346882061334390425092130182671976824917779580399021717493187171630189597 true .nil (.node 31088346240855871640067779702304648388185911027384490011267838485137702556968903051282617699583719110951586181141229693705957498147364140767725926439218236129849198974234352880352882807229385781 true .nil (.node 421210336321023295922283266799861190320432740335894875636517976387752971912028674581359341543361431119710278512144689017693275299464372419811985487326946505660075120014896725022689162863837779850817183488060113530494226249854964300652796201453928306359530753408940684242440797208488971343 true .nil (.node 120423439544472098721628206478387086560288957133108841241900642008618569317095306570044145352093025487854350779023102344933014731083472978120401832006193948670607384041594686878524571104323515950832847821978540625668751514677513235052730502528354936494500426995935151223220006607577703362309143535908700349586203658778653850762746160867606082503146853813186301497507996423205422267482770539 true .nil .nil)))) (.node 6184288298753355439169050180064312573029109817946233676617991891024086036 false (.node 33557506 true .nil (.node 206212958211 false (.node 13963441285544470017913920066426069224468629073376017040751500614260510033259160121068196646947631859855063301643409820705 true .nil (.node 171053709652709449981073323109092121008974371799713200261646961981863411111211659067454634909484668473505106355037591409615624338415807319669891793491221303061523758062469727679666452333100600409975876323341231983675 true .nil (.node 47700710712419325391934951534396216000818328881635332652015029388714669927894523934045878236457289131122251721932811816202403866499460250406034855379771427487808364858022896549454404235094392515305394549391017465733313880703401692376107863115313277929890775608277096937578911109708349890454899208199169273473036979287 true .nil .nil))) (.node 103755140594457574927714016155954153643978074972426210509265420356817481988310038 false (.node 33557506 true .nil (.node 206212958211 false (.node 4430144128587878824218344098514185180803580391814901237764479791183516523696796658645561023464897545066513083609042025840552899707407397 true .nil (.node 1132156789448177447743192660283721855667334585182232893601553968204195776540326089176946806127781906597981475510022824453995577325686635444460841139755328659723757485458893447431566390335831568387026022032644743493667056329234321355312193 true .nil .nil)) (.node 1740722404863583137398442550978610259301264246010159046081077703427110795918937830720536 false (.node 33557506 true .nil (.node 2636779535326677901515261870314227513714069356038824949057048239023164637094457073796029346401384225007979213599023817744054510975590669393252783374092990417964 true .nil .nil)) .nil))) .nil))) .nil))) .nil)))))) .nil) .nil)
def atlas38Trie_1 : WordTrie := (.node 79262014798973390169418237960 false (.node 2405840192515 false (.node 62655760169122939625712550789131028656823875315685213565868312772117935707428913692873234135002923102015271706362006403823297658255960209805978341559004953869523267578186438214280587212477202357145437858455921209844487749422264275652527449859570170687078869237776176894999263573412342772837567471965917419872094120263914558701274202672625033941091425 false (.node 33557506 true .nil (.node 489969798368694168223965944428612934458141495156220879493652424403417457029574557452314709844010468380 false (.node 33557506 true .nil (.node 19056809630868293225092488744223131810827 true (.node 4836884158379996202677255 true .nil (.node 149436785732746244 true .nil .nil)) .nil)) .nil)) (.node 5116136799290843471883813821184884171220864467981 false (.node 33557506 true .nil (.node 206212958211 false (.node 13963441285544470017913920066426069224468629073376017040751500614260510033259160121068196646947631859855063301643409820705 true .nil (.node 171053709652709449981073323109092121008974371799713200261646961981863411111211659067454634909484668473505106355037591409615624338415807319669891793491221303061523758062469727679666452333100600409975876323341231983675 true .nil (.node 47700710712419325391934951534396216000818328881635332652015029388714669927894523934045878236457289131122251721932811816202403866499460250406034855379771427487808364858022896549454404235094392515305394549391017465733313880703401692376107863115313277929890775608277096937578911109708349890454899208199169273473036979287 true .nil .nil))) (.node 103755140594457574927714016155954153643978074972426210509265420356817481988310038 false (.node 33557506 true .nil (.node 206212958211 false (.node 4430144128587878824218344098514185180803580391814901237764479791183516523696796658645561023464897545066513083609042025840552899707407397 true .nil (.node 1132156789448177447743192660283721855667334585182232893601553968204195776540326089176946806127781906597981475510022824453995577325686635444460841139755328659723757485458893447431566390335831568387026022032644743493667056329234321355312193 true .nil .nil)) (.node 1740722404863583137398442550978610259301264246010159046081077703427110795918937830720536 false (.node 33557506 true .nil (.node 2636779535326677901515261870314227513714069356038824949057048239023164637094457073796029346401384225007979213599023817744054510975590669393252783374092990417964 true .nil (.node 29204475782435784830091350467480272293599906790272754986878348967491716474183397473977955779610 false (.node 33557506 true .nil (.node 489969798368694168223965944428612934458141495156220879493652424403417457029574557452314709844010468380 false (.node 33557506 true .nil (.node 19056809630868293225092488744223131505675 true (.node 1025 false (.node 1180879921479503852550 true .nil (.node 120568933802668023720583754565339090838225831364476248707718529887682590033613840243461115277924052618426042130442895048594343076276971654272004446853363671825774652721774117350845776033300927465046109447340048845240450750633582270655960109344353365617455288363567687636484983078624416358589316521856142629344764326364325564489003774556120085065783342898295702825516456709602384946125112627848519401749715169243385952076590546795703231612571231261740563162411189621408087388578653379207632105388720547788769778716019250472144422618827982659801480297907846000631250915665706966240134548792929827408977443316818556751215102547891604042108842331184307663610003094101877512917630186410627182636537025763487930829413762088312717552202231826971196768268030811168681961694135734274580206538907545565854543342470600929035382877475566324866834752122414233391623129192866004207 true .nil (.node 2815100480343689717131744509550205055873986077408725369315364722703258154695339433734078421768116303035331825426775591950041826312873611562598879565751150085248495375004536259295168133448872910178409826484327662978731269022866022087604810747056742418845248688544786427260224834272728740380350699726441858636878593818414456988295827268791886420914875057167066831126188358358232270986566886812272750245091342830724999208269791317949161618032092235147131931830532321503103244482831220373341456230092263223047367481751547633529120069013275918186750039507624839341172900879258399195292533045107120880525901732830049402938385112893650928395545243779331137836218797285548343726259960557068993517103975640409009247792445313857212563629242651062191901551904329438606101761452911705240403556228653175912639103767973773228003540048213653009337828851084625444089560157676966576621315907697433874733741302 true .nil .nil))) .nil) .nil)) .nil)) .nil))) .nil))) .nil))) .nil)) (.node 3130184583250026990245613929480 false (.node 66919930963410463050028235433385443404930060 false (.node 1025 false (.node 135173243670196633619961308213817388284481138360033224727730747877450125681820405891419244266688711183852858212819966225780281710285246403665366146059167895401871847190928971253720190085961872882146918333664874213847729632979028365325727247846761425136562655697484747195695421602323962133553768456521128943613297922359581227126469875095129155973399520024553306362990957276650842347750373032256982693915960033642543019458757639562075724506343829988856549822858768079331944169290382675341716119154587355033097778111359621990240949394 true .nil (.node 3149809141238388305047243146152009792941712946690523293639041026396869833509002396385034844444470567622934937992275466303899983619805828370910630880417660930278219509836048955091820993119626071094727602821635180422639215834139455623263990928586055333988939445449821434395611268845897236474799831856556188938190115036193114999729295461897096639119745901669914811479649291014731421994784192226444473409553746838788602974954244349239917411022165789106286080923426047069986504259302241505121264609370815592434878677466368980928429307952261315601030932519203993 true .nil (.node 2772033004222311634604747254397999899719972867830676950557956662278627484743732981168652768993720072575153327523032226555733347235400472761743760297143492900659837861488773371337761465971237389450010272024607777771500867099192385000374598285658278735592748308448880619884530188009593527187530965982719292678550412108209758982282104125558538525903292003148266847859720495523539797128647974878014768594222386555269027753836993111803973654305304306159666637424097358271148110816922120683194367498545776690407887614801948517218291450459887336535961450852809849326527188133222873977784152500661061558527281128001912149420535713279688493099781815615349739130421337002082256579123236897774680299351204081052212534116879557 true .nil .nil))) (.node 2445942398557023087622 false (.node 63154434900136108921241121762134907501761436408575520248605328126713173188578810903 false (.node 112605570531431841016501970158142728980559387683185057102152538759187504450662362913353299624080505016218697519687976439619313448258909438091662728788644907 false (.node 828572736333756196199170444191106038432900094160056554868533511103691023026597884306000556946809680867366923283954993690641957855869737917924852518410982702663764720807917850540546039890916026844733916372239472149934112882491917376 false (.node 33557506 true .nil (.node 319720211447957622988713303639400210985230400525 false (.node 39206900268434299883347770474393144009369475638988739438598219469413347356758104013498394897895129772305552651767081585896251469952937198351108420483876329119864502796269803749688291365574994843003696433810076838686259869019395090576492864455883169706506209510125729539804851352979073010166710391894408578895068683147205607644170840224599135816874683310992311452773 false (.node 33557506 true .nil (.node 33670468160340089643965702881361423798037145581890488907620360296727721276973542052187479542704658079589678361631 true .nil .nil)) (.node 8353315842 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 19882885907459 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 22526217161299963792243390201827995907865335506886245468355650814903848840554746866384615171021545913957901251189097880467951438201182248625597783492857549815590437311827299655189260831408763110134888712201292976701476116637295237922151421659659221061340231 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 3402570754 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525445554265748619031542636141293734279808567587985208914350650247758190846411803 false (.node 33557506 true .nil (.node 19056809630868293225092488744223132451851 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068330761689036263658569126730127355059199364395437075 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666291625559604602857219544104836614821497872 true .nil (.node 1637041892743899154061548239663184056027988499049414329634511578171122954100776307857720258311224291160975997962674704308055204580503997533928271383593 true .nil .nil)) .nil) (.node 16470211552221529221396842822449605422469467536728734683598664223703863498406454901789660039670152008212250798713129884531013149623339453478 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 9950001411075 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525514319968179531560753250099009036212183547351344793140239296071969174382578715 false (.node 257526868307882357561730854876500094102542415044012700710360821066731457043346535484440 true .nil (.node 34249561156611 true .nil .nil)) (.node 11265 true (.node 1018766710508675825347905794414763884707650531623533221274409081377174486006190419908494361 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258310281484653450969407468009617052725818314707248175677777807402675042561544249293439577378939146314880165006637019851074812013851579047133691086364544694446805356874563287187054700196409487170620438295031979325032170171527147784444578888 true .nil .nil)) (.node 877678079964010415909651034257674650644710287870349267471297280423387460465643810454484172689672052695597241562542965680660739880121575989830842679816381141074151446685822604276257892023002853187139580362594508489939255337253301571816513 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 19056809630868293225092479312474713097227 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 67703388249882910177363975 false (.node 8064375814274646932100151391903083098207021502133390391852685754176061266446219859774511360852143628280104420678723225484421959710813062011275417775866608520017152362937004444347883960518867687048030015243718777884564816406797714741155822219815522242306608827817969159979511271913200536829899088805779888908976356564017546713857249052500307572451160384161134461439584742783145545866310450404479839486507157697083540612736607518011087653365059355714050994424500692838792491465569045222951104954373643100484507907649359516816 true .nil (.node 187886829754199197098588151938087487770971988507340017406660607370091007999198287546285765940963664277175352433799633418329021372770010326058407135899817851673660999189268586918396954530289803291083456673536301034883984613676016884029022531939260147735140715556917062528116693000720006959787781113785217040282215753559765533059031976057962325775228365917636163027559079231920268590960334227634872762899382563125792472769106013383281867912706483985298981620658419996286969602433663266378545688976994477037567642003292128431184409194307729871970776215 true .nil .nil)) .nil)) (.node 8064375814274646932100151391903083098207021502133390391852685754176061266446219859774511360852143628280104420678723225484421959710813062011275417775866608520017152362937004444347883960518867687048030015243718777884564816406797714741155822219815522242306608827817969159979511271913200536829899088805779888908976356564017546713857249052500307572451160384161134461439584742783145545866310450404479839486507157697083540612736607518011087653365059355714050994424500692838792491465569045222951104954373643100484507907649359516816 true .nil (.node 187886829754199197098588151938087487770971988507340017406660607370091007999198287546285765940963664277175352433799633418329021372770010326058407135899817851673660999189268586918396954530289803291083456673536301034883984613676016884029022531939260147735140715556917062528116693000720006959787781113785217040282215753559765533059031976057962325775228365917636163027559079231920268590960334227634872762899382563125792472769106013383281867912706483985298981620658419996286969602433663266378545688976994477037567642003292128431184409194307729871970776215 true .nil (.node 17189038833295117855973743437200689941463571046975847713407544059644395971207842327600851258012456368112442443830650784275907850831348450226313150662082652332207568566470223761205771546604169360320274782823674305165156283491769931981929148493635002196479369252067537456455736516923921993561566287676072853812145967911001033006642715415002369170657211879355157348245618968616972477099711221045533703485869278690106005907987841742391349984464220988028357433679679345687907012555820563347955461068422967283006960271948669918392390594180772381641663057110190535156121518772334024216148723666578463908 true .nil .nil)))) .nil)) (.node 967304803755756011387059207 true (.node 4836884158379996202677255 true (.node 2049 false (.node 45683079262113696260297496988359313352910963725 false (.node 316020439017560136778749487460328278464449897778409640009914717202 false (.node 63154434900136108921241121762134907501761436408575520248605328126713173188578950167 false (.node 112605570531431841016501970158142728980559387683185057102152538759187504450662362913353299624080505016218697519687976439619313448258909438091662728788843563 false (.node 828572736333756196199170444191106038432900094160056554868533511103691023026597884306000556946809680867366923283954993690641957855869737917924852518410982702663764720807917850540546039890916026844733916372239472149934112882491917376 false (.node 33557506 true .nil (.node 319720211447957622988713303639400210985230740493 false (.node 657782634493980230951700348367316245964297716602052103129081065253753121887359770784929486855284537538001074838069109456203964501717937211171389809876817690931056654145622491786130396911186652679959103868461362099236538054670099623941385309435074408930711282292633551646886588996822151371337096254257141920375608631996228275857505327349588215013043006840113183580785478759 true .nil (.node 10090263554 true .nil .nil)) .nil)) (.node 23698041943043 true (.node 1025 false (.node 33557506 true .nil (.node 430533571248138029951258310281484653450969407468009617052725818314707248175677777807402675042561544249293439577378939146314880165006637019851074812013851579047133691086364544694446805356874563287187054700196409487170620438295031979325032170171527147784444578888 true .nil .nil)) .nil) .nil)) (.node 4065469442 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525445554265748619031542636141293734279808567587985208914350650247758190846411803 false (.node 33557506 true .nil (.node 19056809630868293225092488744223132957707 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068330761689036263658569126730127355059199364395437075 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 11737278393347 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525514319968179531560753250099009036212183547351344793140239296071969174382918683 false (.node 257526868307882357561730854876500094102542415044012700710360821066731457043346535484440 true .nil (.node 41364099619843 true .nil .nil)) (.node 11265 true (.node 1018766710508675825347905794414763884707650531623533221274409081377174486006190419908494361 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258310281484653450969407468009617052725818314707248175677777807402675042561544249293439577378939146314880165006637019851074812013851579047133691086364544694446805356874563287187054700196409487170620438295031979325032170171527147784444578888 true .nil .nil)) (.node 877678079964010415909651034257674650644710287870349267471297280423387460465643810454484172689672052695597241562542965680660739880121575989830842679816381141074151446685822604276257892023002853187139580362594508489939255337253301571816513 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685799507047742684856147247342296407797140498 true .nil .nil)) (.node 57727598159203405604986100742720620756311822185898384505183688018237002020717488091437685593683328189502745932862274698208909601582984733635654912303087380378284896033109150677280144682054733972300880007097425286956417220905590653069405910078832002983942664245804934320712536931731077957253993671627136290624660809970755342785895097578785200532977306909665245013751313475345083180401414421104669990190358251397965228817524 true .nil .nil)) .nil) .nil) .nil))) .nil)
def atlas38Trie_2 : WordTrie := (.node 79262014798973390169418237960 false (.node 967304803755756011387059207 false (.node 1025 false (.node 485230999400633053302331623884252856954205956501630760289583626653987425395212163408476278258406713510214036434560879324062704754464984735785551043292053585160567552731258346998834059105716820270039717246676134688950401865384810923935745972677209855639611309866261394173749366140598908726158676849228860379724573438902064630585301065454657880842600608894488622907347997072479629679582551154117175462737589845105 true .nil (.node 11271922571468023823949706171656175945704079549353687752879761044920866035073475304800532797365478361946008465715232807187371614807572165530519512895524161010254041811535828826184699941225177795436756899482433241204059610119780401755496485872888848854352371623537766747051281083964258111236167342612385682577492166019142819204331401433678046934427592090906489344204439495709078549059817752272325447980123242435154020099164322722763256952 true .nil (.node 189366681471641796242202026653451270795843724413005434206530924731727139351679030699666555442848892513358970362356995977766853253749621748081300622758591126189946012596006143342117748080718594353755111264020908086114729403643948716313195111555521081855116995223750720006521578023660260831212676327885675043460622449026612847868541342642472439357226464029470026743219388529907455341828295696555304662852655236128502436592482835098455988445906042 false (.node 157164307503854622604886024895630122367187159303186465666092501721553308106572567908650593404010789397649411374633441500179171900714763754327878408342570 true .nil (.node 19056809630868293225092479312475084391435 true (.node 4836884158379996202677255 true (.node 19705814087964809140263407440870968946104167686685644528664849404647686992263020738997713808794763341209614038338592 true .nil .nil) (.node 17734603794463706554679690334268220576367735093704478146743697679887110312915818850557708675845147 true .nil .nil)) .nil)) (.node 641922585197252587762939230494883165053771118377839663188615332221834986671651388726229030176163730686131067718033974830633065140890644842982653127570565026605175489989496120309650500542862297159591371293323025909704119818926175393600532087657944237285887082985531378624507948298641656580944110760508878158627197200768463080571869087429532728170178989883414384507166012312616806004741678376198158245115509236698330174737240600724624295909666634822689460384146800876413295990289544428169663585674648520577813121676804539200985750884998806633110705278104 true .nil .nil)))) (.node 165389461412463390381823624217609 false (.node 274104037226129256652915652335146776186593913869 false (.node 299848339855593844228403455025871860955920087274098869420108121084291172188225494558715015396395405282333 true .nil (.node 2068388866 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044111352842 true (.node 4836884158379996202677255 true (.node 19705814087964809140196657846003845051258573706372801247721858352290684647881062987140757872207119986998545982950432 true .nil .nil) (.node 913406653707492732852506700437613728994035792127722648232743759589106708 true (.node 4836884158379996202677255 true (.node 19705814087964809140263407440870968946104167686685644528664849404647686992263020738997713808794763341209614038338592 true .nil .nil) (.node 17734603794463706554679690334268220576367735093704478146743697679887110312915818850557708675845147 true .nil .nil)) (.node 98052548436810756 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640939442018042721399202197558184601864545809223903441357845 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949973425568340106613180029574747030479350535513443346 true (.node 4836884158379996202677255 true (.node 12858643671374503870627322298333903677397168055098957503908881 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) (.node 67401325169167181824949090058711413627161579838868015095656938177009783044689092130710552 true .nil (.node 1539460335363587325314973528427302800308850207434590239969280748150991072830922180574817762645535213380512807662623 true .nil (.node 325942690993736531716537354340522803187671894953956272519201925275626948036015373274614710126493323949520291352097259335834872111233611192304862922696100152206541374266377363279752415914244985188146009363247555152955 true .nil .nil)))) .nil) (.node 655078011116546697325919131807901077309268235502608982938576375580114676950037 true .nil (.node 14210876054256718440473572451678516254997512119981757085437843483633397752077489969774827424246648550428 true .nil (.node 1304469504856216850563908733519521474786245390245583515713878713235691457537594506576734677428046287768174476122091804880195894961752167607469125180457 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 4810989767569534123887390799162043564298051452921194690702702524826106514415433290580681352305520806300043185183 true .nil (.node 492921039141127649350015634800743669203308056172023872325690563312417066046018050229854838358477446994389737995935630862587080559777166035412871364690487431352515690124555721379017029815551224732554359017229950002214057912823825698548985456366155741085430289391180600281652428923821688409597535925735070070401555513971122645679905078779602167426597322717379574940645816536167 true .nil .nil)) .nil) (.node 4158842983050595348446945316883177428213945066072659810013264468449216672350939369953035069739630903374628099155827792694353368373929928435211301502433830213924680381968353408872087391287227500186678545029448054699992419063428811221232879849155629797866396954572539442474428518381225354309243373337382536847941175428085506259668772187643782125133024126236039842916 true .nil .nil)) (.node 17734603794463706554679690334268220576367735093704478146743697679887110312915818850557708675845147 true .nil .nil)) (.node 755742681686137696462715274092501409714119701433793396372786470420830756190671838095379103391740998911430951934849362069318881902878173731957841995292608221106674670193590929400044395287540000692164168972213467192757308 true .nil (.node 10862034695630980520001183791826446548233364096141834705599109162259856847840678713526801552205897788383872306837990389490983282259091373673869381259615604842449871265322283652956340186488051786054402099814478095300004191323369104569826020418 true .nil .nil)))))) (.node 1394503176053643733482953008916771653014536585348564108302012948133282919362168905677737215578791391083805326645419538154259491 false (.node 33557506 true .nil (.node 102554495833039961970151672404314541406410228373271590572662605890855515215533628865692338781234203 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092479312474713385995 true (.node 4836884158379996202677255 true (.node 19705814087964809140079846054971515735898345508811698643816085214951053143607326967477253080845316712142199595207712 true .nil .nil) (.node 17551042408564253344473868156394274691518970904007844298088003908366649584966372221490294232714267 true .nil (.node 20764123893986308 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140079846054971515735898345508811698643816085214951053143607326967477253080845316712142199595207712 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil)) (.node 16390940907486068151015483816248329 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 11153095522976976829148776836403551208176652 true (.node 4836884158379996202677255 true (.node 187117892657617687226331956084672585829312276464654 false (.node 316020439017560136778749487460328278464449897778409640009914823698 false (.node 63154434900136108921241121762134907501761436408575520248605328126713173188579111959 false (.node 112605570531431841016501970158142728980559387683185057102152538759187504450662362913353299624080505016218697519687976439619313448258909438091662728789070891 false (.node 828572736333756196199170444191106038432900094160056554868533511103691023026597884306000556946809680867366923283954993690641957855869737917924852518410982702663764720807917850540546039890916026844733916372239472149934112882491917376 false (.node 33557506 true .nil (.node 319720211447957622988713303639400210985231164429 false (.node 657782634493980230951700348367316245964297716602052103129081065253753121887359770784929486855284537538001074838069109456203964501717937211171389809876817690931056654145622491786130396911186652679959103868461362099236538054670099623941385309435074408930711282292633551646886588996822151371337096254257141920375608631996228275857505327349588215013043006840113183580785478759 true .nil (.node 12162884610 true .nil .nil)) .nil)) (.node 28715956677635 true (.node 17213426691 true .nil .nil) .nil)) (.node 4879391746 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525445554265748619031542636141293734279808567587985208914350650247758190846411803 false (.node 33557506 true .nil (.node 19056809630868293225092488744223133592587 true .nil .nil)) (.node 11265 true (.node 215732242341683068330761689036263658569126730127355059199364395437075 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 14074403501059 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208482051419511873158457774043313953527564365122407725692395328967153998000461918157973520602509618059381708512797081644343728592505316151284127582574054107722441604205619 true .nil (.node 11265 true (.node 1018766710508675825347905794414763884707650531623533221274409081377174486006190419908494361 false (.node 4836884158379996219444231 true .nil (.node 877678079964010415909651034257674650644710287870349267471297280423387460465643810454484172689672052695597241562542965680660739880121575989830842679816381141074151446685822604276257892023002853187139580362594508489939255337253301571816513 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685799507047742684856147247342296407797140498 true .nil .nil)) .nil) (.node 165389461412463390381823624217609 false (.node 274104037226129256652915652335146776186593983501 false (.node 299848339855593844228403455025871860955920087274098869420108121084291172188225494558715015396395405282333 true .nil (.node 2454371330 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044111580170 true (.node 4836884158379996202677255 true (.node 19705814087964809140196657846003845051258573706372801247721858352290684647881062987140757872207119986998545982950432 true .nil .nil) (.node 913406653707492732852506700437613728994035792127722648232743759589532692 true (.node 4836884158379996202677255 true (.node 19705814087964809140263407440870968946104167686685644528664849404647686992263020738997713808794763341209614038338592 true .nil .nil) (.node 17734603794463706554679690334268220576367735093704478146743697679887110312915818850557708675845147 true .nil .nil)) (.node 118465189710240772 true .nil .nil))) (.node 11265 true (.node 3619386427930762640939442018042721399202197558184601864545809223903441357845 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949973425568340106613180029574747030479350535513443346 true (.node 4836884158379996202677255 true (.node 12858643671374503870627322298333903677397168055098957503908881 true .nil .nil) .nil) (.node 67401325169167181824949090058711413627161579838868015095656938177009783044689092130710552 true .nil (.node 1539460335363587325314973528427302800308850207434590239969280748150991072830922180574817762645535213380512807662623 true .nil (.node 325942690993736531716537354340522803187671894953956272519201925275626948036015373274614710126493323949520291352097259335834872111233611192304862922696100152206541374266377363279752415914244985188146009363247555152955 true .nil .nil)))) .nil) (.node 655078011116546697325919131807901077309268235502608982938576375580114676950037 true .nil (.node 14210876054256718440473572451678516254997512119981757085437843483633397752077489969774827424246648550428 true .nil (.node 1304469504856216850563908733519521474786245390245583515713878713235691457537594506576734677428046287768174476122091804880195894961752167607469125180457 true (.node 4836884158379996202677255 true .nil .nil) (.node 755742681686137696462715274092501409714119701433793396372786470420830756190671838095379103391740998911430951934849362069318881902878173731957841995292608221106674670193590929400044395287540000692164168972213467192757308 true .nil (.node 10862034695630980520001183791826446548233364096141834705599109162259856847840678713526801552205897788383872306837990389490983282259091373673869381259615604842449871265322283652956340186488051786054402099814478095300004191323369104569826020418 true .nil .nil)))))) (.node 23395880997338008503689934948446604045301931432310351018745013865928510157027572230565502310006602268443177613256235510444592612772901 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092479312474713416715 true (.node 4836884158379996202677255 true (.node 19705814087964809140079846054971515735898345508811698643816085214951053143607326967477253080845316712142199595207712 true .nil .nil) (.node 17551042408564253344473868156394274691518970904007844298088003908366649584966372221490294232714267 true .nil (.node 24002323462738948 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140079846054971515735898345508811698643816085214951053143607326967477253080845316712142199595207712 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil)) (.node 22760721584289852633144340374566557807931866686130958515444136520737250698701934049943975483242584077847557147193435781339376459746226381200312543345948596524617671144263617179053436423417692936208438817392565657437446770395621670682354830358065181149661169825723351098467833621025561620037209213781553953998804482448266681664603387736112321373373536 true .nil (.node 529018098542361814576503987294499569964968510460840270135876019542810052006259871384736677298951526408391773047893682156770505759785395275964109764973896310054473845064381292841399851399187488938196694112611706674313402501312718947153012346449640438193796060991403310621367489429897303417288254093476990142576785527719744593876068519395522770082965293191681126963555376051303 true .nil .nil))) .nil) (.node 194960502427599096049937390309254264620148280639375991829424711086174657696443022971117081337903509391244387511943062053289130668065016607511958537738917981088767614471089911572373810585589719740212146593987045370854345196004423379757562005714364758116613966695544223999380950456590303053041755821901643570539021979424079544499325442425949 true .nil (.node 4494260700204443735610139934417727095827294820619030026802752220065376982775145834220798733308852844613104978627282673896932725300874515790559575646321042407846078645678249648099997913774361792786512422558261837676812069052185922721786105451482705568087579084301392388768010883825033203326485200279650154860469596722931899252757161231341971214837455018375170241636 true .nil (.node 75545621602156869870898934419032170422185866326565789314022534194740317546015377129459374735217953481106098094487663778257418095671187903282836294305262871001740905659629822066448970871799230366299403580811553648189210750161645142647512055481737247795004463454909307228906209431941590930444927506216883229309231632239957700978674132405310375442154989657139422933821686886 false (.node 157164307503854622604886024895630122367186778839288056305109583625696628233974133048077670256191734816512023156771372933611330781477025421797987234876458 true .nil (.node 19056809630868293225092479312475083727883 true (.node 4836884158379996202677255 true (.node 19705814087964809140263407440870968946104167686685644528664849404647686992263020738997713808794763341209614038338592 true .nil .nil) (.node 17734603794463706554679690334268220576367735093704478146743697679887110312915818850557708675845147 true .nil .nil)) .nil)) (.node 253407684308880451814114862936696605068599375723506642421908989407158602303148778368705964896736992095479783892417505744610206651065266626602198394826454030555127660457926352014815176028896982341258568309032042360596772176242262102979170871187787947413460161728234123293187881355178010397795970071673995178114936044640634726722283691610121964307517736632059566024429576003840913256354495995489166108514379624635228976964273910533541010311231407206135442336764111604933750113176708 true .nil .nil))))) .nil) .nil)) .nil)
def atlas38Trie_3 : WordTrie := (.node 79262014798973390169418237960 false (.node 5319164436398119274639115086537176827923021198336284279121796938770 false (.node 3224385399860591509667879382985637385726731149117875031056 true .nil (.node 4897508748291 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194412817993500492695243442990693399740204170869388169186325 true .nil (.node 11265 true (.node 187117892657617687226331956084672585829312276464654 false (.node 66919930963410463050028235433385443404930060 false (.node 51379455046511185713946751827205951691873409633568822467735792180252810539735541853963864558975127785114649785140176266219319272237173798 true .nil (.node 2445942398557023611910 false (.node 63154434900136108921241121762134907501761436408575520248605328126713173188579578903 false (.node 112605570531431841016501970158142728980559387683185057102152538759187504450662362913353299624080505016218697519687976439619313448258909438091662728789769259 false (.node 13901143769182475794971861563010131285693066386143607393245238319025022690578206450144781440016926526802882223190342263426537305610823460912415522469525033574853756094174132288774457669194514620235899377502998027985428997597949515031120962 true .nil (.node 42635795923971 true .nil .nil)) (.node 7228900354 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233813026322835781798082822798871438974977353139805814755890738481893587030289933836225566 true .nil .nil)) .nil) .nil)) (.node 20604666967043 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 19056809630868293225092479312474713097227 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 157164307529391619788961301597248783800961334471903910215321391430452604085775822472822935670558518735696048107034660683577473699172728422058425646582826 true .nil (.node 183319465614985956486029195718921199044010760605152006247141687088433989518727143538520882606306954442540412719106358335759123007614117466719149277318186 true .nil .nil))) (.node 192282346835862981471848191012858451989731762028984157420918718455114036334901768710522102691295933415110554327493261862323096611 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 4572474783339880152641838056755366763239064570672906282492445844418566140945772118002677437485011224928213322665343722716612287669498877369108691824604205538703764136288210220518422092570149257063873682631139667429268888037487092295540575352997793032037107694349049960517116181262113190219168780533456720742930621425228331035400948231895476366568408822266092768969762691811013122678846702275148373738580517347780206300772473357976726430882283794167814618974382466608421940038232775653411240424254604248679249866327988024867643174605057794778133198117673659088027 true (.node 4836884158379996202677255 true (.node 19705814087964809140196657846003845051258573706372801247721858352290684647881062987140757872207119986998545982950432 true .nil .nil) (.node 913406653707492732852506700437613728994035792127722648232743759590859796 true .nil .nil)) (.node 310383722207908354350335371060317346057227 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 187117892657617703451883402158277346462972468495374 true (.node 4836884158379996202677255 true (.node 45683079262113693170694299799220247915456068621 true (.node 4836884158379996202677255 true (.node 187117892657617687226331956084672585829312276464654 false (.node 316020439017560136778749487460328278464449897778409640009914962962 false (.node 63154434900136108921241121762134907501761436408575520248605328126713173188579310615 false (.node 112605570531431841016501970158142728980559387683185057102152538759187504450662362913353299624080505016218697519687976439619313448258909438091662728789369899 false (.node 828572736333756196199170444191106038432900094160056554868533511103691023026597884306000556946809680867366923283954993690641957855869737917924852518410982702663764720807917850540546039890916026844733916372239472149934112882491917376 false (.node 33557506 true .nil (.node 378307309121522316082849834939483955058848507118863576593070617705925912304709882252818369009002800511741964383450203269915941616179834502070980432313082803744742094554848849950306610458304063000568970238269675507034463582626576891204313088119385852778423341265831045263694928031126198497368466877142489180053475811215749177400855489678787994072991557158607057883554339611920681694471295363916503258998429654264133454964 true .nil .nil)) (.node 34421410194435 true .nil .nil)) (.node 5810826242 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 430100999613400620630937560156185983193901619751891499458952777074226854761186358947092683599473224453149 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 16789636754435 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208482051419511873158457774043313953527564365122407725692395328967153998000462169731916597911541272212424227070999971500690346335632269714629622848664574879805655253781555 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685799507047742684856147247342296407797140498 true .nil .nil)) .nil) (.node 165389461412463390381823624217609 false (.node 274104037226129256652915652335146776186594077709 false (.node 299848339855593844228403455025871860955920087274098869420108121084291172188225494558715015396395405282333 true .nil (.node 2890718210 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044111877130 true (.node 4836884158379996202677255 true (.node 19705814087964809140196657846003845051258573706372801247721858352290684647881062987140757872207119986998545982950432 true .nil .nil) (.node 913406653707492732852506700437613728994035792127722648232743759590040596 true (.node 4836884158379996202677255 true .nil .nil) (.node 141834761683819524 true .nil .nil))) (.node 11265 true (.node 3619386427930762640939442018042721399202197558184601864545809223903441357845 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949973425568340106613180029574747030479350535513443346 true (.node 4836884158379996202677255 true .nil .nil) (.node 67401325169167181824949090058711413627161579838868015095656938177009783044689092130710552 true .nil (.node 1539460335363587325314973528427302800308850207434590239969280748150991072830922180574817762645535213380512807662623 true .nil (.node 325942690993736531716537354340522803187671894953956272519201925275626948036015373274614710126493323949520291352097259335834872111233611192304862922696100152206541374266377363279752415914244985188146009363247555152955 true .nil .nil)))) .nil) (.node 655078011116546697325919131807901077309268235502608982938576375580114676950037 true .nil (.node 14210876054256718440473572451678516254997512119981757085437843483633397752077489969774827424246648550428 true .nil (.node 1304469504856216850563908733519521474786245390245583515713878713235691457537594506576734677428046287768174476122091804880195894961752167607469125180457 true .nil .nil)))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092479312474713539595 true (.node 4836884158379996202677255 true (.node 19705814087964809140079846054971515735898345508811698643816085214951053143607326967477253080845316712142199595207712 true .nil .nil) (.node 17551042408564253344473868156394274691518970904007844298088003908366649584966372221490294232714267 true .nil (.node 35405737644334084 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140079846054971515735898345508811698643816085214951053143607326967477253080845316712142199595207712 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil)) .nil) (.node 166221357305396940014219405095945 false (.node 3224385399860591509667879382985637385726731149117875031056 true .nil (.node 5894310382595 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194412817993500492695243442990693399740204170869388169186325 true .nil (.node 11265 true (.node 187117892657617687226331956084672585829312276464654 false (.node 66919930963410463050028235433385443404930060 false (.node 51379455046511185713946751827205951691873409633568822467735792180252810539735541853963864558975127785114649785140176266219319272237173798 true .nil (.node 2445942398557024353286 false (.node 1059555595677521928771189287885637964297071999096935755523225288732742276630226448189791257 true .nil (.node 35521215513603 true .nil .nil)) .nil)) (.node 19056809630868293225092479312474713097227 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 157164307529391619788961301597248783800961334471903910215321391430452604085775822472822935670558518735696048107034660683577473699172728422058425646582826 true .nil (.node 183319465614985956486029195718921199044010760605152006247141687088433989518727143538520882606306954442540412719106358335759123007614117466719149277318186 true .nil .nil))) (.node 192282346835862981471848191012858451989731762028984157420918718455114036334901768710522102691295933415110554327493261862323096611 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 541818870918803034929532432020336335532741607324574412706587934493346235694522730469821374758352700691118809932102038552659372189023677208778295854514437400469450809177948417833821618234399077572780248204300238827678088639729448404613910107431253639853657102943877876810 true .nil (.node 12436648669524013702164330824209444784709583826680113391307961928103761054801920627657489003348891873127214632182139359816072086853208638031932687389799010255523197022164182479674943560654314718536148328789063823329517980816330119574002668527260907008119539019830917829447863224250003025725240401 true .nil .nil))) .nil) (.node 4715167884019672960162526888710175607333150267790532539298299984155723528683565037802720175977719900596774987450404670882583250585357805323450491311033901306749562285729462402879427278034683928495739045210821818683192498737911502465280106517347605138092084295 true .nil (.node 107759291607357777503929994818604860300074436660676760689989483741491607289912933668197783995399525540700479818465034663827994679986587933453215731037316678038094325057951910550923162605897751653273227029717355832825173378100577879899896566166356854449864145162429964080389187694507086 true .nil (.node 1812773568309328622003551063144552154059611753363290224039696559688099332035427122396259360345101851423461393676144379336621383177918464409561515207859122294557330358721449957440452293270014480225498436691346106945604666800805762253375496250038995362992345803533611587204828389747126375023696 false (.node 9367722720137514031224609905220873496960790257088854466102786643956379878614523137261781978319042466172614120238013439416096896316808598615229480 false (.node 33557506 true .nil (.node 139716131842842967511227212099566191292084679798750661251621432607229564043517383700031076672951061300815615141477438197690118966156341794569355984033170722250962540118748641293574911611984023176743289814023966125608819049296700913002506146850794541619885713845774464142474593464294339347287121 true .nil .nil)) (.node 19056809630868293225092479312475083279371 true (.node 1025 false (.node 1180879921479503852550 true (.node 19705814087964809140263407440870968946104167686685644528664849404647686992263020738997713808794763341209614038338592 true .nil .nil) (.node 146622087827402299704614719921364212038547130585375247282291997479779741114714830451747428276562945602881596554964840278791703645178638047462924576461899010872939207777584393805731373283445161115884446597396002996526962284137850204627064510378612889879054687466602354305492984203747851058515805655144858913275471584562976884922018620168507793834782881264415275354067102326829446498713006380788333477303304832376232601469695497548486664203039410733438598683904174253086385055000218484934602756731059074244188043154713541950261677752745829027168017149541679933834208910512397915609906164070554869331973319509620533888977426175454082348628850163222908708161024881180302989495717779815214456283018002496340848476883111074451007659175867461721221840683828554278085649132231553624005822029163233223425945156881677998658336962048950147039051366448736327819942302071348111787684744279655457546565333375176162485896942940568612232288668839008250398148125905522057265588452166649244172794278858507867550524820260274687528862994797980450317653003752063994909151150985696549 true .nil (.node 3418038425840589295708036668473060640102881441355227873577909010528289726194133361088637419401840683003660487131423912065446065837233189019744186636765817704784338810590029926366240204010230241032949806240645519704801380727858372078250525871660801433989134934352940416968719515245225140665747119175671719573736836042522067113963649057420851181998492823117700266002309024074777038375439538551716862098166800025602862996242796233838908326163906988507262837971775352125820286372501284323495460918955148258445334213431724060866486640054013893719014548384883394274948594791952936511355807216232168614545352577258799672103920679046216147080352677432374135029426952321891924794005205710087207166377494217465047672801394548957625945838807496517853040117456365910782539145996945894948248769847728660277146964122831436923488961141569171040181772643276390181003064375558821431864669137124417962814193842144672413360882678693920173795916394391318853230275805098247144489384587915677046255909191623328604166577183314853808605523943265009596498633784015538463624886436552620827630396755305665375778092 true .nil .nil))) (.node 1057064759401303920428734441653980051062568133694200405284386734955734629208792379531723801 false (.node 33557506 true .nil (.node 8327730407884297818614674335692297893290798652097622230745639360381934883804165345432226459559861499119735666601505172114975390801211702499947308542321367397961767918988981324051315284489633034273582089783189661837149801808399016440064081361937197543375832667694953926949178782454531151 false (.node 52915743696874784348046599578293460909516669615340387765954000968856595852662452824683451007257496121015944134790828079637405063084240705410713262561994933429897124135254904453819457967096188409088795889747506630774295304363001276219777329600445142374509905433280113817042297477429506696036479381667688726878860735407428080966601686780818400678318083679853598511028007868362505664997229810531665185903 true .nil (.node 11097197570 true .nil .nil)) .nil)) .nil)) .nil)) (.node 6042584143286808006114563595834233544285796226328074033636413908056303446288178473042179319064770024112475919222212299611340644051684913714327939454245512721855634414089580420063869825730088816633222110666765087814374357628355862221649504516207870807206350124513235798087429747595471779314381180759191470876859526440679924188802205193969424642022632536555479261533127340927464747208145228480036998254 true .nil (.node 817038296133285049417038547547824366218591761539002261945576234397053823658893514467281960396037032861750475064195699305797736983537377390222268380469866274450170847329296193439490585893510182958571478183966906924449895266754312046341674948257455503562379253070267198147147303002571953673457332410135407255649983252310899825538400011879934831071513874376384033909239078926762538024558186602229782955394051597801550748792386092356900201023198229099997596624509665445208062052096019589 false (.node 2933029568461944992342364063598088014246833299752173111229102176960179053900694823328664838818460170750983296774650534034537746949842070341948029455448813781845786252314307429289969452089814458202754419684501556845561223770424778292924611677928798490209887247929174191113792699463798967886647351414955960435782099899982721217835077956482530183071247556886144777665647611874717337015012460334189 true .nil (.node 10358785026 true .nil .nil)) .nil)))))) (.node 2789396229324570642853556281165499104267 false (.node 54109131734644582201677970903314339894302957751774046693430922258 true .nil (.node 5138119222275 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 91077429329889854604566762059581430610735285871566733792039531065728350119832587287 true .nil (.node 11265 true (.node 45683079262113693170694299799220247915456068621 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 45683079262113696260297496988359313352910963725 false (.node 316020439017560136778749487460328278464449897778409640009915892754 false (.node 1059555595677521928771189287885637964297071999096935755523225288732742276630226516926049305 true .nil (.node 35555592033283 true .nil .nil)) (.node 368612307235798563907685799507047742684856147247342296407797140498 true .nil .nil)) (.node 45307028921396332498769908584484065346882061334390425092130182671976824917779580399021717493187171630189597 true .nil .nil)) .nil) (.node 567485650079653551744119589512279780976400485405156200418136110512456522184132132165515944659994 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil))) .nil)
def atlas38Trie_4 : WordTrie := (.node 79262014798973390169418237960 false (.node 236557601280327038254650491192233439284108945343942190936006820503215491736875758724381264159726322510974128825821726257964780219980881548733253719215383987568278492791044203685610546 false (.node 274104037226129256652915652335146776186594944013 false (.node 17872353783583274139666763247601500806565289930945567454106099670189092885746091279906929456972827 false (.node 33557506 true .nil (.node 118237283607623643213079731509645508048900221932210743346514096115925870519115294976925989656592461648966168235478048 true .nil .nil)) (.node 7262460930 true (.node 17213426691 true .nil .nil) .nil)) (.node 19056809630868293225092479312474714565643 true (.node 4836884158379996202677255 true (.node 1174558048723030635123243692813606008046766847897273221243386579451027699923952041117981259873230261334311966 false (.node 33557506 true .nil (.node 118237283607623643213079731509645508048900221932210743346514096115925870519115294976925989656592461648966168235478048 true .nil .nil)) .nil) (.node 1046123648200288614301316032194749992580352479458322781210422748825946425495527519076484121 false (.node 33557506 true .nil (.node 118237283607623643213079731509645508048900221932210743346514096115925870519115294976925989656592461648966168235478048 true .nil .nil)) (.node 121984657979792388 true .nil .nil))) .nil)) (.node 5618422085865391819380240071379040924813200985101 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666291625559604602857219544104836614821497872 true (.node 4836884158379996202677255 true (.node 766434888325602046882625396977312869155832533560296463 true (.node 4836884158379996202677255 true (.node 45683079262113693170694299799220247915456068621 true (.node 4836884158379996202677255 true (.node 187117892657617687226331956084672585829312276464654 false (.node 316020439017560136778749487460328278464449897778409640009915124754 false (.node 63154434900136108921241121762134907501761436408575520248605328126713173188579537943 false (.node 112605570531431841016501970158142728980559387683185057102152538759187504450662362913353299624080505016218697519687976439619313448258909438091662728789709867 false (.node 13901143769182475794971861563010131285693066386143607393245238319025022690578206450144781440016926526802882223190342263426537305610823460912415522469525033574853756094174132288774457669194514620235899377502998027985428997597949515031120962 true .nil (.node 41535948657667 true .nil .nil)) (.node 7035902978 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233813026322835781798082822798871438974977353139805814755890738481893587030289933836225566 true .nil .nil)) .nil) .nil)) (.node 20123462810627 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 368612307235798563907685799507047742684856147247342296407797140498 true .nil .nil)) .nil) (.node 165389461412463390381823624217609 false (.node 274104037226129256652915652335146776186594196493 false (.node 299848339855593844228403455025871860955920087274098869420108121084291172188225494558715015396395405282333 true .nil (.node 3528438786 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044112276490 true (.node 4836884158379996202677255 true (.node 19705814087964809140196657846003845051258573706372801247721858352290684647881062987140757872207119986998545982950432 true .nil .nil) (.node 913406653707492732852506700437613728994035792127722648232743759590765588 true .nil .nil)) (.node 11265 true (.node 3619386427930762640939442018042721399202197558184601864545809223903441357845 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949973425568340106613180029574747030479350535513443346 true .nil (.node 67401325169167181824949090058711413627161579838868015095656938177009783044689092130710552 true .nil .nil)) .nil) (.node 655078011116546697325919131807901077309268235502608982938576375580114676950037 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092479312474713818123 true (.node 4836884158379996202677255 true (.node 19705814087964809140079846054971515735898345508811698643816085214951053143607326967477253080845316712142199595207712 true .nil .nil) (.node 17551042408564253344473868156394274691518970904007844298088003908366649584966372221490294232714267 true .nil (.node 59338156508869636 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140079846054971515735898345508811698643816085214951053143607326967477253080845316712142199595207712 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil)) .nil) (.node 166221357305396940014219405218825 false (.node 3224385399860591509667879382985637385726731149117875031056 true .nil (.node 8678347049987 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194412817993500492695243442990693399740204170869388169186325 true .nil (.node 11265 true (.node 187117892657617687226331956084672585829312276464654 false (.node 12451839296357208156006618337913661228462059820725279367652923598000707811211241501320921099654152583097114226816745184606343125866051589387522564435369951248477377000354492098546738 true .nil (.node 19056809630868293225092479312474713097227 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 157164307529391619788961301597248783800961334471903910215321391430452604085775822472822935670558518735696048107034660683577473699172728422058425646582826 true .nil (.node 183319465614985956486029195718921199044010760605152006247141687088433989518727143538520882606306954442540412719106358335759123007614117466719149277318186 true .nil .nil))) (.node 192282346835862981471848191012858451989731762028984157420918718455114036334901768710522102691295933415110554327493261862323096611 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) (.node 2789396229324570642853556281165499165707 false (.node 54109131734644582201677970903314339894302957751774046693430922258 true .nil (.node 6650451192835 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 91077429329889854604566762059581430610735285871566733792039531065728350119832587287 true .nil (.node 11265 true (.node 45683079262113693170694299799220247915456068621 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 4810989767569533806826795510384115022214651806042717331495918820017276847580665903527237555830727261178340314143 true .nil (.node 45307028921396332498769908584484065346882061334390425092130182671976824917779580399021717493187171630189597 true .nil .nil)) .nil) (.node 567485650079653551744119589512279780976400485405156200418136110512456522184132132165515944659994 true .nil .nil)) (.node 165389461412463390381823624217609 false (.node 274104037226129256652915652335146776186596031501 false (.node 17872353783583274139666763247601500806565289930945567454106099670189092885746091279906929456972827 false (.node 33557506 true .nil (.node 118237283607623643213079731509645508048900221932210743346514096115925870519115294976925989656592461648966168235478048 true .nil .nil)) (.node 12615996418 true .nil .nil)) (.node 19056809630868293225092479312474715653131 true (.node 4836884158379996202677255 true (.node 19705814087964809140079846054971515735898345508811698643816085214951053143607326967477253080845316712142199595207712 true .nil .nil) (.node 17551042408564253344473868156394274691518970904007844298088003908366649584966372221490294232714267 true .nil .nil)) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 776119002194897658397788254587174570220556132510074411788999040648887288929526251206839960892264443204116194329731240235553958551440978122180409033278681099852091274864286195404653618 true .nil (.node 17822128442443704796844238538606482733686494746420822286885922477757722678796260181143177391253095081890781529207842829554974942372076054393873512561469825626772719153388646107473579229020186150536709658391609 true .nil (.node 56615750663373499588054506760820245781931147392150348501970503694861881903039546013608287553964625786067424040857421335377544877598868840480259551129808914437708170628678011505133856997524520764912721935729375586142019393006066698593293222312136349260878155134517892749571688506909055624778810762101083159843768029425070733135980551101839181306030420677435164212459344372453447791139618445343719518620688399237430137539819784393806794479517622548361269255294 true .nil (.node 1313298436293788978486630803169598526253686388038244458288810738048196137299068441191550743550366772576661338643783132893252996151098812545722611222113442369898378568534247265434754684285954257148925555182478020974599387592075080121010035150648754411074531119145657573655775399118362622749658564565853463227881628591371296330883743068095091372762199384844472018557166809702124204574560665019232156479561875475937493881176712607235392172268427793157772361109693777262986051468665042053 true .nil .nil))))) .nil) (.node 6945049299499575613480684063093353454771432695865131110570574935672150269941560985263862883092994172338505753480861144320812088313702645256378850948425999400351263837537327 true .nil (.node 156528501830698848070265751945213711689807079417454684259485382274826499199474780843802158517711777995258586944571880829556324284123800908669807734573772988884168751398454898704429381528578823304246 true .nil (.node 2635910251991344689899927398590073886390662833281035139955653138368568180326048585260359898335508089589867794203312720046009592329797832734919722484171442924346922874928751742280438581580777318437089182776 false (.node 274104037226129256652915652335146776186602638349 false (.node 746395094884421179507848933427728324350445556469461116950338313888549590360202636882275175458652383421918303704708968004636312995899931903478874729488201815120765698318190372749966557453632477506944468327194056398786864858215791040324641469401963666598903112892648617157134749600942694821945745690337839912914724215295735562598236367898504761856599592030802991607813483416280860714350748472355843692277487124583406380740995191061648005875804634155328654108868269469154320881341333667035672806040714311930760139298664486074921384685963169713078940164178288546565987283357827840538931855559423955281693633989257384387565025895477871983405903405444132937847252535136469163278255583631727383722520052272129153037671510211183862160256890148744210968354207453669865280750656909090792140709143540361835755511136527375084221429852244930789893191222057683595528582869434423736408820849420700692807414832242062597475132700327254107013630870316993256267785701855335826162689040137309670385887500636868766548687216538343980839494373851538700331220921246797121590791620041783942230013605479109273410815137944878828098006371960193435079771698588150899215345651507514382011549556025283794411911402759171812717280656567091668066348153146623626318284650064881356347020967144780692605428189050327580577630312701548074090203007779292464186362026292225220960424904801980806501918864646676218851206978963535179205067282910081478636974155095360465421705807404219769477778990313841203775614463111582680822642399754906809687281031561846199118115922097665547128862867492365972161123502179075072726838455236708914481975449575788458515116333803183924807142925491094044961027355463626830908877 true .nil (.node 17876525633262807167171441024371363213039123338221414209883376776103149296786701372470319248311323 false (.node 33557506 true .nil (.node 16745106196933008329492591634009688826889147423390303216792041689030952165118522135394357745729129197803105843461714394292296135566957445628798341651497616509003883139716047074725322674193646432275511 false (.node 7129985823732956878239544712213531677088208840521607274396378939386312540088199588487607582190373370926720624164888236946609025134044447506818545509310325349453772560212810181195350515588310388808879046447843966020070290662832714589873893753870032865147701970268064375301889588954076045987606615018983180346922920594729710682 true .nil (.node 6423360514 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil)) (.node 19056809630868293225092479312475082970123 true (.node 1025 false (.node 1180879921479503852550 true (.node 19705814087964809140263407440870968946104167686685644528664849404647686992263020738997713808794763341209614038338592 true .nil .nil) (.node 6032061455197933326437717540498063445641012065760081667611061383748383472906966268578112640185721640510356271805486573708347920440053747963112095363710639033282578577938304470266145379087979699268716478768449617883003924732235006351201695306879612538028391681353206189529469123009736603904565659120243573751868417552732779092036508624487984797964931750075502960688747314510904932756800597541337640405701178469034751913588507997657125165551266147704521571817609293094650789531676468986662337356712690277452245603558958766726403953993600513081901766129088852623474218434348008936821670890949562520463899050483628938399820169464470850309208001391120772083310098596713871290843028160600743884439106919617 true .nil (.node 139950406150068872452585520223450373584457979671563466971098112425446883085227941993346460656887714665520376804949030419389339272220902113653280607065558187397078878645559042855116660944322835443889406575259908342446594311483078860691084384627191884521879164147695491779697012372317448856049023480514207973118337462445306635685906847219804110327601120249022003968925786092925356201363521849280801053633199362717970532869639624587293950299548292603426314798335982385319845893179889168849477049115702441645004528225284272148409528182675088036590703444729193359471155865705937121321189688854100250587248811928899139054141497625104544903749795477874304585775680493525344337383981910505908179810104847155180603520096224675721393352 true .nil (.node 230756978637958065172467178131870148288027745254358736377728761577477378216804220097243346891142066078247652936991991200780411244703288988773149816042787526335107228430582835061444373645314638489126455784872406449103573641724707507020666920885551060751711368999798420030388347006517094007547631334633182444974509221304740552644368746786449152761993058485355302694441439401442793880608288094313563049801080004573458850067264648467649789820349236478807936875658050967005493997083237979343588873643103500204706892436677405021303128873350171265396824396963578169256094594320963466174424772656168921770410443855609180365938322187431501902378395359382550360760606915678111543969463652426192153290310974445651484496312656170780626701363843052084903099578671089289601399732242001639470099008683440177107412734751626604898278008324274296527984238464375776949787603164838546365795171418638140566496523190184598673364955878329407843777438803388944995552902849007234686302133825067197340314706437741440847531091938129540285346056921038470376371744935784071736372742235997591454338514774286170429163124048372949860190731460676916 true .nil .nil)))) (.node 1057064759401303920428734441653980051062568133694200405284386734955734629208792379531723801 false (.node 33557506 true .nil (.node 16745106196933008329492591634009688826889147423390303216792041689030952165118522135394357745729129197803105843461714394292296135566957445628798341651497616509003883139716047074725322674193646130570295 false (.node 102926572289874832012398188758362611180644613818373797455693426781233542090699497161756789490381840436929622352407737832931607283923290278347117389648003047383657333333904183994477995988357676421770962214043153020168206800853942983207344545882278278346943768067285081420464353639024307633469636595221932730577062999 true .nil (.node 7782722562 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil)) .nil)) (.node 8675678460805443749239992771522991226734422384803394615121316391208192957985008202835327331971438191488600086557724752231395713611117416173587395932894437661886160025968308449936057878059564228071144259260409515635590455909977804005149588983049047829045055521484700288838891960430654131440117295875907506124360790 true .nil (.node 6447956420381075561513932955773780383068560898548105768001771359891365718609873076235792983161596654318718547087013805744762813287120242861603762469934271839026326235221761399836514896983218852145801650534388304390027586401868317296963452503694591445896418234809110402111787759895896201298153656244672996881158424185351183786302873391415642939314469618832046701827146913547382325112819108577277856823102755698264275184687881977727194776201673354547383507747826641496360817865941575125991813774053228458622861158062329827672262648756640345035415345694685103330985525119567645230761848936339631833335657697068545009872912538169607085406705261379365899147374675901834375792839733196528598156236499056992293501108576932818330634249471246767531797994757407663586130287517953537896033366189280474 true .nil .nil)))))) .nil) .nil)) .nil)
def atlas38Trie_5 : WordTrie := (.node 79262014798973390169418237960 false (.node 5618422085865391819380240071379040924813200985101 false (.node 1025 false (.node 1153952055436376079096436917361414191575176485999259791060134141661062411140232517797922545305414639143270294533589399510318269685744830891794307134579871810260156488474355345217572909580163209998209036957069221091833113484968146757798574596670092040084639121449160212856349177475645796214145940917025420407209498333833188278399177023531225531594072142739501710578057939286938741348613399030150253 false (.node 7738195884478737555503157730380655505147103838161040469914202962785324018359188708014971257265837809853172086892418798921335519203920066835670849126626161884602588206 true .nil (.node 7195335682 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233813026322835781798082822798871438974977353139805814755890738481893587030289933836225566 true .nil .nil)) .nil) .nil)) (.node 1899422962094710287009057295869683735844464119310584193415978989096434574872034028015129094884188693885651042982150385606256116059313731032420510768090991004194569335049590271292122849484420834791270231385552997010043528145942086574519213598736386857675015302109774370451648734140301793222530477528293908891572072500955876956471064501102649951001979840415081040309634329627508939000303909929570389464527754871585720221533906921712289502015338262902931236726644417261057333497189407877 true .nil .nil)) (.node 46943257892754308813284124702246904213698556941 false (.node 54224834412382101258660904473782645556047727738602071644614689810 false (.node 33557506 true .nil (.node 206212958211 false (.node 776119002194897658397788254587174570220556132510074411788999040648887288929526251206839960892264443204116194329731240235553958551440978122180409033278681099852091274864286195404653618 true .nil (.node 17822128442443704796844238538606482733686494746420822286885922477757722678796260181143177391253095081890781529207842829554974942372076054393873512561469825626772719153388646107473579229020186150536709658391609 true .nil .nil)) .nil)) (.node 5516202218499 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 91077429329889854604682464737318949667718219442035039453784301052556375071016354839 false (.node 33557506 true .nil (.node 206212958211 false (.node 776119002194897658397788254587174570220556132510074411788999040648887288929526251206839960892264443204116194329731240235553958551440978122180409033278681099852091274864286195404653618 true .nil (.node 17822128442443704796844238538606482733686494746420822286885922477757722678796260181143177391253095081890781529207842829554974942372076054393873512561469825626772719153388646107473579229020186150536709658391609 true .nil .nil)) .nil)) (.node 11265 true (.node 766434888325602046882625396977312869155832533560296463 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 11153095522976976829148776836403551208176652 true (.node 4836884158379996202677255 true (.node 19705814087964809139946346845582191017562084287038766051305642620942878162596185971610660364998288547664492335467552 true .nil .nil) (.node 165389461412463390381823624217609 false (.node 274104037226129256652915652335146776186596035597 false (.node 299848339855593844228403455025871860955920087274098869420108121084291172188225494558715015396395405282333 true .nil (.node 12641168386 true .nil .nil)) (.node 19056809630868293225092479312474715657227 true (.node 4836884158379996202677255 true (.node 19705814087964809140079846054971515735898345508811698643816085214951053143607326967477253080845316712142199595207712 true .nil .nil) (.node 17551042408564253344473868156394274691518970904007844298088003908366649584966372221490294232714267 true .nil .nil)) .nil)) .nil)) (.node 13963441285544470017913920066426069224468629073376017040751500614260510033259160121068196646947631859855063301643409820705 true .nil .nil)) .nil) (.node 169127468628057111928335456084915941941711164141448323210507714294280120545049482428163611602501676516094512158 true .nil .nil)) (.node 166221357305396940014219406244873 false (.node 192188346377646417001955472408869110687180229968910 false (.node 33557506 true .nil (.node 33280836650997739784958987600169110772131029766320389969153498895214046835023850904530150825681850293845859949401989287048525122596 true .nil .nil)) (.node 29815787166723 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 105755197470228391916082749273640115133716531524772596751 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949973425568340106613180029574747030479350535513443346 true (.node 4836884158379996202677255 true (.node 12858643671374503870627322298333903677397168055098957503908881 true (.node 4836884158379996202677255 true (.node 766434888325602046882625396977312869155832533560296463 true (.node 4836884158379996202677255 true (.node 45683079262113693170694299799220247915456068621 true (.node 4836884158379996202677255 true (.node 187117892657617687226331956084672585829312276464654 false (.node 316020439017560136778749487460328278464449897778409640009915900946 false (.node 1059555595677521928771189287885637964297071999096935755523225288732742276630226826255991833 true .nil (.node 35727466245123 true .nil .nil)) (.node 368612307235798563907685799507047742684856147247342296407797140498 true .nil .nil)) .nil) (.node 165389461412463390381823624217609 false (.node 274104037226129256652915652335146776186594952205 false (.node 299848339855593844228403455025871860955920087274098869420108121084291172188225494558715015396395405282333 true .nil (.node 7296025602 true (.node 17213426691 true .nil .nil) .nil)) (.node 19056809630868293225092479312474714573835 true (.node 4836884158379996202677255 true (.node 19705814087964809140079846054971515735898345508811698643816085214951053143607326967477253080845316712142199595207712 true .nil .nil) (.node 17551042408564253344473868156394274691518970904007844298088003908366649584966372221490294232714267 true .nil (.node 122547779807425540 true .nil .nil))) .nil)) .nil)) .nil) (.node 166221357305396940014219405636617 false (.node 3224385399860591509667879382985637385726731149117875031056 true .nil (.node 17339535234051 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194412817993500492695243442990693399740204170869388169186325 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) (.node 2789396229324570642853556281165499425803 false (.node 54109131734644582201677970903314339894302957751774046693430922258 true .nil (.node 12184080862211 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 91077429329889854604566762059581430610735285871566733792039531065728350119832587287 true .nil (.node 11265 true (.node 45683079262113693170694299799220247915456068621 true (.node 1025 false (.node 1180879921479503852550 true (.node 1219578320308312946443510206979152579034723335788550360445775668438081337475083802130871216685571523146157086 true .nil .nil) (.node 567485650079653551744119589512279780976400485405156200418136110512456522184132132165515944659994 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) (.node 46943257892754308813284124702246904213698700301 false (.node 909741759500767587350425865112017781545252834579718494029175887446936596 true .nil (.node 8747083308035 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346911352322310383279468436794714421336484661236167765656743456724314229785 true .nil (.node 11265 true (.node 766434888325602046882625396977312869155832533560296463 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 11153095522976976829148776836403551208176652 true (.node 4836884158379996202677255 true .nil .nil) (.node 13963441285544470017913920066426069224468629073376017040751500614260510033259160121068196646947631859855063301643409820705 true .nil .nil)) .nil) (.node 169127468628057111928335456084915941941711164141448323210507714294280120545049482428163611602501676516094512158 true .nil .nil)) (.node 1043388370400036658435620134921505049737304133013939891320498794316524556269046329086315545 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 67401325169167181824949090058711413627161579838868015095656938177009783044689092130710552 true .nil (.node 1539460335363587325314973528427302800308850207434590239969280748150991072830922180574817762645535213380512807662623 true .nil .nil))) .nil) (.node 655078011116546697325919131807901077309268235502608982938576375580114676950037 true .nil (.node 14210876054256718440473572451678516254997512119981757085437843483633397752077489969774827424246648550428 true .nil (.node 239593208402879601340953007611854698283292181574006014617274800184876083413075888799333782915211481201994892318 false (.node 274104037226129256652915652335146776186602427405 false (.node 1025 false (.node 13962025976002503564445311717170428522784514819207492311065142584190837588150973181881648719853250030880690853627056926223799303850286093858586112678446250202619450671717497999184032869654480395936806620941414008844401162899564340417165515242354757840024857183414571746182890742135524701530558822202816770475839205382842759749026525330758076537156236287921705930211021155057511198058785988025775037152426164773296928402944337528031368315607047928079822041125207275493480697009866779847988647021941358534188640167365773549507869149363983772588942603715335409601375414615039392154758580347821830288922312885917875829266503403111970490790310217168786241366277101723567165771376786741607422240938024956129219728215912162504243961050576490760471938895758826621247385294232009621278658907780524465691606182357403367332160204543889933558435409920590210832467143174180768071029174540629859862130542013854148704823032886272008637393482087036328204835943361144415974150511952013187053609912657855199464957898273998100020489682421018 false (.node 33557506 true .nil (.node 12597617752584979369708381109183337817683966543043984812417741446325767808771337375190416089506626232527870647560443229861246857559960042471434733567586582561346605 true .nil .nil)) (.node 3273455312992820827715409290371347755093141191680160091893940822293224740747191107218563397216529259576508410003164924608610671576506985325226986245166306446738182961766983081262049889897595130034898873741908788963289427808067947730073557688688293731351135350862975803062572772232867549576947384591107330642562442045292362142912748728804879178804790500700548973663721549989885028013335704983344893826513957163243282760140668866052880204571280588964867145086144538313121511993573632020114129634495102952977772624415245477408557759748731961595324938395713735145030784917989797350643333226112277744552557543416580930094009429185318310746796492357382267686160675611118919247060232656847184166006007242142656544014238824126558394551893462623650002162311950677065918930042304740950965855775026145881382678102587418190562202176033856140025823205749856770140580471922716316330937369047952160742700799626467925662600878051122097012488485618813858959279807710107948067284486332629491407522791779786364289081550437463528753699685070077147840764800687538917276301674143811169188375680785297724051608860838152768317783334566526758505954697698883911790621826308539491716587275029612510165378349705236265941743768543153270405238143378588771916835307029555350374109299037818299229557062677028023525433536409203984966182497065952611692 true .nil (.node 163000185242271539077196794181429428704475738903670644687320850091329244191213502778592472794926413329130903607726424950845129917882578337394735169430656545223121597761479069768538835059073268061978493987049010055520718545786591950306043022106303602813625882506752108023897126507725993097733760627573039745926530207712439465610279777339205938143877073292688673514347406414236561904257344081855329405728526342375386295238059728467261895243906055116658884752852321653213807509938355669624565547078686896316974413583581257800562024636628408667862897260786749078206378803551355491124183599380398814909912463026836279386361293545053927891521187506430255479593535214299119514722319259049904600736211638510184420580220527184733788530178053833224311875294781104667271994978222734426076847449684361608360069803085396078832081515420121538394217606788050407808414164171955851081726512328113168508750725110784961015720962959611556296907779926630566210771944616673585059024254204628692880388942244782713985631207880580182428744631192226461532362222694585944235609773291834214305345789780973415083927439043552277116751546967875232776158152744540124126359113452624804623134640194127304847506574252257173607710200469877777956235776447510641823562878874432282797091612572678895571010552453169318472041618721066459414973459314953994687164176221136274065863942164100810339399095864976303540704752074374946837470057234763184790063321297037215764424621221828051107817971974422946305116139783587878545176383595551172250901603891410725352727323088354383750547351489792311454092565005812155612372855457316564593806776 true .nil (.node 44001890989892379785135989191650144646797617237867753819160781851435032635329270035193376089071933408553998342208286975557049036686741502854775233764586359783761036939967639644960602775391468528766679551714921215350824060239602247537314279782422105629486835252232928154588935382305612650389331955872234446819085387149649805095223291420944295169827998703821802735638438033980553580206740249771551303226972657880050906431668637031875785038664046697279350287794930897830255232036428193870756110657435434147699997532053800429411473 true .nil .nil)))) (.node 17876525633262807167171441024371363213039123338221414209883376776103149296786701372470319248311323 false (.node 33557506 true .nil (.node 2006916294118171313045364790043915736558267210834651524282715338273508624850126627217977019709626497512477 false (.node 832173131525357339317640677365109656225837050263359762305874281978552948004668928084795900680022051569299594307608658819627282322144456309689091991202949837223911967883716481520377887679837103137292413649817215379037399778580061248 true (.node 17213426691 true .nil .nil) (.node 4585700354 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 215732242341683068330761689036263658569126730127355059199364395437075 true .nil .nil) .nil)) .nil) .nil)) .nil)) .nil)) (.node 19056809630868293225092479312475082759179 true (.node 1025 false (.node 1180879921479503852550 true (.node 19705814087964809140263407440870968946104167686685644528664849404647686992263020738997713808794763341209614038338592 true .nil .nil) (.node 270338432623277841141002707446233881926194189339533560897884191102896634951573117614367013935177454839865328843742386077781011227594222127299832374646653270886441398832298954565025820155260802039524131257660729714264668233492179026040637929062284156483860674261474009484835055752264778077750881842371328200597770483056175277924557874798803442521036363253508115073288550726428497335909965087046897809127077084799013036618118772742061488078768001907497302718455071710227379299469491702331309816909954917819984462840913992434897407201780994825597931953391006341144132750612027660326325432197470723942328811089011284378999022808675941538604024148343987493888000340169010008336169616325206865985855979455254627882285914036564309802660795591218941315504811326088025528077945049341755523251609328446401728490530159236110670811793672231588950762859097478284702814211721837429353599532986309250559270167666312751598630411333293459098772083889570275055549211955828894960636965119807886534204433903600602705815545321718393309178575038183214091349611526301673485887908330668385916592352473431390898869576274426720088820746745949930874766924122425792796133350093296015142975613268516068363597502263051545914353893655798970416183792551630580493044424560608133251327718374549388938870205069172600322280014493000769156799284868771899048845501170788780525655952756 true .nil (.node 198394023799116304732892152952790966977985762914690534316213177547824180274612421039115590204726783854645164949512091782825673889145463570453335059065315489398973577605631681984315317236594635232971316735807725999549752435445945867724607079160749960670063476466263212119137235183983990249513476588955330569530448141118364881485540700986210138028615802390817404906336255570838220444225806865343881518646736026987050224185638644129767856767428763640822265543477753942999360430703869105723846773993814573095408342911838609935268687741851461725720905615370369600554339476985056789309174159721933312776841584569461686662040503655403545567926711154974436994017803076284824108985742607804891545277624727342999837662674608738299724714858546784421126705269396521476305514939303596260117213495132956396032250917774136496273345610943791995906573965049026882310996300767754671936211620046671711864072804419436714372129060153664452804363026769131989914883063093797540650239999190114063323904627600077120173371153831515722017528655631461635158419375832873021194590238332814331020006842454963061585975274072577742151939420012550197376207016560618618635282741241189334869405281335481831893678426877605273763920875226835784751155901655017475567459897467293015065433897327010514492901726616941552682105809890588600194222520077340618887169682920978719604107424144833001397167813526848570089923289384063252324221216340704516764544391848148070115507764228703735151453441164520488275367470043628704870429574799138314633777522510863860517703720336813646434696708629185821503331994139478388154710385598507145744198498663338604504866610172809985528461496270086058798912591423589924458870329346476584554510110768510961428883598599268146110294340346371507748326425089865318922218056218564150675603666467224111025646 true .nil .nil))) .nil) .nil)) .nil)))) .nil) .nil)) .nil)
def atlas38Trie_6 : WordTrie := (.node 79262014798973390169418237960 false (.node 105755197470228391916082749273640115133716531524772596751 false (.node 1025 false (.node 2657251311423347331191991158712398868152899754229682086361526307940826652869765211161642821156083749285006728651841065404020194277021308540747617079626257377317003297094369490029470330229900130410203940070772429150738088455649501179352712258 false (.node 33557506 true .nil (.node 2006916294118171313045364790043915736558267210834651524282715338273508624850126627217977019709626321554461 false (.node 12051798516519007684259150642911012863119535348840103495106394193871606077635465837718874787372660986795022413927985348381812069366391737522464054349240392646829859036124455411690572685258354111587193606887551588655696957 true .nil (.node 5508746242 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 755742681686137696462715274092501409714119701433793396372786470420830756190671838095379103391740998911430951934849362069318881902878173731957841995292608221106674670193590929400044395287540000692164168972213467192757308 true .nil (.node 98791637624591810789839658266848941550977260115300909478310521870081214690037362388159149152028365914991668889690660261629691264202160731202464728744492433006570791653784933180632356400379162422971702791403014725512022473678012195231019126411908190417797164781647932248884241163651840423661523040183379 false (.node 112605570531431841016501970158142728980559387683185057102152538759187504450662362913353299624080505016218697519687976439619313448258909438091662728789113899 false (.node 828572736333756196199170444191106038432900094160056554868533511103691023026597884306000556946809680867366923283954993690641957855869737917924852518410982702663764720807917850540546039890916026844733916372239472149934112882491917376 false (.node 33557506 true .nil (.node 319720211447957622988713303639400210985231234061 false (.node 657782634493980230951700348367316245964297716602052103129081065253753121887359770784929486855284537538001074838069109456203964501717937211171389809876817690931056654145622491786130396911186652679959103868461362099236538054670099623941385309435074408930711282292633551646886588996822151371337096254257141920375608631996228275857505327349588215013043006840113183580785478759 true .nil (.node 12523693058 true .nil .nil)) .nil)) (.node 29540833737731 true (.node 17213426691 true .nil .nil) .nil)) (.node 5013652482 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525445554265748619031542636141293734279808567587985208914350650247758190846411803 false (.node 33557506 true .nil (.node 19056809630868293225092488744223133690891 true .nil .nil)) (.node 11265 true (.node 215732242341683068330761689036263658569126730127355059199364395437075 true .nil .nil) .nil)) .nil)) .nil) .nil)) .nil))) (.node 789260827296649074071354976907523143437404432327083023 false (.node 911467880617361073937887748290494203700077145718113613488173295903704084 false (.node 33557506 true .nil (.node 206212958211 false (.node 67401325169167181824949090058711413627161579838868015095656938177009783044689092130710552 true .nil (.node 1539460335363587325314973528427302800308850207434590239969280748150991072830922180574817762645535213380512807662623 true .nil .nil)) .nil)) (.node 6719187450883 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346913078443426976766055898677892897758639485547306160776202454132770997273 false (.node 33557506 true .nil (.node 206212958211 false (.node 67401325169167181824949090058711413627161579838868015095656938177009783044689092130710552 true .nil (.node 1539460335363587325314973528427302800308850207434590239969280748150991072830922180574817762645535213380512807662623 true .nil .nil)) .nil)) (.node 11265 true (.node 12858643671374503870627322298333903677397168055098957503908881 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 187117892657617703451883402158277346462972468495374 true (.node 4836884158379996202677255 true (.node 45683079262113693170694299799220247915456068621 true (.node 4836884158379996202677255 true .nil .nil) .nil) (.node 1043388370400036658435620134934360554091376055218275588059228095136702180219308671768726553 true .nil .nil)) (.node 4430144128587878824218344098514185180803580391814901237764479791183516523696796658645561023464897545066513083609042025840552899707407397 true .nil .nil)) .nil) (.node 49919572461459664015076783260346176609955967676321349784602776058773361642052880887776388711840938420465854221034393132076066 true .nil (.node 757479628145068433387160427439907590947769511741861523082545372256498406929532203129601743080603172177391048411280029854119326962768936848726475768203534251460969760829376077912132363798784327817645881482317639525435 true .nil .nil))) (.node 2789396229324570642853556281165500945419 false (.node 3225155576148306262593148404557367556947646007047536772112 false (.node 33557506 true .nil (.node 9367722721750520251015662609135125335213056818555716224341811435239402626336703844180410626936869443175809417104367107429783438800768074373925928 true .nil .nil)) (.node 43151351421955 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 5507029645262752416762288931848 false (.node 66919930963410463050028235433385443404932108 false (.node 1025 false (.node 19757364885701676466257143842417553383660499816548967447287170646913814708611279870238763835951386196013025305944761857357618722969509110942902941612563290851679522600546820986423102128803218195497689968975810670749624530359499902036364657251395076525656359252538895550081976806758648787550698358663117177835266477881481140509827311616708437677641790563549407064151165638803397405415151764963347990446636464475317785644910283190856149788553870498915131925630 false (.node 16001244767789922231110813942464076102027617631179111646625392495409201961505523687075370939466293690949639263793254724974394667188986386373663985189005071469011892201772328647532499995744868999649106321646751332756488104391191046792643433879008285583506503 false (.node 7074664237754101096766736800459538577544213705990808222675769375455963267770023199542826989016795444834295757518547245148798459675225086405260317030728032798236604157709601326521549218187486909863530490541177989959133773282570401735642219092451235476946520650149253672107638404394036390958931272711992373925902816112529114202 false (.node 33557506 true .nil (.node 1037720416986078872551991717303937295286399711221326798455724155610231341822471743603658201500767506356997269582528132954627550597442893203494645836050140977230125890662431914080780642819100308888118860873882630310693798438132407402823553987493705188332148718161199797686797401011984439476172244241151470143691116340940113074943360684836868375853696805409035566994064710838729342012572334044301215896282973868190571564555995352057776518531186342113243145341828946998260749706524287007783246599389679080722421111671534122305536016040855292283481838642157422379399397465513485757912077098247526965213991053756423127794200234721841765992176848695509470933185376587837395551211816467715416201286467079650685683371290828516363464 true .nil .nil)) (.node 1926145 true (.node 17213426691 true .nil .nil) .nil)) (.node 5441618946 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525387650270318169431101280193123570562610515156033677473076232715591699398659099 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 940208807047272547575113212852569043858116036890430865042741830143031196402264521291953870448153498010853545383436331925798911254587522883989522935469719082752186268043988398240730998901804733358912723184711761271144916667688228788553482579142282053050820431873613723222860349947033765791914779147731875311391219355597887444604278087252913849153086236271806794255649677437055427803834306301253344497422485997064802661532631680016650979998754236203642211424110552651442386580343824657921813738136442248067748744935738000460329944819236710722013717473939374855361310834700770375525510068490804183042912373258424430473491336921793478140970089313317004353575611842915428620133778501625664154959505162885871084306274477913660134650281162 false (.node 8145564247181915679969857494723589428997011728815209566646929423074278517743319446447465635327495421108192535997369118171548329665812337211517014341580841355986824059564320003096436573352156068899831707656320654979352436797612026645301171241777753813964625657944864465184117143578423783241669107966886751426675151608144685383111872755164945503 false (.node 3637141484719830199249016654458150080633493110720707269247846772447476831987402217307441466586461055687707750718021191418089521489305656313841437610820472703214001261096425164168822797128738777311142264051082927997434898322959719671164975198208533209496639326266428191068601160040121320456264456622892153101330295167689699449938424225373525130482508770632708249507828448474825742171038265453921512068407892118642 true .nil (.node 2735105 true .nil .nil)) (.node 7715595266 true (.node 17213426691 true .nil .nil) .nil)) (.node 161841280845816652964637307335263392730820703632385791525558827754892877949344940432047372477987545436923832659924537127876310982394745028527804791294487264318527069302205040300576947954566444227886821709680006562961211520136062006377110513020153347180864479132991265101869765546824748767424638257808087862366369756469160535400425453980233120182153085121526052521778096297326488936370841168771607025135504963587323444576973865447881465954179029962189141465509980573945778174971225604168997496202068557013982190115784960572792859565601321114508020331272307567594031873156462542580533833357200392404109303833363200450031784413979805443139255649982205019499905276466301966914847764399039497046753519778750698120915301208794008330515863046232574151902669068736386319016564908136327113284142382191726266375946958404203413397855357094796163185585479017424872382306026945408643457991139486703362361291298740487884518502815479983049054972064112869160777268065107937546381753962024569258319399187744018 true .nil .nil))) (.node 2445942398557023093766 false (.node 63154434900136108921241121762134907501761436408575520248605328126713173188578823191 false (.node 112605570531431841016501970158142728980559387683185057102152538759187504450662362913353299624080505016218697519687976439619313448258909438091662728788661291 false (.node 828572736333756196199170444191106038432900094160056554868533511103691023026597884306000556946809680867366923283954993690641957855869737917924852518410982702663764720807917850540546039890916026844733916372239472149934112882491917376 false (.node 33557506 true .nil (.node 319720211447957622988713303639400210985230427149 false (.node 39206900268434299883347770474393144009369475638988739438598219469413347356758104013498394897895129772305552651767081585896251469952937198351108420483876329119864502796269803749688291365574994843003696433810076838686259869019395090576492864455883169706506209510125729539804851352979073010166710391894408578895068683147205607644170840224599135816874683310992311452773 false (.node 33557506 true .nil (.node 33670468160340089643965702881361423798037145581890488907620360296727721276973542052187479542704658079589846182943 true .nil .nil)) (.node 8462402562 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 20226567203843 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 22526217161299963792243390201827995907865335506886245468355650814903848840554746866384615171021545913957901251189097880467951438201182248625597783492857549815590437311827299655189260831408763110134888712201292976701476116637295237922151421659659221061340231 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 3469696002 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525445554265748619031542636141293734279808567587985208914350650247758190846411803 false (.node 33557506 true .nil (.node 19056809630868293225092488744223132486667 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068330761689036263658569126730127355059199364395437075 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666291625559604602857219544104836614821497872 true .nil (.node 1637041892743899154061548239663184056027988499049414329634511578171122954100776307857720258311224291160975997962674704308055204580503997533928271383593 true .nil .nil)) .nil) (.node 16470211552221529221396842822449605422469467536728734683598664223703863498406454901789660039670152008212250798713129884531013149623339453478 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 10156210189315 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525514319968179531560753250099009036212183547351344793140239296071969174382605339 false (.node 257526868307882357561730854876500094102542415044012700710360821066731457043346535484440 true .nil (.node 34696380402691 true .nil .nil)) (.node 11265 true (.node 1018766710508675825347905794414763884707650531623533221274409081377174486006190419908494361 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258310281484653450969407468009617052725818314707248175677777807402675042561544249293439577378939146314880165006637019851074812013851579047133691086364544694446805356874563287187054700196409487170620438295031979325032170171527147784444578888 true .nil .nil)) (.node 877678079964010415909651034257674650644710287870349267471297280423387460465643810454484172689672052695597241562542965680660739880121575989830842679816381141074151446685822604276257892023002853187139580362594508489939255337253301571816513 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 19056809630868293225092479312475082195979 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 67703388249882910177363975 false (.node 1166634275174914693562190154961581053013541806611028296484369406840720069919879024046439177282378121951037871909375835797286249023521070676513361052529914846303275946123390656392773853262161712168729649156535481140635149918211499718964395121247905183403309416025933569147979 false (.node 531393565224960429185752040899656023881332946334655730406227748771178097355140148134532035940507179941363589697125981185614806503261468657168135895170328056884862732080961336369 false (.node 12354614245309808785517758377035196395203922219673564156801154701260886477528308010384459305743877646208069379109931181559832651398789643427966040349126850642066393605231892629884505953497768225729935992631636890676551750673031620771652418091687097159508080326765454974501353663374531921056326632482265292539615834090809112515053114278325979755200589293562139988020637074154219056823057060940136174692703278974514913670254917424713170760454421705371288055883225929701552376826779232715394295259862097059144931982875156504286049745593679904891539231214848181861247391604149407 true .nil (.node 7933756418 true (.node 17213426691 true .nil .nil) .nil)) (.node 22495090283523 true (.node 17213426691 true .nil .nil) .nil)) (.node 111523392375964213536453272540478484678762785250160573186359169989246637892528172113978618140082326559239310896896725162053216637167133242895078719927731351154891233888531215497437604051809181249621363725024175167006880901139554010189254471565757227889783667344903987629925136507055132537594711170995296256115961804057712400980147586327808496175360845002684835011443262795075290406378734101544116739759174997221851337952615053634573800517633954491642719623453823 false (.node 4500856791227410732698264293621613058938358851742053445998544933381065843938462701199997735488053482973862492625552600498461408996218947376106494216949751273187696162381552908400576269737930218548826431770860631205087875954299527216811532459419783481747996898459506598987 true .nil (.node 31809298099203 true .nil .nil)) .nil)) .nil)) (.node 27403365858350802567684188242710099320765554952811837171742294299618331331942046437196784558340887044529382203852643171785883002721144151899671284737755914295580574125530245846811117086328108545921696605553973347720856326132912180927937489687611140042415355478330253170360455798539800761531539060030683663039639051711169010971555872701432376614042132943717536034654169371149758716206662035592406710345348061961821638287086632092444543619568163575313222475841900455160967933428175626444478440982700761500037330033238956023627837383337829524728034474040096772821319805587132533919489153916101667135958461335570323379511947592549433878516477122979380168444769408844681226363644719741660543323021654196453967423007607355172653714421350858854338664337181567855091468242500569061976643588740983656104319166758488002860340808016439876561752347188580127536060057912048545649496182639237606263807350670587103601918163258970406759035405732735001219066569462395734005282472701419647719366054513662095444309010661704842098206189067177243 true .nil .nil)) .nil)) .nil)) .nil)
def atlas38Trie_7 : WordTrie := (.node 68748838915 false (.node 576601524159907845 false (.node 29983121318300568060857950066154471080293843689913169171940658940740627 false (.node 1181876730475708258202291031279222353693255222550301392830021625585222981826881519926273271738849601569779598332523145497035680959406118575997563246048531560525316886537341199572874426516352648165335935497849489383130025827551393712607030286814696227400666648320779583122567506091532867318566818631152677750233114571015448120363804975488379068535917708969587688670184036326722739626052325779703850358349364150209849453552901518566197855302150406837372 false (.node 65541098568867521458629893908332855713905121817309641304577607661196091234326625022260719368053938958129722424497171353495120556806088238586527683334164772737072710458459458140293119982570983422562739493465858771378588522003261330736090584770661754092223970376 true .nil (.node 6666693634 true (.node 1025 false (.node 33557506 true .nil (.node 489969798368694168223965886524617504008541053800272709329935226350985505498133283034782543352562715676 true .nil .nil)) .nil) .nil)) (.node 56187818799895132411726256007875672991484797421722246788136812684501553949378702157656889299832538894641449451969485731349814939919562931578467321598119295945774649199071341025691025860849173003783160080908190761544684477576836224330537266975244782953229674069367642805523376759142036693651892705478140748073638013701711286248704260190038549011978648483501710493392407692108707384215856186276317698804273200724286276773370539671722060696490475186117012767864757744845082276290563905174771244078752355200077295377476479669728606210152269792709497832208454615597369497380615532091605931865205864203585893729494387988253247640124793240771359337203978897034794412046918068098519519525188376904225619322693067179722378941982117064 false (.node 186429849908281085621313485302508701298463943428144313586829204990426850668603128969994576752988575495098433710642449820310484575632974559264713502123432967620326828215410350945439652395844367761023295030204503008059139531661537448792462828716489495907670237081353392202009693285131264732670168901554052369448554727358783455812891402297369238440064456044465671047545633314187039576421015851865561187756681582881556326511997924483989823469294538979441523408119816050854467350836541758277131134404156738692896837466809108255197823251560909800838659962163125058667963882898506310388140382776619292645054258598107995425829532257075291088623684586363876476184395683434584397742289670943833275151943764906447508575297099815895543131621038495894733 true .nil (.node 9385411586 true .nil .nil)) .nil)) (.node 745602992122154511524872632825721431736865195744361648088369130503394070529920103640790038945708071835365674059807 false (.node 394766617530569645664110951019644566536422544799719295673821890093437188124267349556802803669940812134531226142093278339965915388640559623285053988281088757587962841539446885897191780624208593565916215 false (.node 531393565224960429185752040899656023881332946334655730406227748771178097355140148134532035940507179941363589697125981185614806503261468657168135895170328056884862732080961035313 false (.node 953748510348196162647653457073216205956197835873312452234351187670779345125289183084688838688510280308105901705816669760608355235397004268983840059578721014798396360979815044852048158392004311063832421400960575139886183344108013708844236458690432069 false (.node 7076232372295795477345103132708638614473857056705501574439846694777960182099797820209624598980474548487293903888365043598078128546098109907720562160289156409808547204922098108810438525835723564152037681439747147950132745661589751178012567681503727625737117844273669461921729864597873032160395540751194639855196080081807084634 true .nil (.node 38855108674563 true .nil .nil)) (.node 6549230594 true (.node 1025 false (.node 33557506 true .nil (.node 489969798368694168223965886524617504008541053800272709329935226350985505498133283034782543352562715676 true .nil .nil)) .nil) .nil)) (.node 18679925861379 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 33477562485123963642671680448186449846216469990500658510888012978894352913102585839777225303717614631399838731878927189397375593823804323643350770799201354612052621341206585639322979716784716038436961651578850459973263138081677902571899631352100242433601502635409733805686847964815742339699411465920708950614473764076767820361819146384225797700220871957435742992152416681857199624766600299 false (.node 268271970226014300149575727797842804130217960580709782004269655548397650953439635109901293247226088224283605374428784876970136701835331164366393936690673307966452608250472122931514756067867888125707294450453557443922035452979774905253144053186165301903962903712841 false (.node 186429849908281085621313485302508701298463943428144313586829204990426850668603128969994576752988575495098433710642449820310484575632974559264713502123432967620326828215410350945439652395844367761023295030204503008059139531661537448792462828716489495907670237081353392202009693285131264732670168901554052369448554727358783455812891393646956891676964861038145796075148277618705259699193260236423835291388657368970802278310732022049820901018703119957914135844667547790159424596943706664740775103869046587218353570070081106141730481721112258488133289431559395850619229266743218777252236694363484478230386392361096292018102088981886902702821991704786010417207313190369604421273955933664973140997454297037930975887615187373036314282839224046587085 true .nil (.node 9267948546 true .nil .nil)) (.node 26206982540291 true (.node 17213426691 true .nil .nil) .nil)) (.node 752972015571314703092746686948484757770202937964885309449410579989178829683715870362983194383221763687902765691425981860363555397449496258455935618447683304813405895452205598539621589495634693664148742047912312761420982503208835066247293676812012265717217560464055705129214736191510073215829470175305604379167802471346770163738481931353091494649055429894474428652629484272606506862051827085899316820803738793534149610793430560815185554289825578364449694285694659595514975202415039789995372818670065127588984730854789509481344488231401277839442971317869549366073287041445022 true .nil (.node 5590709130077548829683639590479686440994717027459381646973054200538018893817659365393768720733725128304920412579894636930709257063516408849055922114871945909508290870399473994670296491643428525590105797207131735534367708639361931457710273789562983811079764732101163861197856090590893581648746201853223212458778434234708145537696031675374676325465029592402935421295762269488014014026566430897723325839540924920378794169425516196996970568960899857725764175577969086985393360980433439887493295491650930083268611496617758973072 true (.node 4836884158379996202677255 true .nil .nil) .nil)))) .nil)) (.node 292853029282749756878854 false (.node 4725693271043 false (.node 2445942398557022956550 false (.node 1059555595677521928771189287885637964297071999096935755523225288732742276630191803344753689 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525445554265748619031542636141293734279808567587985208914350650247758190846411803 false (.node 33557506 true .nil (.node 19056809630868293225092488744223131624459 true (.node 4836884158379996202677255 true .nil (.node 133810215856626692 true .nil .nil)) .nil)) (.node 11265 true (.node 215732242341683068330761689036263658569126730127355059199364395437075 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666291625559604602857219544104836614821497872 true (.node 4836884158379996202677255 true (.node 766434888325602046882625396977312869155832533560296463 true .nil .nil) .nil) (.node 1637041892743899154061548239663184056027988499049414329634511578171122954100776307857720258311224291160975997962674704308055204580503997533928271383593 true .nil (.node 776119002194897658397788254587174570220556132510074411788999040648887288929526251206839960892264443204116194329731240235553958551440978122180409033278681099852091274864286195404653618 true .nil (.node 17822128442443704796844238538606482733686494746420822286885922477757722678796260181143177391253095081890781529207842829554974942372076054393873512561469825626772719153388646107473579229020186150536709658391609 true .nil .nil)))) .nil) (.node 16470211552221529221396842822449605422469467536728734683598664223703863498406454901789660039670152008212250798713129884531013149623339453478 true .nil (.node 6945049299499575613480684063093353454771432695865131110570574935672150269941560985263862883092994172338505753480861144320812088313702645256378850948425999400351263837537327 true .nil (.node 156528501830698848070265751945213711689807079417454684259485382274826499199474780843802158517711777995258586944571880829556324284123800908669807734573772988884168751398454898704429381528578823304246 true .nil .nil)))) (.node 82941557418947673723407781561035638532586177712859773674462993719732793839548898453083992596451972012470216705164971041 true .nil .nil)) .nil) .nil)) .nil)) .nil) (.node 7028534193155 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525514319968179531560753250099009036212183547351344793140239296071969174382007323 false (.node 15349797505610129687889269284993415719422245922327798647306014362974849763116054 false (.node 33557506 true .nil (.node 5364015047028057799728208657231803450214318255832820751 true .nil .nil)) (.node 22666939319299 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233813026322835781798082822798871438974977353139805814755890738481893587030289933836225566 true .nil .nil)) .nil) .nil)) (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 5688068041731 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044110945290 true (.node 4836884158379996202677255 true .nil (.node 64547230787894276 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 11265 true (.node 3619386427930762640939442018042721399202197558184601864545809223903441357845 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949973425568340106613180029574747030479350535513443346 true (.node 4836884158379996202677255 true (.node 12858643671374503870627322298333903677397168055098957503908881 true (.node 4836884158379996202677255 true (.node 766434888325602046882625396977312869155832533560296463 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) .nil) (.node 82941557418947673723407781561035638532585345457218380464308386803278043895211203075069208304897938411085159829545684001 true .nil .nil)) (.node 67401325169167181824949090058711413627161579838868015095656938177009783044689092130710552 true .nil (.node 1539460335363587325314973528427302800308850207434590239969280748150991072830922180574817762645535213380512807662623 true .nil .nil))) .nil) (.node 655078011116546697325919131807901077309268235502608982938576375580114676950037 true .nil (.node 14210876054256718440473572451678516254997512119981757085437843483633397752077489969774827424246648550428 true .nil .nil))) (.node 789260827296649074071354976907523143437404432328356879 false (.node 911467880617361073937887748290494203700077145718113613488173295903704084 false (.node 33557506 true .nil (.node 206212958211 false (.node 67401325169167181824949090058711413627161579838868015095656938177009783044689092130710552 true .nil (.node 1539460335363587325314973528427302800308850207434590239969280748150991072830922180574817762645535213380512807662623 true .nil .nil)) .nil)) (.node 32771614118915 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 1339490989012930605065700359 false (.node 33557506 true .nil (.node 206212958211 false (.node 8915073970331052250489789125640 true .nil (.node 200032955447400948598481442826770989320628266606520185871 true .nil (.node 1713864652780087550623543626471874798621188126907126988774103771622417013180961026548989035795290476527238508191896423020779419241508 true .nil (.node 39051656382505071913433471484515364164730900856988906894129805802082073818405857162350855175692650216080857203199815651390752513422229767693631521237292299307 true .nil (.node 20038447073114292629233034211125489185479718483835498172886122722149612871430283532057316776968265137910353768735696315958982958622256648223627201685039153452772464696985602528838588018902687350618880813124463888560754283252798 true .nil (.node 73657195897455805741364126450068605563118866581339206876084195417282580198586066086494379754508694126722544723701137697963272520683170605976203419654642756916497085785155049957027997736273297968553332813420897338 true .nil (.node 461002207379637317807555628856591888081609488918914019791078558934588829812101561522075783646990994103449625627735402936460573629551934633050917041661695346230092319446382996177399648904374237981803809335578837168620484293704220837890122170068015002693 true .nil (.node 1720489754671014344736967494076620485760683738267550234200582282784620907048791546923441457032485657789342082204610402994585170016460519253601764497126839288701486512345345468587011801075969067173835099167060335464885632755047759056221249 true .nil (.node 14085308318176310094295477763194113428061239955703372886236568597424854981649513612219751615975434762142239434553234021085609154390148602538914433579148312095052037769545929587706878584511772646684069294518546090607040830445003014135384024474628589768663664487828562041662255394996644834024949439789999748645375062 true .nil (.node 7176650462166248727038125392861474465393774679253406966696608440418369584069562786263758061691828455440000040155012278291256597841794211455360693748227121621894547811771219552850126016095395457323318003253090714139848599276605749918822440740191460671910942780223073436578696590232780145569972347327143495833428195478191567159117011978225243268538580391846537234613283525431836895504525418715823883374 true .nil (.node 326760674985515333538624787738347476771590970312507426972819289151231332379538935897237253877295905137883005692231456387719419219862850950173843206532597825460266569425811320601860582797299095375727768454672137913379452126746827996667654293480307645528503885883607403610367838348090077068728579136650074059049012296253219913141544311338077 true .nil .nil))))))))))) (.node 67703388249882910177363975 false (.node 21537612875731972 true .nil (.node 446542869062432347475005786991869089035275 true .nil (.node 597175785664569202882797161596665446578667648485390676144089434172952704140309 false (.node 15349797505610129687889269284993415719422245922327798647306014362974849763116054 false (.node 33557506 true .nil (.node 78056692248036529049978833896337942134912012 false (.node 8915304624789249711902066112614363438358281208572927474663050686327789513796214975525041025893652107427124278884057165562995701503422364138539764230625950601217629186472409276897319987 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525387650270318169431101280193123570562610515156033677473076232715591699398659099 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) (.node 15483614270467 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 6340566450856086820136238388568084759216693971590652133795620857837354797195342419091395209128274704023577788640730105923127675721408222376324567132217881170122959760863857966630551051836085802311512121984165931643785911834709722754888058357888862762727093512376758045771 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) (.node 9365718039555 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525445554265748619031542636141293734279808567587985208914350650247758190846411803 false (.node 33557506 true .nil (.node 19056809630868293225092488744223131911179 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068330761689036263658569126730127355059199364395437075 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666291625559604602857219544104836614821497872 true (.node 4836884158379996202677255 true .nil .nil) (.node 1637041892743899154061548239663184056027988499049414329634511578171122954100776307857720258311224291160975997962674704308055204580503997533928271383593 true .nil (.node 776119002194897658397788254587174570220556132510074411788999040648887288929526251206839960892264443204116194329731240235553958551440978122180409033278681099852091274864286195404653618 true .nil .nil))) .nil) (.node 16470211552221529221396842822449605422469467536728734683598664223703863498406454901789660039670152008212250798713129884531013149623339453478 true .nil (.node 6945049299499575613480684063093353454771432695865131110570574935672150269941560985263862883092994172338505753480861144320812088313702645256378850948425999400351263837537327 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil))) .nil))) .nil)) .nil)) .nil)
def atlas38Trie_8 : WordTrie := (.node 5446844186900174375935956517946872824843 false (.node 5576547761488487998625374790206680087922700 false (.node 3546849283493928815868673596297636286728814153388562553958876701518792832373759072824645972671374720889006111234231328 true .nil (.node 76227499255229232879411302661088761404394479648443810916436363084944724796057228189840118212674481290703844157142429756038726432231242996921383 true .nil (.node 6069556398447837751426483850443988937837876800628389224176418430889790121328829142999034806416363233073134427891828080718557351806943891395166349980871789304602554375201839 false (.node 911467880617361073937887748290494203700077145718113613488173295903704084 false (.node 33557506 true .nil (.node 102554495833039961970151672404314541406410228373271590572662605890855515215533628865692338781234203 true .nil (.node 10926691628395674019219231673375250767880497396033039158414350644499531186305673121696966765704877110018971598586269640664692482703220899780275240 false (.node 4500856791227410732698264293621613058938358851742053445998544933381065843938462701199997735488053482973862492625552600498461408996218947376106494216949751273187696162381552908400576269737930218548826431770860631205087875954299527216811532459419783481747996886292567850059 true (.node 17213426691 true .nil .nil) (.node 21635845098499 true (.node 17213426691 true .nil .nil) .nil)) .nil))) (.node 12905811588099 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346913078443426976766055898677892897758639485547306160776202454132770997273 false (.node 33557506 true .nil (.node 102554495833039961970151672404314541406410228373271590572662605890855515215533628865692338781234203 true .nil (.node 2667649323338787602348445232757629582002074559578378700784753575317268356031658476976798526783417263188225487936100986490403438159966042168359 true (.node 4836884158379996202677255 true .nil .nil) .nil))) (.node 11265 true (.node 12858643671374503870627322298333903677397168055098957503908881 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 37648427192638137236921776508763257214735157346205879851633238330186499643222649444479187923038690413460635377764783966807086707058090046844868475332231423219571329253872550674881403151209433374177335635215649850 true .nil (.node 842690545126134709397492577274289538874709227536386562267382869894941000477433523583241572710416969193740409295741518030897432600208045725166582099280408754488330083890624205886709609574298438853311707549003707330457815348246602764530753 true .nil (.node 3994508619392418213531287827783383644238059692042316149670794564993042491327852263998061074915982023470385068205295408077692678783168420750039256952677310006701775861285746724035185300839929406714983175409304734376254049308583974286802655395636854079664014407 false (.node 54224834412382101258660904473782645556047727738602071644614689810 false (.node 33557506 true .nil (.node 91169029936557414230271371008233992483454754330163742964400513874351500425338728978831895806220217361592747464798641693449141177365919013371900535175625746027495668039947736850529546367566859654117739957674935348253812784820090189645317186 false (.node 136568259336712977073799036202787253400384505224655785914967444444628439104813399191431364352057352113368018682143759292154614038501513155097067638604715047964494198978394537663387298064428911607145561164507314981111348222146607332876614270764502711867153751093210194517283035837563792039949725270641683240537428742952333824386118320731048255809477729 true .nil (.node 30950052914179 true .nil .nil)) .nil)) (.node 18095634091011 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346911352322310383279468436794714421336484661236167765656743456724314229785 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 25590405659778554722157985419427343415376733024689510118283074736558685061296489198185223554707649593230258333922284564183732843743345258928084263151200074832700771690869178006565225282158623511058673117464567460624480605942888613209729333745457230312541488493362001051211094059601199590535409683538 true .nil (.node 581960152402283183918331578526321618528854505959513452032435740767659883634577787700128686674105702807747486669525264995633198772929036043920197525665615421390760260108460522511153713955766737397115073714611848224004890998192980668481411716990145577594717751632436161526564219216815071343991171520503037204488950089695376473 true .nil (.node 164252307605961378359304127892449103750904886373450127723732588047058350907421387796230075862110619821835558571428013453719351519108737099525524408288237268562576476438003354976804433345972749473586402094818933934946588308220786248657440535438949374377245472553574336171665928931379119571854355446564619461629395044620624390955454644313181 false (.node 54109131734644582201677970903314339894302957751774046693430922258 true .nil (.node 25622690769923 true (.node 17213426691 true .nil .nil) .nil)) (.node 1059058041605410611024437645745830913656794294892166157016952365142327863525558413312995128736640192122501652137293309680215982878546891623810286848165797376537262089552812015760419793460058434322683556092677958761021536068332338294949716621340468672631716254300190206488076339985157095740263720555560247202205300539443633659116693401306054220738604690950341369723727598546289768 true .nil (.node 24328760858870775145508526778901470256718792020999620546782627851970101229507244942424989977108519013404566489502395076801423417120987533978218975259547937597986146757344822433218244284690585992031668311854342561071463756298519201600976187714125200175528724750194159040460723398717197435369672934539349786215776747662611022502629808305312904773875509668580361701954223213383241530719068991389544686302319 true .nil (.node 408955277064053519757719467236411699883246214248103281445557110858836265507873522941612366213412172943351893798145143950596575544884929690409260306213100314741028434165687442856772368298474191942829717240031239567395550748657908766201179326253473201288418639623536576766331953886687399535792431325610385117595261974028216519151343867884099139009080335443509701130856158464647705633562948515197414875723682534513 false (.node 3224385399860591509667879382985637385726731149117875031056 true .nil (.node 36758560476163 true .nil .nil)) (.node 2637595510913277847388042701650913388073563391381711443714695725946401519897591014493139431780196984141364441209504980302725144928178844468269645762388446074390829507276169781606648660408205134984917859648487196491402253036693716873738975135419472054729867226302501943052878617858969330719720396373324872415338587975682431570734721975899529685610291084541796440609714338860065195586988891227381780035509903179514430925597609023365973109335126609984636 true .nil (.node 496832138675068157126930865335325073562499435713381240142132528100329133823381585030604538742875357485281979118930220276669239764181695111766551514054955334911487384608281804587876043299116571610929343763227206480044013571899323130944 true .nil (.node 61122276971129003731233606211389670713404150900885800431668101411823621936491660553234224036685769798131930110179425975331021388977019651759866537077229244993422833249634882913595762462289838607664626915573798164945156563833739653935748939760974106048633684838637471223488640704976608627459173202621438664305146898285555878165073186766190680800423048631732482757966502342325067724527734082316153813724342358653526399229434387534935496817226439457981300206131611342811309290627 true .nil (.node 11697220885746040649481695623375881183943925035024106778302319339915502474575183996352103938659402020221001491888803212724974119406794522336606517377539198296920327008449340136175657652924954698935625056080996160276537951731100796935880309134318188086096311367 true .nil (.node 49233252440803646516596295447409251176081648382871763821794298407371696101607169309835099979377742710901860430232759391661156663198366596956340592808630939355177138908709375967393716061243211016195609177358261684340828293094270982258687130796466726986783303739874169643821783539840843670634716247528165579317791456699365841651948232601459171637763378951657149187332086493668308840040487886370242319150977384825163715331188 true .nil (.node 1153008427416770130273624692814977774558807225105765276677480370552126188463729724404477972296185902491543941214610423732202673929516582616697139562325311885903241757510949767193995080787097302697891334593714911526452820451606029195771560297865187352715999613430220408908070463073420286028561701439506198893453778593750681670800704542009990847413785443878459689684589921568880697774393482663383119226089187673991546264069415195279773819273278927995 true .nil .nil)))))))))))))))))) (.node 21537612875731972 true .nil (.node 446542869062432347475005786991869089035275 true .nil (.node 17701947357193268925404505805863829991467959174138546266565403240551759317545773609726094494320581311750915341445157477839096580274729461651513214157606356011 false (.node 33557506 true .nil (.node 78056692248036529049978833896337942134787084 false (.node 8915304624789249711902066112614363438358281208572927474663050686327789513796214975525041025893652107427124278884057165562995701503422364138539764230625950601217629186472406218066635827 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346913078443426976766055898677892897758639485547306160776202454132770997273 false (.node 33557506 true .nil (.node 2667649323338787602348445232757629582002074559578378700784753575317268356031658476976798526783417263188225487936100986490403438159966042805287 true .nil .nil)) (.node 11265 true (.node 12858643671374503870627322298333903677397168055098957503908881 true .nil .nil) .nil)) .nil)) .nil) (.node 13215124753411 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 6340566450856086820136238388568084759216693971590652133795620857837354797195342419091395209128274704023577788640730105923127675721408222376324567132217881170122959760863857966630551051822244286454403802353864765557668339624882574026641564268969699343337400480289647496267 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) (.node 3546849283493928815868673596297636286728814153388562553958876701518792832373759072824645972671374720889006111234231328 true .nil (.node 76227499255229232879411302661088761404394479648443810916436363084944724796057228189840118212674481290703844157142429756038726432231242996921383 true .nil (.node 6069556398447837751426483850443988937837876800628389224176418430889790121328829142999034806416363233073134427891828080718557351806943891395166349980871789304602554375103535 false (.node 1025 false (.node 921007674975966183763648297648848039863169713656417383633126192779192237725712952847038037988908789719741039631036364259466935799527956728031665232970744083898468966524766494724498010320491219954027621799940807628892420254501012566767209764641214270073814129881236635958118015971405923173365509857608288736496862982672792239043938031858449105695549234071031456566644532318643304 true .nil (.node 21049127342664512946654192113597697107305295176660599369760127109573468741818167980697156390286316970344743801362264483263580646451018748009457973510887222237273687402157011732241947362793453158485082658741558003652861048476369515510069484315850784002323809144776577443794418531364751528268830440320963685884575719896213333855823589271655759438367453812208623115538994706011226405150625075290152303080559 true .nil .nil)) (.node 911467880617361073937887748290494203700077145718113613488173295903704084 false (.node 33557506 true .nil (.node 206212958211 false (.node 67401325169167181824949090058711413627161579838868015095656938177009783044689092130710552 true .nil (.node 1539460335363587325314973528427302800308850207434590239969280748150991072830922180574817762645535213380512807662623 true .nil .nil)) (.node 10926691628395674019219231673375250767880497396033039158414350644499531186305673121696966765704877110018971598586269640664692482703220899780095016 false (.node 4500856791227410732698264293621613058938358851742053445998544933381065843938462701199997735488053482973862492625552600498461408996218947376106494216949751273187696162381552908400576269737930218548826431770860631205087875954299527216811532459419783481747996881858911315019 true (.node 1025 false (.node 33557506 true .nil (.node 29204475782435784830091348741359155700113319328389576510456194143180578079063938476569499012122 true .nil .nil)) .nil) (.node 18404947256323 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil))) .nil)) (.node 37648427192638137236921776508763257214735157346205879851633238330186499643222649444479187923038690413460635377764783966807086707058090046844868475332231423219571329253872550674881403151209433374177335635215649850 true .nil (.node 842690545126134709397492577274289538874709227536386562267382869894941000477433523583241572710416969193740409295741518030897432600208045725166582099280408754488330083890624205886709609574298438853311707549003707330457815348246602764530753 true .nil (.node 3994508619392418213531287827783383644238059692042316149670794564993042491327852263998061074915982023470385068205295408077692678783168420750039256952677310006701775861285746724035185300839929406714983175409304734376254049308583974286802655395636854079663873095 false (.node 1025 false (.node 44558384767641678004001490854858449307405894719705145200198166456399827188236633690017181744183989332593205927119693339036013244659418355715766027934385618002798241206702447272401651367853756888609176969120378143001646616593175683018380470747267664843854524449811639060449439077761864982211284642453403760351105847543796908781905365893156030743651313768475677111039284743605268479594763753653905732844632548537000851992985040961704550501483552229649094436939428278094418062214512640553692041702902400166041606905034970398208279071874861338385529394796990807223496892083403423708840522383055265587489474857429568883651383072547037398577935051350933390516 true .nil (.node 1019301645891560677029659569496318883761220801174403891509069312563482523612459466984049806924232663128321001358273072113023130697346473167135558816691363844526525114946391781950609286332441512938940085192052653469249032458774053776480369365142604310088588589218118142842360616926817671421975213389121878890121463817740020849146670321377978618928738646101099226588023041965434849297043289682555674932063084321756326372666834193431707339857864058243648118911907655762539447042815823411603791422766758882066747149382800027441006423014667357608274578284797334526061731332299105730477192398682923323032469406282248196234630820157346485551003055013665713351844034242182729216359937211 true .nil .nil)) (.node 54224834412382101258660904473782645556047727738602071644614689810 false (.node 33557506 true .nil (.node 91169029936557414230271371008233992483454754330163742964400513874351500425338728978831895806220217361592747464798641693449141177365919013371900535175625746027495668039947736850529546367566859654117739957674935348253812784820090189645055042 false (.node 136568259336712977073799036202787253400384505224655785914967444444628439104813399191431364352057352113368018682143759292154614038501513155097067638604715047964494198978394537663387298064428911607145561164507314981111348222146607332876614270764502711867153751093210194517283035837563792039949725270641683240537428742952333824386118320731042000491052129 true .nil (.node 25932003935235 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil)) (.node 25590405659778554722157985419427343415376733024689510118283074736558685061296489198185223554707649593230258333922284564183732843743345258928084263151200074832700771690869178006565225282158623511058673117464567460624480605942888613209729333745457230312541488493362001051211094059601199590535409683538 true .nil (.node 581960152402283183918331578526321618528854505959513452032435740767659883634577787700128686674105702807747486669525264995633198772929036043920197525665615421390760260108460522511153713955766737397115073714611848224004890998192980668481411716990145577594717751632436161526564219216815071343991171520503037204488950089695376473 true .nil .nil)))))))))))) .nil)
def atlas38Trie_9 : WordTrie := (.node 5446844186900174375935956517946872824843 false (.node 164252307605961378359304127892449103750904886373450127723732588047058350907421387796230075862110619821835558571428013453719351519108737099525524408288237268562576476438003354976804433345972749473586402094818933934946588308220786248657440535438949374377245472553574336171665928931379119571854355446564619461629395044620624390955454644114525 false (.node 1025 false (.node 461415516372202141358077630366890469443834919052323721547558544848483871853962965040794870187161330081853592991612204937979123190298786807791759889148130271524280494720368117669280217790050822168473251447495124857482735341411753557452968042168674578219528283414115896381761300236012545066690635503014307338921697067009219987898163748739969570737763221798427339624107521464909060309017135611469357375326973423900760252075792492170648109083484195043934132382172579957929618787138838808988120727928729339854597652732219269458778872228816118233002743190497780524275889418125802620644666402753376720401958643943234512849003246268695790187807866718992883600593732878295916887413070269827175041579260806693665670836793000613973669744139517249672802610770971234265755883897834641875165794983640743558948490692860457522846440256690123278373750746131365272664919641151478071198163392694426278303327961515988814941434 true .nil (.node 10697886989709882572387117540250558163350170071430848587489186955678380988341670598555517318612913706954432582214724785519742150751271866000005390526196574403620293001095387517871971151504862946778697903756230616587901733481657394343350472909089625849165960807782224416669572423825811317853965104397589847333383391854226578508512334201229859908191894009551899898901676985347429224137632616216333665319833826279528742774882157700551687610500976757022515796111127321285310082284167412053870055052105511457632227706454906955237507385756849356370842369463944129914775842785281893109830641198469797964017950193557209595502969707074662497927430173683894663236888680070486401636023247774831352590521419807912609481833726407411310563545912912802118726581496960687360310683951889607053985615851792001619652473166733020894096116387639326687995782996837156682925053671628440314095286455175958133782975674076300831683489729363793959036211180801 true .nil .nil)) (.node 3225155576148306262593148404557367556947646007047536772112 false (.node 33557506 true .nil (.node 3115773856351551811195734886197299621640716279493005830520289417266623125050487068759817285309129349145575264696536363617280121029790132073218102397680444137638902740004163334055016950160384947499526356399463343221496517445062835709187630481197036003495772848223088951359641078732068854658440756905267706049917202303330981793136653689949 true .nil .nil)) .nil)) (.node 1059058041605410611024437645745830913656794294892166157016952365142327863525558413312995128736640192122501652137293309680215982878546891623810286848165797376537262089552812015760419793460058434322683556092677958761021536068332338294949716621340468672631716254300190206488076339985157095740263720555560247202205300539443633659116693401306054220738604690950341369723727598546289768 true .nil (.node 24328760858870775145508526778901470256718792020999620546782627851970101229507244942424989977108519013404566489502395076801423417120987533978218975259547937597986146757344822433218244284690585992031668311854342561071463756298519201600976187714125200175528724750194159040460723398717197435369672934539349786215776747662611022502629808305312904773875509668580361701954223213383241530719068991389544686302319 true .nil (.node 408955277064053519757719467236411699883246214248103281445557110858836265507873522941612366213412172943351893798145143950596575544884929690409260306213100314741028434165687442856772368298474191942829717240031239567395550748657908766201179326253473201288418639623536576766331953886687399535792431325610385117595261974028216519151343867884099139009080335443509701130856158464647705633562948515197414875723682229361 false (.node 1025 false (.node 1025820082163579527318288859690287472633307103032033584673444824700049966092646018411775136175060711190451732243036448298262534806106873570914750370718416256480948080142209607683757971668704252796029474783849944934012774805334552372367891596321318175966939035408157407122982292515547505712025971051540095008279285295289894689980463387801594309660541842391256460059139201734210113232960940238555960660065826459139754745151639947937665933821086497640764760063651283220404644148930913261668869790463465394017837889080485710263485752983132798580385366199072277801410215614252942811463036603007780546414666164602974067123504274089603748358804667344300561036982182986715698115759487478660707158019810738870143661504333868651058081201988344958886719202902856767152477725797101040992418242139000056250543722951886549889905794774797747362163826166448860245694765019657274441264539129277108908505296874742922429266954998110245599393835976694459783282700115156665148997873948745374866951288547673836525516881792018629841924173471123612133807404614989345136504865007333542129924728505051305893593793582803500334162557545406719550865696264192128681274 true .nil (.node 23906080355649256107774638662347382945329562346957485359875051249719877499244276146945518343659636016508720476268505981583065647968711069850902028163264413664891388425515820777707411301249088241386613423254781884383115620619386446032380795479766566079637885601134100680784218427571814103846049667842791228122054113986340603731318932040395655084090584952312116684627235420441397992918373517453514483440245114320385960086433536412328160235315377077947620748417596987282753946445087654951950416647230528293548441018345541455084584028511264461831973909142283766641560449653542255725660886722028391517701919670363999467188409178504003365238668842087120552257020731125663838681333349209955010403913542445299002883057424281498178211494795391049178311268088581667894057699842838099382933492681505246784446097312870327982689337836733622753185442531605672397037609675114880811708519606439984929300858029997461877020697268725002761974911467226735088827107237566189678038956870627670392244904251749658352118423269901410598423372132490111877991287741231987317918161911374845656914540325314743502703167355600285301093355251520672335296107186160640586872828476997406739920860481 true .nil .nil)) (.node 3224385399860591509667879382985637385726731149117875031056 true .nil .nil)) (.node 2637595510913277847388042701650913388073563391381711443714695725946401519897591014493139431780196984141364441209504980302725144928178844468269645762388446074390829507276169781606648660408205134984917859648487196491402253036693716873738975135419472054729867226302501943052878617858969330719720396373324872415338587975682431570734721975899529685610291084541796440609714338860065195586988891227381780035509903179514430925597609023365973109335126609984636 true .nil (.node 496832138675068157126930865335325073562499435713381240142132528100329133823381585030604538742875357485281979118930220276669239764181695111766551514054955334911487384608281804587876043299116571610929343763227206480044013571899323130944 true .nil (.node 61122276971129003731233606211389670713404150900885800431668101411823621936491660553234224036685769798131930110179425975331021388977019651759866537077229244993422833249634882913595762462289838607664626915573798164945156563833739653935748939760974106048633684838637471223488640704976608627459173202621438664305146898285555878165073186766190680800423048631732482757966502342325067724527734082316153813724342358653526399229434387534935496817226439457981300206131611342811309290627 true .nil (.node 11697220885746040649481695623375881183943925035024106778302319339915502474575183996352103938659402020221001491888803212724974119406794522336606517377539198296920327008449340136175657652924954698935625056080996160276537951731100796935880309134318188086096311367 true .nil (.node 49233252440803646516596295447409251176081648382871763821794298407371696101607169309835099979377742710901860430232759391661156663198366596956340592808630939355177138908709375967393716061243211016195609177358261684340828293094270982258687130796466726986783303739874169643821783539840843670634716247528165579317791456699365841651948232601459171637763378951657149187332086493668308840040487886370242319150977384825163715331188 true .nil (.node 1153008427416770130273624692814977774558807225105765276677480370552126188463729724404477972296185902491543941214610423732202673929516582616697139562325311885903241757510949767193995080787097302697891334593714911526452820451606029195771560297865187352715999613430220408908070463073420286028561701439506198893453778593750681670800704542009990847413785443878459689684589921568880697774393482663383119226089187673991546264069415195279773819273278927995 true .nil .nil)))))))))) (.node 6145 false (.node 9217 false (.node 19811877512724464394605431816 true .nil (.node 15361 true (.node 4836884158379996202677255 true .nil (.node 1478310777398276 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 17409 false (.node 19811877512724464394605431816 true .nil (.node 23553 true (.node 4836884158379996202677255 true .nil (.node 2463816893957124 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 19457 false (.node 19811877512724464394605431816 true .nil (.node 29697 true (.node 4836884158379996202677255 true .nil (.node 3167710544507908 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 27649 false (.node 19811877512724464394605431816 true .nil (.node 39937 true (.node 4836884158379996202677255 true .nil (.node 3871604195058692 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 31745 false (.node 19811877512724464394605431816 true .nil (.node 48129 true (.node 4836884158379996202677255 true .nil (.node 4716235333960708 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 44033 false (.node 19811877512724464394605431816 true .nil (.node 60417 true (.node 4836884158379996202677255 true .nil (.node 5560866481257476 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 50177 false (.node 19811877512724464394605431816 true .nil (.node 70657 true (.node 4836884158379996202677255 true .nil (.node 6405497594991620 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 64513 false (.node 19811877512724464394605431816 true .nil (.node 84993 true (.node 4836884158379996202677255 true .nil (.node 7250163110419460 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 72705 false (.node 19811877512724464394605431816 true .nil (.node 95233 true (.node 4836884158379996202677255 true .nil (.node 8094691136547844 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 97281 false (.node 19811877512724464394605431816 true .nil (.node 119809 true (.node 4836884158379996202677255 true .nil (.node 9502409709779972 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 121857 false (.node 19811877512724464394605431816 true .nil (.node 140289 true (.node 4836884158379996202677255 true .nil (.node 10910162634365956 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) .nil))))))))))) (.node 66919930963410463050028235433385443404889100 false (.node 2445942398557023017990 false (.node 63154434900136108921241121762134907501761436408575520248605328126713173188578704407 false (.node 112605570531431841016501970158142728980559387683185057102152538759187504450662362913353299624080505016218697519687976439619313448258909438091662728788483115 false (.node 828572736333756196199170444191106038432900094160056554868533511103691023026597884306000556946809680867366923283954993690641957855869737917924852518410982702663764720807917850540546039890916026844733916372239472149934112882491917376 false (.node 33557506 true .nil (.node 319720211447957622988713303639400210985230099469 false (.node 39206900268434299883347770474393144009369475638988739438598219469413347356758104013498394897895129772305552651767081585896251469952937198351108420483876329119864502796269803749688291365574994843003696433810076838686259869019395090576492864455883169706506209510125729539804851352979073010166710391894408578895068683147205607644170840224599135816874683310992311452773 false (.node 33557506 true .nil (.node 33670468160340089643965702881361423798037145581890488907620360296727721276973542052187479542704658079587588957215 true .nil .nil)) (.node 6943599618 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 16514691722243 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 22526217161299963792243390201827995907865335506886245468355650814903848840554746866384615171021545913957901251189097880467951438201182248625597783492857549815590437311827299655189260831408763110134888712201292976701476116637295237922151421659659221061340231 true .nil (.node 11265 true (.node 19705814087964809140263407440870968946104167686685644528664849404647686992263020738997713808794763341209614038338592 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 2831983618 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525445554265748619031542636141293734279808567587985208914350650247758190846411803 false (.node 33557506 true .nil (.node 19056809630868293225092488744223132021771 true (.node 4836884158379996202677255 true (.node 19705814087964809140196657846003845051258573706372801247721858352290684647881062987140757872207119986998545982950432 true .nil .nil) (.node 913406653707492732852506700437613728994035792127722648232743759590614036 true .nil .nil)) .nil)) (.node 11265 true (.node 215732242341683068330761689036263658569126730127355059199364395437075 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666291625559604602857219544104836614821497872 true (.node 4836884158379996202677255 true .nil .nil) (.node 1637041892743899154061548239663184056027988499049414329634511578171122954100776307857720258311224291160975997962674704308055204580503997533928271383593 true .nil (.node 776119002194897658397788254587174570220556132510074411788999040648887288929526251206839960892264443204116194329731240235553958551440978122180409033278681099852091274864286195404653618 true .nil .nil))) .nil) (.node 16470211552221529221396842822449605422469467536728734683598664223703863498406454901789660039670152008212250798713129884531013149623339453478 true .nil (.node 6945049299499575613480684063093353454771432695865131110570574935672150269941560985263862883092994172338505753480861144320812088313702645256378850948425999400351263837537327 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 8369017099267 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525514319968179531560753250099009036212183547351344793140239296071969174382277659 false (.node 257526868307882357561730854876500094102542415044012700710360821066731457043346535484440 true .nil (.node 28475362993155 true (.node 17213426691 true .nil .nil) .nil)) (.node 11265 true (.node 1018766710508675825347905794414763884707650531623533221274409081377174486006190419908494361 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258310281484653450969407468009617052725818314707248175677777807402675042561544249293439577378939146314880165006637019851074812013851579047133691086364544694446805356874563287187054700196409487170620438295031979325032170171527147784444578888 true .nil .nil)) (.node 877678079964010415909651034257674650644710287870349267471297280423387460465643810454484172689672052695597241562542965680660739880121575989830842679816381141074151446685822604276257892023002853187139580362594508489939255337253301571816513 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 6409874285571 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044111137802 true (.node 4836884158379996202677255 true (.node 19705814087964809140196657846003845051258573706372801247721858352290684647881062987140757872207119986998545982950432 true .nil .nil) (.node 913406653707492732852506700437613728994035792127722648232743759588748308 true (.node 4836884158379996202677255 true (.node 19705814087964809140263407440870968946104167686685644528664849404647686992263020738997713808794763341209614038338592 true .nil .nil) (.node 17734603794463706554679690334268220576367735093704478146743697679887110312915818850557708675845147 true .nil (.node 139863886923211780 true .nil .nil))) (.node 81299528814105604 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640939442018042721399202197558184601864545809223903441357845 true (.node 4836884158379996202677255 true (.node 215732242341683068330761689036263658569126730127355059199364395437075 true (.node 4836884158379996202677255 true (.node 12858643671374503870627322298333903677397168055098957503908881 true .nil .nil) .nil) .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)))
def atlas38Trie_10 : WordTrie := (.node 2287041679721072761529445777641814818592467258194401844797909673802049349109241222437508784374858352966131649185365554072214064686967386573863 false (.node 1025 false (.node 4836884158380047780022279 false (.node 52669004477949973425568340106613180029574747030479350535513443346 false (.node 2405494883784766746940261826079557544308793180283070442677124850565779634122642109926046119557099843021436892191 true (.node 766434888325602046882625396977312869155832533560296463 true .nil .nil) (.node 82941557418947673723407781561035638532586416534043825639116054834889374258358845822427365480115303393737233025994853409 true .nil .nil)) (.node 67401325169167181824949090058711413627161579838868015095656938177009783044689092130710552 true .nil (.node 1539460335363587325314973528427302800308850207434590239969280748150991072830922180574817762645535213380512807662623 true .nil .nil))) (.node 655078011116546697325919131807901077309268235502608982938576375580114676950037 true .nil (.node 14210876054256718440473572451678516254997512119981757085437843483633397752077489969774827424246648550428 true .nil (.node 1304469504856216850563908733519521474786245390245583515713878713235691457537594506576734677428046287768174476122091804880195894961752167607469125180457 true (.node 4836884158379996202677255 true (.node 19705814087964809140263407440870968946104167686685644528664849404647686992263020738997713808794763341209614038338592 true .nil .nil) (.node 17734603794463706554679690334268220576367735093704478146743697679887110312915818850557708675845147 true .nil .nil)) (.node 755742681686137696462715274092501409714119701433793396372786470420830756190671838095379103391740998911430951934849362069318881902878173731957841995292608221106674670193590929400044395287540000692164168972213467192757308 true .nil .nil))))) (.node 789260827296649074071354976907523143437404432328754191 false (.node 911467880617361073937887748290494203700077145718113613488173295903704084 false (.node 33557506 true .nil (.node 206212958211 false (.node 67401325169167181824949090058711413627161579838868015095656938177009783044689092130710552 true .nil (.node 1539460335363587325314973528427302800308850207434590239969280748150991072830922180574817762645535213380512807662623 true .nil .nil)) .nil)) (.node 41157874064387 true .nil .nil)) .nil)) (.node 67703388249882910177363975 false (.node 4098597317009878870651650355461889695946971503053159593243691012441107 false (.node 2445942398557023071238 false (.node 63154434900136108921241121762134907501761436408575520248605328126713173188578782231 false (.node 1889207979609066786011513117768714722936304647988535270975147207711260746669723805667717592105917434046184591526282589480791570504633121035705021871031938133683245 false (.node 13897990619627239123886756342180995423483923932693995589925670135412990073410049685408535884863775896109891370241957550207139311335958154970856500020471639631185263642754640933024456237051785283792292427305963811295741838555951151385150530 false (.node 33557506 true .nil (.node 319720211447957622988713303639400210984626365453 false (.node 10861284780211309868619850509227656914520189060114479937676164913004864015302521716905899727239082092661983302694604204726689957435527560574497098721926824615862484629277269289900305289573591957590434935823479188272470418486514458517121399346542052580889911460187825165591291578107109022408946219494254660068268353576870249794704711384030206831279249076448495575830885856125650025 false (.node 33557506 true .nil (.node 33670468160340089643965702881361423798037145581890488907620360296727721276973542052187479542704661031296909478943 true .nil .nil)) (.node 8076399618 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 1141761 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044112518154 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640939442018042721399202197558184601864545809223903441357845 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 3276698626 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525445554265748619031542636141293734279808567587985208914350650247758190846411803 false (.node 33557506 true .nil (.node 19056809630868293225092488744223132361739 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068330761689036263658569126730127355059199364395437075 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666291625559604602857219544104836614821497872 true .nil (.node 1637041892743899154061548239663184056027988499049414329634511578171122954100776307857720258311224291160975997962674704308055204580503997533928271383593 true .nil .nil)) .nil) (.node 16470211552221529221396842822449605422469467536728734683598664223703863498406454901789660039670152008212250798713129884531013149623339453478 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 9640646294531 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525514319968179531560753250099009036212183547351344793140239296071969174382521371 false (.node 257526868307882357561730854876500094102542415044012700710360821066731457043346535484440 true .nil (.node 33115320585219 true .nil .nil)) (.node 11265 true (.node 1823522621099922658212061638858538604491943042174857044866157629439823914329091748323461805168440111877226446727395415636154085857037177019725319430519718730869933468596864339892986265951547500681513476109768736595572117558637226790921969049167152371359844344650874521667804884874692440144979181224420386338053033912100105681736579768388702 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 7166006709251 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044111295498 true (.node 4836884158379996202677255 true .nil (.node 15324420725087806397496801054689094439724179367891566659999694548071584068674582 false (.node 299918331878786900609983375097139624839611388695981722024682746982066174032438594853430999617876281789469 true .nil (.node 9737839618 true .nil .nil)) (.node 93547780242689028 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640939442018042721399202197558184601864545809223903441357845 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949973425568340106613180029574747030479350535513443346 true (.node 4836884158379996202677255 true (.node 12858643671374503870627322298333903677397168055098957503908881 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) (.node 67401325169167181824949090058711413627161579838868015095656938177009783044689092130710552 true .nil (.node 1539460335363587325314973528427302800308850207434590239969280748150991072830922180574817762645535213380512807662623 true .nil .nil))) .nil) (.node 655078011116546697325919131807901077309268235502608982938576375580114676950037 true .nil (.node 14210876054256718440473572451678516254997512119981757085437843483633397752077489969774827424246648550428 true .nil (.node 12548514529627025033631945290501865130402177816379905449718638928840982898066354440657213721401423823611114002421200700491211628930898017810642911037805571955382569178579210088262281870445265171905391486145113546224035976037676307532975041524838562393982792371272 true .nil .nil)))) (.node 1394503176053643733482953008916771653014536585348379564659790975446826603104811309324596066540730526434867441120906926603895843 false (.node 33557506 true .nil (.node 102554495833039961970151672404314541406410228373271590572662605890855515215533628865692338781234203 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 39268378194763953933983799324329945811525992297137162869299193410559895107481563211403355375569826779803162619974891868262990883 false (.node 2445942398557023259654 false (.node 63154434900136108921241121762134907501761436408575520248605328126713173188579068951 false (.node 1889207979609066786011513117768714722936304647988535270975147207711260746669723805667717592105917434046184591526282589480791570504633121035705021871031938134105133 false (.node 13897990619627239123886756342180995423483923932693995589925670135412990073410049685408535884863775896109891370241957550207139311335958154970856500020471639631185263642754640933024456237051785283792292427305963811295741838555951151385150530 false (.node 33557506 true .nil (.node 319720211447957622988713303639400210984627106829 false (.node 182222120795117671308766853881022393228798748222377614642059556797103812635357712189221131398231163910322108857700756777207898380926651957711421916631090272774441930922064670766824040309118700168357566452256648213151903064558646157664785415059194869232947516788446543373360866524883839204503731056838521190971912913923524784779716599107533730533047518073376923150759151479564951881780331 true .nil (.node 11793669122 true .nil .nil)) .nil)) (.node 1655809 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044113634314 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 4711572482 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525445554265748619031542636141293734279808567587985208914350650247758190846411803 false (.node 33557506 true .nil (.node 19056809630868293225092488744223133477899 true .nil .nil)) (.node 11265 true (.node 215732242341683068330761689036263658569126730127355059199364395437075 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 13558831223811 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208482051419511873158457774043313953527564365122407725692395328967153998000461878435771982080030935824690784529922941140710052106748428746545365172138708722656671027956787 true .nil (.node 11265 true (.node 1823522621099922658212061638858538604491943042174857044866157629439823914329091748323461805168440111877226446727395415636154085857037177019725319430519718730869933468596864339892986265951547500681513476109768736595572117558637226790921969049167152371359844344650874521667804884874692440144979181224420386338053033912100105681736579768388702 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 9778118810627 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044111809546 true (.node 4836884158379996202677255 true .nil (.node 8786634430959613029473732290197273006155251801028605116251523152421769460244314613127828868663862678805706728927245656439220213175290517316594569201493778196663951775923703911035178035 true .nil (.node 136485156133622788 true .nil .nil))) (.node 11265 true (.node 3619386427930762640939442018042721399202197558184601864545809223903441357845 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949973425568340106613180029574747030479350535513443346 true (.node 4836884158379996202677255 true .nil .nil) (.node 67401325169167181824949090058711413627161579838868015095656938177009783044689092130710552 true .nil (.node 1539460335363587325314973528427302800308850207434590239969280748150991072830922180574817762645535213380512807662623 true .nil .nil))) .nil) (.node 655078011116546697325919131807901077309268235502608982938576375580114676950037 true .nil (.node 14210876054256718440473572451678516254997512119981757085437843483633397752077489969774827424246648550428 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 348490851163098295277951949419101044402834491838045107795821300034264899200595138025216574048024229857645461051985849724437192084444143320583165973049730575069752190850856627593854739507 false (.node 2445942398557023546374 false (.node 63154434900136108921241121762134907501761436408575520248605328126713173188579490839 false (.node 1889207979609066786011513117768714722936304647988535270975147207711260746669723805667717592105917434046184591526282589480791570504633121035705021871031938134729773 false (.node 233169590591460030265098870692140471314801264346376625915230391806572983667456260142831054784110698784629207255085294082656020968374618532907533205847457119966555504151441445935792835571565004891804589188076452950291900705690320552237368560585796 true .nil (.node 2397185 true (.node 17213426691 true .nil .nil) .nil)) (.node 6817737730 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233813026322835781798082822798871438974977353139805814755890738481893587030289933836225566 true .nil .nil)) .nil) .nil)) (.node 19436075052035 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 13696303739907 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044112550922 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640939442018042721399202197558184601864545809223903441357845 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 2881142341005611782189678067306559578142930678538526841182052201019646411357256855405615842193007387563469469752046137563895111106072651048342929106537410529598591021464962710471640407142837520404820973090937850371103072922053806525732659053635 false (.node 2445942398557023968262 false (.node 63154434900136108921241121762134907501761436408575520248605328126713173188580115479 false (.node 1889207979609066786011513117768714722936304647988535270975147207711260746669723805667717592105917434046184591526282589480791570504633121035705021871031938135637037 false (.node 233169590591460030265098870692140471314801264346376625915230391806572983667456260142831054784110698784629207255085294082656020968374618532907533205847457119966555504151441445935792835571565004891804589188076452950291900705690320552237368560585796 true .nil (.node 3513345 true .nil .nil)) (.node 9855321090 true .nil .nil)) (.node 28062928649219 true (.node 17213426691 true .nil .nil) .nil)) (.node 19573547568131 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044113667082 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 2749366473731 false (.node 19811877512724464394605431816 true .nil (.node 224257 true (.node 4836884158379996202677255 true .nil (.node 16963283701752836 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 479618992982285221419258759692141033437179670103553235262011585487645827445718293979545026346073600897711398432601735480105408699058992415739675035040141182744296155341819248171226729420148146226971454410673253612717817653754571919257436503415651194717673669748155482684240244241037070565104352750252303565407816498607006305757954264514431956760316669332688452294500287200746304348410203320973386958604146327006563753576499749542168413135836859010172 true (.node 4836884158379996202677255 true (.node 19705814087964809140196657846003845051258573706372801247721858352290684647881062987140757872207119986998545982950432 true .nil .nil) (.node 167766306474476115808340299219977 false (.node 157164307503854622604886024895630122367187705339336960582317986025792061627431432754843214588380728842800292613231780646642277210731888213051333333224490 true .nil (.node 19056809630868293225092479312475085343755 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 124800232649135108 true .nil .nil))) (.node 273890439661059215536463367092437398827194307586048226696151854700927157802717080318896073569935738776002673946383409187344707643751196916103694996040471003480449410632669110309305477637817902829890700798147842008189293308928459794201469880197016823014067444375903284547341229607873844063153245897120561570029128791136383886292113318039995589798104485343293696887573052614784104 true (.node 4836884158379996202677255 true (.node 19705814087964809140196657846003845051258573706372801247721858352290684647881062987140757872207119986998545982950432 true .nil .nil) (.node 167766306474476115808340299219977 false (.node 274104037226129256652915652335146776186604028941 false (.node 299918331878786900609983375097139624839611388695981722024682746982066174032438594853430999617876281789469 true .nil (.node 10677642242 true .nil .nil)) (.node 19056809630868293225092479312475084360715 true (.node 4836884158379996202677255 true (.node 19705814087964809140263407440870968946104167686685644528664849404647686992263020738997713808794763341209614038338592 true .nil .nil) (.node 17734603794463706554679690334268220576367735093704478146743697679887110312915818850557708675845147 true .nil .nil)) .nil)) (.node 86508465603810308 true (.node 17213426691 true .nil .nil) .nil))) (.node 9975469665039031297553039924908278274868481197690376930653594993418815165997063507057719284983380344108019771851751962109678006592939017772168530843900626619144895657063213750685824377938700332884147124132744231641640080994793603642466326012892210478978379168660951006735932464793152823644480306258 true (.node 4836884158379996202677255 true (.node 187117892657617687228708801146685311255828951467022 false (.node 21716759207167730514848253382701952854861359167418891797676024182602332638229 true .nil (.node 368612307235798563907685799507054882093036632635331525840249818130 true .nil .nil)) .nil) (.node 167766306474476115808340299219977 false (.node 274104037226129256652915652335146776186603363341 false (.node 299918331878786900609983375097139624839611388695981722024682746982066174032438594853430999617876281789469 true .nil (.node 7379936258 true (.node 17213426691 true .nil .nil) .nil)) (.node 19056809630868293225092479312475083695115 true (.node 4836884158379996202677255 true (.node 19705814087964809140263407440870968946104167686685644528664849404647686992263020738997713808794763341209614038338592 true .nil .nil) (.node 17734603794463706554679690334268220576367735093704478146743697679887110312915818850557708675845147 true .nil (.node 123955567133709316 true .nil .nil))) .nil)) (.node 61308928123137028 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil))) (.node 21373877789512489613431388170991424114961488468418455998064589017214659764198095984493531708255328082994088542710984372276208301533061003997487246260609423557382746627269634727552162853555421016450783640304501818 true (.node 4836884158379996202677255 true (.node 13369264419544654588459239421548508472697576510764969113313331645085789873439748041044231397824135746503371212666919287302497434677327975265913716873255586291882065535803108497284523073001195244841540681497045912631132514279049585190576251012157411761398624574070424521335072702714846767014342006054169592997349296808206054442350382662815137476759396161264926173657183150364821439442913242948983660994235350798864424683192669659991296257106081833900611980039206029497844360196771021091294709091806292823274139950628524140173764450616008569980857064421449960805349264912611287597178510351797412 true .nil .nil) .nil) .nil))))))))) .nil))
def atlas38Trie_11 : WordTrie := (.node 67703388249882910177363975 false (.node 21373877789512489613431388170991424114961488468418455998064589017214659764198095984493531708255328082994088542710984372276208301533061003997487246260609423557382746627269634727552162853555421016450783640304501818 false (.node 1809693213965381325129650509451963872927251328408270338314885087513408439317 false (.node 316020439017560136778749487460328278464459569184966557043313220626 false (.node 1059555595677521928771189287885637964297071999096935755523225288732742276630218818087431193 true .nil (.node 29403319266307 true (.node 17213426691 true .nil .nil) .nil)) (.node 368612307235798563907685799507054882093036632635331525840249818130 true .nil .nil)) (.node 167766306474476115808340299219977 false (.node 274104037226129256652915652335146776186602914829 false (.node 299918331878786900609983375097139624839611388695981722024682746982066174032438594853430999617876281789469 true .nil (.node 5097569282 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044113284106 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640939442018042721399202197558184601864545809223903441357845 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092479312475083246603 true (.node 4836884158379996202677255 true (.node 19705814087964809140263407440870968946104167686685644528664849404647686992263020738997713808794763341209614038338592 true .nil .nil) (.node 17734603794463706554679690334268220576367735093704478146743697679887110312915818850557708675845147 true .nil (.node 85663800088384516 true (.node 17213426691 true .nil .nil) .nil))) .nil)) (.node 43852289744573444 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140196657846003845051258573706372801247721858352290684647881062987140757872207119986998545982950432 true .nil .nil) .nil)) .nil) .nil))) (.node 2876938141242220702089889132879157639121779879294289520437717173924913826281953840929932535412893750202184723616644128 true (.node 4836884158379996202677255 true (.node 187117892657617687228708801146685311255828951467022 false (.node 316020439017560136778749487460328278464459569184966557043312790546 false (.node 63154434900136108921241121762134907501761436408575520248605328126713173188579558423 false (.node 112605570531431841016501970158142728980559387683185057102152538759187504450662362913353299624080505016218697519687976439619313448258909438091662728789736491 false (.node 13901143769182475794971861563010131285693066386143607393245238319025022690578206450144781440016926526802882223190342263426537305610823460912415522469525033574853756094174132288774457669194514620235899377502998027985428997597949515031120962 true .nil (.node 42120232031235 true .nil .nil)) (.node 7144981506 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233813026322835781798082822798871438974977353139805814755890738481893587030289933836225566 true .nil .nil)) .nil) .nil)) (.node 20467144107011 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 368612307235798563907685799507054882093036632635331525840249818130 true .nil .nil)) .nil) (.node 167766306474476115808340299219977 false (.node 274104037226129256652915652335146776186602605581 false (.node 299918331878786900609983375097139624839611388695981722024682746982066174032438594853430999617876281789469 true .nil (.node 3595559938 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044112301066 true (.node 4836884158379996202677255 true (.node 19705814087964809140196657846003845051258573706372801247721858352290684647881062987140757872207119986998545982950432 true .nil .nil) (.node 913406653707492732852506700437613728994035792127722648232743759590822932 true .nil .nil)) (.node 11265 true (.node 3619386427930762640939442018042721399202197558184601864545809223903441357845 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949973425568340106613180029574747030479350535513443346 true .nil (.node 67401325169167181824949090058711413627161579838868015095656938177009783044689092130710552 true .nil .nil)) .nil) (.node 655078011116546697325919131807901077309268235502608982938576375580114676950037 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092479312475082937355 true (.node 4836884158379996202677255 true (.node 19705814087964809140263407440870968946104167686685644528664849404647686992263020738997713808794763341209614038338592 true .nil .nil) (.node 17734603794463706554679690334268220576367735093704478146743697679887110312915818850557708675845147 true .nil (.node 60464262607711236 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140263407440870968946104167686685644528664849404647686992263020738997713808794763341209614038338592 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 32026800629177348 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140196657846003845051258573706372801247721858352290684647881062987140757872207119986998545982950432 true .nil .nil) .nil)) .nil) .nil))) (.node 20693153594285060 true (.node 4836884158379996202677255 true (.node 187117892657617687228708801146685311255828951467022 false (.node 316020439017560136778749487460328278464459569184966557043312485394 false (.node 63154434900136108921241121762134907501761436408575520248605328126713173188579128343 false (.node 112605570531431841016501970158142728980559387683185057102152538759187504450662362913353299624080505016218697519687976439619313448258909438091662728789091371 false (.node 828572736333756196199170444191106038432900094160056554868533511103691023026597884306000556946809680867366923283954993690641957855869737917924852518410982702663764720807917850540546039890916026844733916372239472149934112882491917376 false (.node 33557506 true .nil (.node 319720211447957622988713303639400210985231199245 false (.node 657782634493980230951700348367316245964297716602052103129081065253753121887359770784929486855284537538001074838069109456203964501717937211171389809876817690931056654145622491786130396911186652679959103868461362099236538054670099623941385309435074408930711282292633551646886588996822151371337096254257141920375608631996228275857505327349588215013043006840113183580785478759 true .nil (.node 12330705922 true .nil .nil)) .nil)) (.node 29162742363139 true (.node 17213426691 true .nil .nil) .nil)) (.node 4963298306 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525445554265748619031542636141293734279808567587985208914350650247758190846411803 false (.node 33557506 true .nil (.node 19056809630868293225092488744223133641739 true .nil .nil)) (.node 11265 true (.node 215732242341683068330761689036263658569126730127355059199364395437075 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 14349348537347 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208482051419511873158457774043313953527564365122407725692395328967153998000461935472779319445641351341170059992511450581825074752963446558477947094815102096084444163083315 true .nil (.node 11265 true (.node 1018766710508675825347905794414763884707650531623533221274409081377174486006190419908494361 false (.node 4836884158379996219444231 true .nil (.node 877678079964010415909651034257674650644710287870349267471297280423387460465643810454484172689672052695597241562542965680660739880121575989830842679816381141074151446685822604276257892023002853187139580362594508489939255337253301571816513 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685799507054882093036632635331525840249818130 true .nil .nil)) .nil) (.node 167766306474476115808340299219977 false (.node 274104037226129256652915652335146776186602394637 false (.node 299918331878786900609983375097139624839611388695981722024682746982066174032438594853430999617876281789469 true .nil (.node 2555063298 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044111635466 true (.node 4836884158379996202677255 true (.node 19705814087964809140196657846003845051258573706372801247721858352290684647881062987140757872207119986998545982950432 true .nil .nil) (.node 913406653707492732852506700437613728994035792127722648232743759589633044 true (.node 4836884158379996202677255 true (.node 19705814087964809140263407440870968946104167686685644528664849404647686992263020738997713808794763341209614038338592 true .nil .nil) (.node 17734603794463706554679690334268220576367735093704478146743697679887110312915818850557708675845147 true .nil .nil)) (.node 122970164138312708 true .nil .nil))) (.node 11265 true (.node 3619386427930762640939442018042721399202197558184601864545809223903441357845 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949973425568340106613180029574747030479350535513443346 true (.node 4836884158379996202677255 true (.node 12858643671374503870627322298333903677397168055098957503908881 true .nil .nil) .nil) (.node 67401325169167181824949090058711413627161579838868015095656938177009783044689092130710552 true .nil (.node 1539460335363587325314973528427302800308850207434590239969280748150991072830922180574817762645535213380512807662623 true .nil (.node 331330385431687365766758633688923517903055220338474644924222995217139938088947536951855710749706797100449079926751950119569072852810542927936554349789624676686446148095622228998276467424616528979862788590912311135291 true .nil .nil)))) .nil) (.node 655078011116546697325919131807901077309268235502608982938576375580114676950037 true .nil (.node 14210876054256718440473572451678516254997512119981757085437843483633397752077489969774827424246648550428 true .nil (.node 1304469504856216850563908733519521474786245390245583515713878713235691457537594506576734677428046287768174476122091804880195894961752167607469125180457 true (.node 4836884158379996202677255 true .nil .nil) (.node 755742681686137696462715274092501409714119701433793396372786470420830756190671838095379103391740998911430951934849362069318881902878173731957841995292608221106674670193590929400044395287540000692164168972213467192757308 true .nil (.node 11031339749590820569928992528700228484488992725419387061234170395761678105832142027842775416681152096547267193342113014640180541019640259951961635711346261619045085005647344381113127058593871716127551851895069194058776422970250146985650687042 true .nil .nil)))))) (.node 23395880997338008503689934948446604045301931432314054231320819161969950381287454563481289398043545409405563880662300296738265041472549 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092479312475082726411 true (.node 4836884158379996202677255 true (.node 19705814087964809140263407440870968946104167686685644528664849404647686992263020738997713808794763341209614038338592 true .nil .nil) (.node 17734603794463706554679690334268220576367735093704478146743697679887110312915818850557708675845147 true .nil (.node 43007624229147652 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140263407440870968946104167686685644528664849404647686992263020738997713808794763341209614038338592 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 25128429611918340 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 187117892657617687228708801146685311255828951467022 false (.node 21716759207167730514848253382701952854861359167418891797676027702105037431829 true .nil (.node 368612307235798563907685799507054882093036632635331525840249818130 true .nil .nil)) .nil) .nil)) .nil) .nil))) (.node 597175785664569202882797161596665446578667648485390676144089434172952704078869 false (.node 342311923021652435471717839904658549604045151867730019518037287181599342650606555845043608884908855224623754640445462410274 false (.node 531393565224960429185752040899656023881332946334655730406227748771178097355140148134532035940507179941363589697125981185614806503261468657168135895170328056884862732080960635953 false (.node 42767562332896293933376717886872305526636785596519361094379793329017464621191228197333621436097871151319169009231527882041091930664330027735589696015145875678521908158806655476042521695322253127696833840185 false (.node 1122730136478225435250342511964761195260324408214542 false (.node 7074664237754101096766736800459538577544213705990808222675769375455963267770023199542826989016795444834295757518547245148798459675225086405260317030728032798236604157709601326521549218187486909863530490541177989959133773282570401735642219092451235476946520650149253672107638404394036390958931272711992373925902816112529114202 false (.node 33557506 true .nil (.node 1037720416986078872551991717303937295286399711221326798455724155610231341822471743603658201500767506356997269582528132954627550597442893203494645361194415073284418863313113434655930689356747135462535146869100977384862364957963031873886512381968624323587906778261702892292914660718388068710979834644501085206378174179951221340068882496060144092807032309050125179689023800241920875633642761754746380149265609812745236087270902071422457562518389386573333383889341878640679804432949135947025957949760946044017080574418753938849268788440064415069650473108135119476405595336533828722617970283182628678778924729774858016458495693574385341692189721995659433962887172295154906156632925647591893632145214125160942660424884286298000584 true .nil .nil)) (.node 1911809 true (.node 17213426691 true .nil .nil) .nil)) (.node 78056692248036529049978795263897939847171084 false (.node 421776316898810593923634477419176019100776735347837303545465868400213729268300403369046723781852397232490414612791838860397227319842464322311911711710045123684915733630782253075268180718167040595533709611877629038699432948922500084520135383695586182221002450244049397821529499566428246030831071183156647673558955197528 false (.node 33557506 true .nil (.node 3686723520197002104310938780798555908143042754052937931617336728643264158557967901698966533888208752347982758062017200567437493665476087313642834072927088285735843142044119071392336276764180215635355115101645293509157780285079679937999828497815563328656661886138810714330783860962718161137841390344785937878048802373089437950423419135840763541492488413433932252579000061220102442725560466580369279526106307044564400093850835938853668240623983876883318861700172735405538686918521747220246977564380092794209041610007117505627671057551514121335739542009179866238157660438287188453373078619294535064349628476462772659161558493800162828201548613451054838497322909827910220839914886169679891551121637055648891931844 true .nil .nil)) (.node 32118628047875 true .nil .nil)) .nil)) (.node 4526965762 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346913078443426976766055898677892897758639485547306160776202454132770997273 false (.node 33557506 true .nil (.node 2667649323338787602348445232757629582002074559578378700784753575317268356031658476976798526783417263188225487936100986490403438159966042780711 true .nil .nil)) (.node 11265 true (.node 12858643671374503870627322298333903677397168055098957503908881 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 13112011973635 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 6340566450856086820136238388568084759216693971590652133795620857837354797195342419091395209128274704023577788640730105923127675721408222376324567132217881170122959760863857966630551051822001452842875586219999832819315399761552273171760046828813222792120037444638996433995 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 7956557593603 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 139575754321584322178068627726732851661107594150422462720040481135278426878284002904151607093557363178061440758413215484513629324195681318 true (.node 4836884158379996202677255 true (.node 19705814087964809140196657846003845051258573706372801247721858352290684647881062987140757872207119986998545982950432 true .nil .nil) (.node 913406653707492732852506700437613728994035792127722648232743759590396948 true .nil (.node 131698706720431108 true .nil .nil))) (.node 11265 true (.node 215732242341683068330761689036263658569126730127355059199364395437075 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666291625559604602857219544104836614821497872 true (.node 4836884158379996202677255 true (.node 766434888325602046882625396977312869155832533560296463 true .nil .nil) .nil) (.node 776119002194897658397788254587174570220556132510074411788999040648887288929526251206839960892264443204116194329731240235553958551440978122180409033278681099852091274864286195404653618 true .nil (.node 17822128442443704796844238538606482733686494746420822286885922477757722678796260181143177391253095081890781529207842829554974942372076054393873512561469825626772719153388646107473579229020186150536709658391609 true .nil .nil))) .nil) (.node 6945049299499575613480684063093353454771432695865131110570574935672150269941560985263862883092994172338505753480861144320812088313702645256378850948425999400351263837537327 true .nil (.node 156528501830698848070265751945213711689807079417454684259485382274826499199474780843802158517711777995258586944571880829556324284123800908669807734573772988884168751398454898704429381528578823304246 true .nil .nil))) (.node 82941557418947673723407781561035638532586119816815155016365281934240289495594971818091659776169952283678212748600151073 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 1622778167718138840731533412118207872590303162719442358753128155519246319884910140418624485350997113081451336337893752369771541417896810133325536923630960575194502749396762430230181118526528107862295014533493610254388615205790514098429779629007966677212340814168246843542765825333072509840727546454904395438715905423657437015369063970044367775158871221755302875019553796509416648681054075335753605561031437795143852034035528847629179722278864961217556968390246986117895472727527143350288221734553629153117600739081148680762556772583616956074615513407173712586227481361652275391069638506511226222353573482220141775947048246919536746381437698341102168676886147754031666391010765451099661754697470130603820100395839481118757080483605298280418522217160319402443247299629656858565928335110420619009272436480732033927001646322139221553179416948570598913724730669173120710046580713777172576421455888025864885217483238196487532750016807782043599190272620650889633274258494961953730184930918465764382482052818141883170390982439216171083908719058829420176768113236976404895113511045249698898385324113570369682738183050341113544011121515829031176223184366286513368824632202346913214335210269186234043224807723197277389235264486386397364548797641664556681548969590513865353774353110894985384063269192869090140327521544019302738365928200308922915601246639967779623922432941552632867241547147325498261873497051392865471877 true .nil .nil))))) .nil)
def atlas38Trie_12 : WordTrie := (.node 67703388249882910177363975 false (.node 6069556398447837751426483850443988937837876800628389224176418430889790121328829142999034806416363233073134427891828080718557351806943891395166349980871789304602554375101487 false (.node 2845373534976836806820979069663837770978938811309198172216707254722610690106263311216815506848918117744836233446612157397166881298663784032165263511158989505952364038273886385340764667341818793276114206156736594564156 false (.node 268271970226014300149575727797842804130217960580709782004269655548397650953439635109901293247226088224283605374428784876970136701835331164366393936690673307966452608250472122931514756067867888125707294450453557443922035452979774905253144053186165301903962903125065 false (.node 21771176663656526738567278193512937814734124357717865639065168984060218250725067780245839015271458862316885862118069331776345763061854401016953233190707436497757387088232306722615829507713644352052032004136785346878912771352014466142264048934519436938063554872291172003628413342050566474302545 false (.node 4598702639014811382785402929007661855786293967087830031 true .nil (.node 29972592967414005477402958318006042261752708716930689482438249552102845032042882123279558167642153883353773883987940625031086480513322579280022188389074432260731426419188545939961052188615184316750972289374419875140070114785607741725312846630000101672376179393019866859837029313724129525589032351559522898018426083720019749516889801001517734119073713625686567831880552793545146655448284640625621223296001447214095436933858485460102083022870823308412 true .nil .nil)) (.node 6364625922 true (.node 1025 false (.node 33557506 true .nil (.node 29204475782435784830091348741359155700113319328389576510456194143180578079063938476569499012122 true .nil .nil)) .nil) .nil)) (.node 18301834476547 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 10843639897091 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1164578131874164266576490958690438993227940002669942378644190463880325818064087158157943098006846396912254249034816706055961242921342508253851720621381589608993043830461196055211896329657540228618500413112966744478659422660327535680 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 12858643671374503870627322298333903677397168055098957503908881 true (.node 4836884158379996202677255 true (.node 766434888325602046882625396977312869155832533560296463 true .nil .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 3994508619392418213531287827783383644238059692042316149670794564993042491327852263998061074915982023470385068205295408077692678783168420750039256952677310006701775861285746724035185300839929406714983175409304734376254049308583974286802655395636854079663871047 false (.node 1412390540946422043008761314329226625332459457968822801435957622207092812359842208916202343075382624292787630319972803973040787080690840192600828231898034541535642167788832489656706686100020422723871601936037669170702646253981716848092731696446670547187008590218712652784125397827328675480810116856638548 false (.node 136568259336712977073799036202787253400384505224655785914967444444628439104813399191431364352057352113368018682143759292154614038501513155097067638604715047964494198978394537663387298064428911607145561164507314981111348222146607332876614270764502711867153751093210194517283035837563792039949725270641683240537428742952333824386118320731041863010145377 true .nil (.node 25828891155459 true (.node 17213426691 true .nil .nil) .nil)) (.node 15105514501123 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 579171765595722680037034578318808368515509083520427996649500925324238005903814889284116529608790552062832024783269649893349820448935276411103746604450477973223071488189167553140294687591237018694968222833011444439191853187604390048222996776495954218518789468856016904812255371521966686612095390487792220156095974429784 true .nil (.node 11265 true (.node 766434888325602046882625396977312869155832533560296463 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 1166634275174914693562190154961581053013541806611028296484369406840720069919879024046439177282378121951037871909375835797286249023521070676513361052529914846303275946123390656392773853262161712168729649156535481140635149918211499718964395121247905183403309416025933568951371 false (.node 531393565224960429185752040899656023881332946334655730406227748771178097355140148134532035940507179941363589697125981185614806503261468657168135895170328056884862732080961053745 false (.node 65541098568867521458629893908332855713905121817309641304577607661196091234326625022260719368053938958129722424497171353495120556806088238586527683334164772737072710458459458140293119982570983422562739493465858771378588522003261330736090584770661050267318064200 true .nil (.node 6616351746 true (.node 17213426691 true .nil .nil) .nil)) (.node 18954879282179 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 164252307605961378359304127892449103750904886373450127723732588047058350907421387796230075862110619821835558571428013453719351519108737099525524408288237268562576476438003354976804433345972749473586402094818933934946588308220786248657440535438949374377245472553574336171665928931379119571854355446564619461629395044620624390955454644112477 false (.node 2870951329816686709638057796439071496802023667880680798429239740481103764918303775822210442208299176950437608486666437122466679603968443795325746099624802929693298974032398584004925356188757750460902814367475534759280330705178324438799129591233533669968638171923566984644733637570984674660050787446920472486085981639105993611194060057186010658534299164329887616623087404988993074528559037463661 true .nil (.node 21257745329155 true (.node 17213426691 true .nil .nil) .nil)) (.node 111523392375964213536453272540478484678762785250160573186359169989246637892528172113978618140082326559239310896896725162053216637167133242895078719927731351154891233888531215497437604051809181249621363725024175167006880901139554010189254471565757227889783667344903987629925136507055132537594711170995296256115961804057712400980147586327808496175360845002684835011443262795075290406378734101544116739759174997221851337952615053634573800517633954491642719623175295 false (.node 4500856791227410732698264293621613058938358851742053445998544933381065843938462701199997735488053482973862492625552600498461408996218947376106494216949751273187696162381552908400576269737930218548826431770860631205087875954299527216811532459419783481747996891894883408971 true .nil (.node 26481935961091 true (.node 17213426691 true .nil .nil) .nil)) (.node 28103192648267660232849519285166908022244952136182605181423222330223171727601433784616493286332490229759879111723177899664392506477986449657074845931779383337280381346363465798843298143334621137511685395885784895364881253782304544681372405806239705695138929931838389585139026813169639532504225183805160501088588229488057461295391673392197608327452126204265341149052182673373687485721405181281674493999633912006899019564148 true .nil (.node 2650620929991863856014040037342893294947816890571582740257108884863572872667982705214431759255606658956321849560786769837653883331500313597733226133576738584481534172413914168725597271081620286737712338595939308426201964018533784068295376716318317207790412230479627605398998463543119282506446838651642075029721272111742670732736982879661483704487316135254962488917171764785603652787561256882400156532084748824743982965197076701125762484700532716368715755654994720846370187524426906210218041475912205036054008876374269598757342984979755575282222329298960544958824329156038382767660988518327113069281889014853192024647688404853194105674722276650162 true .nil (.node 40559430914010702043571873281956410791636070140819789490464334305236603047272936449703461807602845949732465207829734669812091618809769245083918107896814378181274242144639106887851824596269029887107437487545400883912859527574452543514504243146053866894453398239512477483696383435853 false (.node 1059555595677521928771189287885637964297071999096935755523225288732742276630224351624809497 true .nil (.node 33733997261827 true .nil .nil)) (.node 1026851093671366248358087683306973583362524886039259972653720797167749661726789157307758349711374520573832224002919686137381251939001705358173698055488609125087809783544813239775378278067601760895898574158285222123290563750133482579771956491509254013647072180486534964482566632315085540621967260613632020733976766347141860501525330962339164701857187812142713621237001487444481187014676224399136722970983617468466857869178264777764335181643186493486437414464111281112794898556688270469 false (.node 4598702639014811382785402929007661855786179140576230415 true .nil (.node 19056809630868293225092479312474715724811 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 17189038833295117855973743437200689941463571046975847713407544059644395971207842327600851258012456368112442443830650784275907850831348450226313150662082652332207568566470223761205771546604169360320274782823674305165156283491769931981929148493635002196479369252067537456455736516923921993561566287676072853812145967911001033006642715415002369170657211879355157348245618968616972477099711221045533703485869278690106005907987841742391349984464220988028357433679679345687907012555820563347955461068422967283006960271948669918392390594180772381641663057110190535156121518772334024216148723666578461860 true .nil .nil)))))))))) (.node 4098597317009878870651650355461889695946971503053159593243691012404243 false (.node 2445942398557023007750 false (.node 63154434900136108921241121762134907501761436408575520248605328126713173188578685975 false (.node 1889207979609066786011513117768714722936304647988535270975147207711260746669723805667717592105917434046184591526282589480791570504633121035705021871031938133533741 false (.node 13897990619627239123886756342180995423483923932693995589925670135412990073410049685408535884863775896109891370241957550207139311335958154970856500020471639631185263642754640933024456237051785283792292427305963811295741838555951151385150530 false (.node 33557506 true .nil (.node 319720211447957622988713303639400210984626072589 false (.node 10861284780211309868619850509227656914520189060114479937676164913004864015302521716905899727239082092661983302694604204726689957435527560574497098721926824615862484629277269289900305289573591957590434935823479188272470418486514458517121399346542052580889911460187825165591291578107109022408946219494254660068268353576870249794704711384030206831279249076448495575830885856125650025 false (.node 33557506 true .nil (.node 33670468160340089643965702881361423798037145581890488907620360296727721276973542052187479542704661031294870428703 true .nil .nil)) (.node 6717035522 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 941057 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044112108554 true (.node 4836884158379996202677255 true (.node 19705814087964809140196657846003845051258573706372801247721858352290684647881062987140757872207119986998545982950432 true .nil .nil) (.node 913406653707492732852506700437613728994035792127722648232743759590460436 true .nil .nil)) (.node 11265 true (.node 3619386427930762640939442018042721399202197558184601864545809223903441357845 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949973425568340106613180029574747030479350535513443346 true .nil (.node 67401325169167181824949090058711413627161579838868015095656938177009783044689092130710552 true .nil .nil)) .nil) (.node 655078011116546697325919131807901077309268235502608982938576375580114676950037 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 2714512386 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525445554265748619031542636141293734279808567587985208914350650247758190846411803 false (.node 33557506 true .nil (.node 19056809630868293225092488744223131952139 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068330761689036263658569126730127355059199364395437075 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666291625559604602857219544104836614821497872 true (.node 4836884158379996202677255 true .nil .nil) (.node 1637041892743899154061548239663184056027988499049414329634511578171122954100776307857720258311224291160975997962674704308055204580503997533928271383593 true .nil (.node 776119002194897658397788254587174570220556132510074411788999040648887288929526251206839960892264443204116194329731240235553958551440978122180409033278681099852091274864286195404653618 true .nil .nil))) .nil) (.node 16470211552221529221396842822449605422469467536728734683598664223703863498406454901789660039670152008212250798713129884531013149623339453478 true .nil (.node 6945049299499575613480684063093353454771432695865131110570574935672150269941560985263862883092994172338505753480861144320812088313702645256378850948425999400351263837537327 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 8094063666179 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525514319968179531560753250099009036212183547351344793140239296071969174382228507 false (.node 257526868307882357561730854876500094102542415044012700710360821066731457043346535484440 true .nil (.node 27547364750339 true (.node 17213426691 true .nil .nil) .nil)) (.node 11265 true (.node 1823522621099922658212061638858538604491943042174857044866157629439823914329091748323461805168440111877226446727395415636154085857037177019725319430519718730869933468596864339892986265951547500681513476109768736595572117558637226790921969049167152371359844344650874521667804884874692440144979181224420386338053033912100105681736579768388702 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 6306753111043 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044111094794 true (.node 4836884158379996202677255 true (.node 1354173232781838759296424391313413100566512283335623396200309492025563007799406938974386971461849482368743252726271480624874531 true .nil .nil) (.node 15324420725087806397496801054689094439724179367891566659999694548071584068342806 false (.node 299918331878786900609983375097139624839611388695981722024682746982066174032438594853430999617876281789469 true .nil (.node 8059620354 true (.node 17213426691 true .nil .nil) .nil)) (.node 78343216698362884 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640939442018042721399202197558184601864545809223903441357845 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949973425568340106613180029574747030479350535513443346 true (.node 4836884158379996202677255 true (.node 12858643671374503870627322298333903677397168055098957503908881 true (.node 4836884158379996202677255 true (.node 766434888325602046882625396977312869155832533560296463 true .nil .nil) .nil) .nil) (.node 82941557418947673723407781561035638532586217516390449001905170572258890576017223014641221410395860576014719425303284769 true .nil .nil)) (.node 67401325169167181824949090058711413627161579838868015095656938177009783044689092130710552 true .nil (.node 1539460335363587325314973528427302800308850207434590239969280748150991072830922180574817762645535213380512807662623 true .nil .nil))) .nil) (.node 655078011116546697325919131807901077309268235502608982938576375580114676950037 true .nil (.node 14210876054256718440473572451678516254997512119981757085437843483633397752077489969774827424246648550428 true .nil (.node 12548514529627025033631945290501865130402177816379905449718638928840982898066354440657213721401423823611114002421200700491211628930898017810642911037805571955382569178579210088262281870445265171905391486145113546224035976037676307532975041524838562393982792371272 true .nil .nil)))) (.node 789260827296649074071354976907523143437404432328684559 false (.node 911467880617361073937887748290494203700077145718113613488173295903704084 false (.node 33557506 true .nil (.node 206212958211 false (.node 67401325169167181824949090058711413627161579838868015095656938177009783044689092130710552 true .nil (.node 1539460335363587325314973528427302800308850207434590239969280748150991072830922180574817762645535213380512807662623 true .nil .nil)) .nil)) (.node 39576864580611 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 35412417557926223743012417783091668722497063901392125904246267554973329953034781826815780542189833411335914229144232961088559784229485852830066267306563374273933339789916691665460903593175947739615115390314665873888708725954827578914868597671051749907248137334479181843168946199789838109415727913249920636921925757627261254289130858882167067891103338163426665570632558074432380826133554144370918873448054634832101817258225534152568450777410980293813771575763206238669084818375822903715485634245997407027915766820526642847186356270375325057445810860874457946153671621544435411398543164046184084863285835783850063755877530602517613700087549105 true .nil .nil)))
def atlas38Trie_13 : WordTrie := (.node 39268378194763953933983799324329945811525992297137162869299193410559895107481563211403355375569826779803162619974891868262927395 false (.node 2445942398557023163398 false (.node 63154434900136108921241121762134907501761436408575520248605328126713173188578919447 false (.node 1889207979609066786011513117768714722936304647988535270975147207711260746669723805667717592105917434046184591526282589480791570504633121035705021871031938133883949 false (.node 1269496002887171247659564474346674558040192869803406802450912318304894561754446160677681636161646351137533562096012289199856883519180158955734286041872559850017153124514454264999235615395540766776058403529920342508686424929579905853518765687147983997711193016816199671254442525620843599 false (.node 182222120795117671308766853881022393228798748222377614642059556797103812635357712189221131398231163910322108857700756777207898380926651957711421916631090272774441930922064670766824040309118700168357566452256648213151903064558646157664785415059194869232947516788446543373360866524883839204503731056838521190971912913923524784779716599107533730533047518073376923150759151479564951881780331 true .nil (.node 9754618882 true .nil .nil)) (.node 1362945 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044113015818 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640939442018042721399202197558184601864545809223903441357845 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 3889267714 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525445554265748619031542636141293734279808567587985208914350650247758190846411803 false (.node 33557506 true .nil (.node 19056809630868293225092488744223132859403 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068330761689036263658569126730127355059199364395437075 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 11256116184067 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525514319968179531560753250099009036212183547351344793140239296071969174382853147 false (.node 257526868307882357561730854876500094102542415044012700710360821066731457043346535484440 true .nil (.node 39989307309059 true .nil .nil)) (.node 11265 true (.node 1823522621099922658212061638858538604491943042174857044866157629439823914329091748323461805168440111877226446727395415636154085857037177019725319430519718730869933468596864339892986265951547500681513476109768736595572117558637226790921969049167152371359844344650874521667804884874692440144979181224420386338053033912100105681736579768388702 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 8231536182275 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044111516682 true (.node 4836884158379996202677255 true .nil (.node 15324420725087806397496801054689094439724179367891566659999694548071584069084182 false (.node 299918331878786900609983375097139624839611388695981722024682746982066174032438594853430999617876281789469 true .nil (.node 11776889858 true .nil .nil)) (.node 113678809033335812 true .nil .nil))) (.node 11265 true (.node 3619386427930762640939442018042721399202197558184601864545809223903441357845 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949973425568340106613180029574747030479350535513443346 true (.node 4836884158379996202677255 true (.node 12858643671374503870627322298333903677397168055098957503908881 true .nil .nil) .nil) (.node 67401325169167181824949090058711413627161579838868015095656938177009783044689092130710552 true .nil (.node 1539460335363587325314973528427302800308850207434590239969280748150991072830922180574817762645535213380512807662623 true .nil .nil))) .nil) (.node 655078011116546697325919131807901077309268235502608982938576375580114676950037 true .nil (.node 14210876054256718440473572451678516254997512119981757085437843483633397752077489969774827424246648550428 true .nil (.node 12548514529627025033631945290501865130402177816379905449718638928840982898066354440657213721401423823611114002421200700491211628930898017810642911037805571955382569178579210088262281870445265171905391486145113546224035976037676307532975041524838562393982792371272 true .nil .nil)))) (.node 23395880997338008503689934948446604045301931432306951348183618840054401098690631072478878098038261024280986941539192427945483497901093 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 348490851163098295277951949419101044402834491838045107795821300034264899200595138025216574048024229857645461051985849724437192084444143320583165973049730575069752190850856627593854643251 false (.node 2445942398557023396870 false (.node 63154434900136108921241121762134907501761436408575520248605328126713173188579269655 false (.node 1889207979609066786011513117768714722936304647988535270975147207711260746669723805667717592105917434046184591526282589480791570504633121035705021871031938134397997 false (.node 13897990619627239123886756342180995423483923932693995589925670135412990073410049685408535884863775896109891370241957550207139311335958154970856500020471639631185263642754640933024456237051785283792292427305963811295741838555951151385150530 false (.node 33557506 true .nil (.node 106484041024451434073949134359368940001127185269479999863962006628303607827023072780707195308969484690440882158437273695922071888623150014656347481370763593416639593524507426603292046029394101268092322460533448230711748527718339594591369097774387777932529967069418694721720779919059059977530282128499805708332945391696868436704620069073409918053110977798056162930910543140501512067385252786261530020198042028667999501436274185005436024 true .nil .nil)) (.node 1987585 true (.node 17213426691 true .nil .nil) .nil)) (.node 5617835010 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 430100999613400620630937560156185983193901619751891499458952777074226854761186358947092683599473224453149 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 16067914429443 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208482051419511873158457774043313953527564365122407725692395328967153998000462125935643106720090417440841926269369508894119882518002881037609961729466629968066472310737971 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 11393588700163 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044112141322 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640939442018042721399202197558184601864545809223903441357845 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949973425568340106613180029574747030479350535513443346 true .nil (.node 67401325169167181824949090058711413627161579838868015095656938177009783044689092130710552 true .nil .nil)) .nil) (.node 655078011116546697325919131807901077309268235502608982938576375580114676950037 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 2881142341005611782189678067306559578142930678538526841182052201019646411357256855405615842193007387563469469752046137563895111106072651048342929106537410529598591021464962710471640407142837520404820973090937850371103072922053806525732658904131 false (.node 2445942398557023747078 false (.node 63154434900136108921241121762134907501761436408575520248605328126713173188579783703 false (.node 1889207979609066786011513117768714722936304647988535270975147207711260746669723805667717592105917434046184591526282589480791570504633121035705021871031938135139373 false (.node 233169590591460030265098870692140471314801264346376625915230391806572983667456260142831054784110698784629207255085294082656020968374618532907533205847457119966555504151441445935792835571565004891804589188076452950291900705690320552237368560585796 true .nil (.node 2894849 true .nil .nil)) (.node 8177101826 true (.node 17213426691 true .nil .nil) .nil)) (.node 23148126698499 true (.node 17213426691 true .nil .nil) .nil)) (.node 16205386945539 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044113048586 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640939442018042721399202197558184601864545809223903441357845 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 2749366453251 false (.node 19811877512724464394605431816 true .nil (.node 199681 true (.node 4836884158379996202677255 true .nil (.node 15274124545108996 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 479618992982285221419258759692141033437179670103553235262011585487645827445718293979545026346073600897711398432601735480105408699058992415739675035040141182744296155341819248171226729420148146226971454410673253612717817653754571919257436503415651194717673669748155482684240244241037070565104352750252303565407816498607006305757954264514431956760316669332688452294500287200746304348410203320973386958604146327006563753576499749542168413135836858760316 true (.node 4836884158379996202677255 true (.node 19705814087964809140196657846003845051258573706372801247721858352290684647881062987140757872207119986998545982950432 true .nil .nil) (.node 167766306474476115808340299219977 false (.node 274104037226129256652915652335146776186604475405 false (.node 299918331878786900609983375097139624839611388695981722024682746982066174032438594853430999617876281789469 true .nil (.node 12876110850 true .nil .nil)) (.node 19056809630868293225092479312475084807179 true (.node 4836884158379996202677255 true (.node 19705814087964809140263407440870968946104167686685644528664849404647686992263020738997713808794763341209614038338592 true .nil .nil) (.node 17734603794463706554679690334268220576367735093704478146743697679887110312915818850557708675845147 true .nil .nil)) .nil)) (.node 103683594612368388 true (.node 17213426691 true .nil .nil) .nil))) (.node 273890439661059215536463367092437398827194307586048226696151854700927157802717080318896073569935738776002673946383409187344707643751196916103694996040471003480449410632669110309305477637817902829890700798147842008189293308928459794201469880197016823014067444375903284547341229607873844063153245897120561570029128791136383886292113318039995589798104485343293696887573052614616168 true (.node 4836884158379996202677255 true (.node 19705814087964809140196657846003845051258573706372801247721858352290684647881062987140757872207119986998545982950432 true .nil .nil) (.node 167766306474476115808340299219977 false (.node 274104037226129256652915652335146776186603670541 false (.node 299918331878786900609983375097139624839611388695981722024682746982066174032438594853430999617876281789469 true .nil (.node 8848389122 true (.node 17213426691 true .nil .nil) .nil)) (.node 19056809630868293225092479312475084002315 true (.node 4836884158379996202677255 true (.node 19705814087964809140263407440870968946104167686685644528664849404647686992263020738997713808794763341209614038338592 true .nil .nil) (.node 17734603794463706554679690334268220576367735093704478146743697679887110312915818850557708675845147 true .nil (.node 148592120217324548 true .nil .nil))) .nil)) (.node 72852736086612996 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil))) (.node 9975469665039031297553039924908278274868481197690376930653594993418815165997063507057719284983380344108019771851751962109678006592939017772168530843900626619144895657063213750685824377938700332884147124132744231641640080994793603642466326012892210478978379168660951006735932464793152823644480193618 true (.node 4836884158379996202677255 true (.node 187117892657617687228708801146685311255828951467022 false (.node 316020439017560136778749487460328278464459569184966557043313525778 false (.node 1059555595677521928771189287885637964297071999096935755523225288732742276630226070090021913 true .nil (.node 35108806343683 true .nil .nil)) (.node 368612307235798563907685799507054882093036632635331525840249818130 true .nil .nil)) .nil) (.node 167766306474476115808340299219977 false (.node 274104037226129256652915652335146776186603113485 false (.node 299918331878786900609983375097139624839611388695981722024682746982066174032438594853430999617876281789469 true .nil (.node 6121286658 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044113937418 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092479312475083445259 true (.node 4836884158379996202677255 true (.node 19705814087964809140263407440870968946104167686685644528664849404647686992263020738997713808794763341209614038338592 true .nil .nil) (.node 17734603794463706554679690334268220576367735093704478146743697679887110312915818850557708675845147 true .nil (.node 102838929096942596 true (.node 17213426691 true .nil .nil) .nil))) .nil)) (.node 51595223114128388 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil))) (.node 1199526007942143004176028679 false (.node 19811877512724464394605431816 true .nil (.node 279553 true (.node 4836884158379996202677255 true .nil (.node 20341773922827268 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 21373877789512489613431388170991424114961488468418455998064589017214659764198095984493531708255328082994088542710984372276208301533061003997487246260609423557382746627269634727552162853555421016450783640304428090 true (.node 4836884158379996202677255 true (.node 187117892657617687228708801146685311255828951467022 false (.node 316020439017560136778749487460328278464459569184966557043312993298 false (.node 63154434900136108921241121762134907501761436408575520248605328126713173188579863575 false (.node 2933029568461944992342364063598088014246833299752173111229102176960179053900694823328664838818460170750983296774650534034537746949842070341948029455434890967709933116590028698750943465809376202825758803445594170534597914017861562527587861242508993131138649594610085585062776881609997733598848663977689187299535410873957458819764170495498662499437168603194413552727877329972466485839062284373101 true .nil (.node 8537922562 true (.node 17213426691 true .nil .nil) .nil)) (.node 24282325308419 true (.node 17213426691 true .nil .nil) .nil)) (.node 368612307235798563907685799507054882093036632635331525840249818130 true .nil .nil)) .nil) (.node 167766306474476115808340299219977 false (.node 274104037226129256652915652335146776186602746893 false (.node 299918331878786900609983375097139624839611388695981722024682746982066174032438594853430999617876281789469 true .nil (.node 4283624450 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044112747530 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640939442018042721399202197558184601864545809223903441357845 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092479312475083078667 true (.node 4836884158379996202677255 true (.node 19705814087964809140263407440870968946104167686685644528664849404647686992263020738997713808794763341209614038338592 true .nil .nil) (.node 17734603794463706554679690334268220576367735093704478146743697679887110312915818850557708675845147 true .nil (.node 72008070571187204 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil))) .nil)) (.node 37094999938925572 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140196657846003845051258573706372801247721858352290684647881062987140757872207119986998545982950432 true .nil .nil) .nil)) .nil) .nil))) (.node 2876938141242220702089889132879157639121779879294289520437717173924913826281953840929932535412893750202184723616603168 true (.node 4836884158379996202677255 true (.node 187117892657617687228708801146685311255828951467022 false (.node 316020439017560136778749487460328278464459569184966557043312628754 false (.node 63154434900136108921241121762134907501761436408575520248605328126713173188579331095 false (.node 112605570531431841016501970158142728980559387683185057102152538759187504450662362913353299624080505016218697519687976439619313448258909438091662728789396523 false (.node 828572736333756196199170444191106038432900094160056554868533511103691023026597884306000556946809680867366923283954993690641957855869737917924852518410982702663764720807917850540546039890916026844733916372239472149934112882491917376 false (.node 33557506 true .nil (.node 378307309121522316082849834939483955058848555584574616383950002903648858431122196686712709268513849040630927563150557725701292547240529276330722979240331649930172007470144996240054322380842556189229389431037886933342589646566457757685073704180759222964901295270150185711365833707337356489200084923292497914186703252752873413774108033415185706186335886885592728232747269524444461400373991383191941933663023490187537681524 true .nil .nil)) (.node 34868229440515 true .nil .nil)) (.node 5894738946 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 430100999613400620630937560156185983193901619751891499458952777074226854761186358947092683599473224453149 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 17064598567939 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208482051419511873158457774043313953527564365122407725692395328967153998000462190102276361256402134896881111164781582015374282994994776076034116392477572513172717087755315 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685799507054882093036632635331525840249818130 true .nil .nil)) .nil) (.node 15324420725087806397496801054689094439724179367891566659999694548071584067326998 false (.node 299918331878786900609983375097139624839611388695981722024682746982066174032438594853430999617876281789469 true .nil (.node 3016578050 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044111942666 true (.node 4836884158379996202677255 true (.node 19705814087964809140196657846003845051258573706372801247721858352290684647881062987140757872207119986998545982950432 true .nil .nil) (.node 913406653707492732852506700437613728994035792127722648232743759590169620 true (.node 4836884158379996202677255 true .nil .nil) (.node 147606717221927940 true .nil .nil))) (.node 11265 true (.node 3619386427930762640939442018042721399202197558184601864545809223903441357845 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949973425568340106613180029574747030479350535513443346 true (.node 4836884158379996202677255 true .nil .nil) (.node 67401325169167181824949090058711413627161579838868015095656938177009783044689092130710552 true .nil (.node 1539460335363587325314973528427302800308850207434590239969280748150991072830922180574817762645535213380512807662623 true .nil (.node 331330385431687365766758633688923517903055220338474644924222995217139938088947536951855710749706797100449079926751950119569072852810542927936554349789624676686446148095622228998276467424616528979862788590912311135291 true .nil .nil)))) .nil) (.node 655078011116546697325919131807901077309268235502608982938576375580114676950037 true .nil (.node 14210876054256718440473572451678516254997512119981757085437843483633397752077489969774827424246648550428 true .nil (.node 1304469504856216850563908733519521474786245390245583515713878713235691457537594506576734677428046287768174476122091804880195894961752167607469125180457 true .nil .nil)))) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil))))))))))
def atlas38Trie_14 : WordTrie := (.node 2876938141242220702089889132879157639121779879294289520437717173924913826281953840929932535412893750202184723616603168 false (.node 913406653707492732852506700437613728994035792127722648232743759587679252 true (.node 4836884158379996202677255 true (.node 19705814087964809140263407440870968946104167686685644528664849404647686992263020738997713808794763341209614038338592 true .nil .nil) (.node 17734603794463706554679690334268220576367735093704478146743697679887110312915818850557708675845147 true .nil (.node 50750557598702596 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140263407440870968946104167686685644528664849404647686992263020738997713808794763341209614038338592 true .nil .nil) .nil)) .nil) .nil))) (.node 27944176113525764 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140196657846003845051258573706372801247721858352290684647881062987140757872207119986998545982950432 true .nil .nil) .nil)) .nil) .nil)) (.node 20693153594262532 true (.node 4836884158379996202677255 true (.node 187117892657617687228708801146685311255828951467022 false (.node 316020439017560136778749487460328278464459569184966557043312378898 false (.node 63154434900136108921241121762134907501761436408575520248605328126713173188578966551 false (.node 112605570531431841016501970158142728980559387683185057102152538759187504450662362913353299624080505016218697519687976439619313448258909438091662728788864043 false (.node 828572736333756196199170444191106038432900094160056554868533511103691023026597884306000556946809680867366923283954993690641957855869737917924852518410982702663764720807917850540546039890916026844733916372239472149934112882491917376 false (.node 33557506 true .nil (.node 319720211447957622988713303639400210985230767117 false (.node 657782634493980230951700348367316245964297716602052103129081065253753121887359770784929486855284537538001074838069109456203964501717937211171389809876817690931056654145622491786130396911186652679959103868461362099236538054670099623941385309435074408930711282292633551646886588996822151371337096254257141920375608631996228275857505327349588215013043006840113183580785478759 true .nil (.node 10232910850 true .nil .nil)) .nil)) (.node 24041748405251 true (.node 1025 false (.node 33557506 true .nil (.node 430533571248138029951258310281484653450969407468009617052725818314707248175677777807402675042561544249293439577378939146314880165006637019851074812013851579047133691086364544694446805356874563287187054700196409487170620438295031979325032170171527147784444578888 true .nil .nil)) .nil) .nil)) (.node 4132598786 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525445554265748619031542636141293734279808567587985208914350650247758190846411803 false (.node 33557506 true .nil (.node 19056809630868293225092488744223132998667 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068330761689036263658569126730127355059199364395437075 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 11943503948803 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525514319968179531560753250099009036212183547351344793140239296071969174382945307 false (.node 257526868307882357561730854876500094102542415044012700710360821066731457043346535484440 true .nil (.node 41948382993411 true .nil .nil)) (.node 11265 true (.node 1018766710508675825347905794414763884707650531623533221274409081377174486006190419908494361 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258310281484653450969407468009617052725818314707248175677777807402675042561544249293439577378939146314880165006637019851074812013851579047133691086364544694446805356874563287187054700196409487170620438295031979325032170171527147784444578888 true .nil .nil)) (.node 877678079964010415909651034257674650644710287870349267471297280423387460465643810454484172689672052695597241562542965680660739880121575989830842679816381141074151446685822604276257892023002853187139580362594508489939255337253301571816513 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685799507054882093036632635331525840249818130 true .nil .nil)) .nil) (.node 167766306474476115808340299219977 false (.node 274104037226129256652915652335146776186602320909 false (.node 299918331878786900609983375097139624839611388695981722024682746982066174032438594853430999617876281789469 true .nil (.node 2152297474 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044111385610 true (.node 4836884158379996202677255 true (.node 19705814087964809140196657846003845051258573706372801247721858352290684647881062987140757872207119986998545982950432 true .nil .nil) (.node 913406653707492732852506700437613728994035792127722648232743759589186580 true (.node 4836884158379996202677255 true (.node 19705814087964809140263407440870968946104167686685644528664849404647686992263020738997713808794763341209614038338592 true .nil .nil) (.node 17734603794463706554679690334268220576367735093704478146743697679887110312915818850557708675845147 true .nil .nil)) (.node 101853526101545988 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640939442018042721399202197558184601864545809223903441357845 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949973425568340106613180029574747030479350535513443346 true (.node 4836884158379996202677255 true (.node 12858643671374503870627322298333903677397168055098957503908881 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) (.node 67401325169167181824949090058711413627161579838868015095656938177009783044689092130710552 true .nil (.node 1539460335363587325314973528427302800308850207434590239969280748150991072830922180574817762645535213380512807662623 true .nil (.node 331330385431687365766758633688923517903055220338474644924222995217139938088947536951855710749706797100449079926751950119569072852810542927936554349789624676686446148095622228998276467424616528979862788590912311135291 true .nil .nil)))) .nil) (.node 655078011116546697325919131807901077309268235502608982938576375580114676950037 true .nil (.node 14210876054256718440473572451678516254997512119981757085437843483633397752077489969774827424246648550428 true .nil (.node 1304469504856216850563908733519521474786245390245583515713878713235691457537594506576734677428046287768174476122091804880195894961752167607469125180457 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 4810989767569534123887390799162043564298051452921194690702702524826106514415433290580681352305520806300043185183 true .nil (.node 500613575724386703621769719799345328576759459707448339298128658760560019651718719340410523821613038905928618645643321212511233227679427123452014631979155384130607622584784302171858178774892601649257322388656602502493981284858889055327925610347854308230012070937345151777158186573395988845389769570896096687687270584395758288652468895119707544871847341563321620287954572282983 true .nil .nil)) .nil) (.node 4227716900876138350919214827667387970148264765054454569700197415714819635115906352430625007888575088067773582831955639045507708083093195079311267941964745083544108308340407067856486853803001110523781149866554236531462642948395152143263527817650934843964888958479247422630927420827037134357315099241977463865503258263162148050063922158823584031428335285374566796388 true .nil .nil)) (.node 17734603794463706554679690334268220576367735093704478146743697679887110312915818850557708675845147 true .nil .nil)) (.node 755742681686137696462715274092501409714119701433793396372786470420830756190671838095379103391740998911430951934849362069318881902878173731957841995292608221106674670193590929400044395287540000692164168972213467192757308 true .nil (.node 11031339749590820569928992528700228484488992725419387061234170395761678105832142027842775416681152096547267193342113014640180541019640259951961635711346261619045085005647344381113127058593871716127551851895069194058776422970250146985650687042 true .nil .nil)))))) (.node 1394503176053643733482953008916771653014536585348734177933080256295311289246400416042396705868769050662238279971931160563418147 false (.node 33557506 true .nil (.node 102554495833039961970151672404314541406410228373271590572662605890855515215533628865692338781234203 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092479312475082652683 true (.node 4836884158379996202677255 true (.node 19705814087964809140263407440870968946104167686685644528664849404647686992263020738997713808794763341209614038338592 true .nil .nil) (.node 17734603794463706554679690334268220576367735093704478146743697679887110312915818850557708675845147 true .nil (.node 36250334423499780 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140263407440870968946104167686685644528664849404647686992263020738997713808794763341209614038338592 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 22875942360122372 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 187117892657617687228708801146685311255828951467022 false (.node 316020439017560136778749487460328278464459569184966557043313558546 false (.node 1059555595677521928771189287885637964297071999096935755523225288732742276630227066841285657 true .nil (.node 35933683411971 true .nil .nil)) (.node 368612307235798563907685799507054882093036632635331525840249818130 true .nil .nil)) .nil) .nil)) .nil) .nil))) (.node 597175785664569202882797161596665446578667648485390676144089434172952704033813 false (.node 342311923021652435471717839904658549604045151867730019518037287181599342650606555845043608884908855224623754640445462309922 false (.node 531393565224960429185752040899656023881332946334655730406227748771178097355140148134532035940507179941363589697125981185614806503261468657168135895170328056884862732080960494641 false (.node 42767562332896293933376717886872305526636785596519361094379793329017464621191228197333621436097871151319169009231527882041091930664330027735589696015145875678521908158806655476042521695322253127696833840185 false (.node 1122730136478225435250342511964761195260324407929870 false (.node 7074664237754101096766736800459538577544213705990808222675769375455963267770023199542826989016795444834295757518547245148798459675225086405260317030728032798236604157709601326521549218187486909863530490541177989959133773282570401735642219092451235476946520650149253672107638404394036390958931272711992373925902816112529114202 false (.node 33557506 true .nil (.node 44755728909908680782721972934145027145238517334151328392865180239870079739108037106470775872327176642637707667809360448162580409152392805500034679849 false (.node 13113244890253175864863086172458366988718923030881999558503980644079218708253964601271603304775955286402028897823037357195494713485031484147027143785694795241007684039869961642484211065517391823295687667900835951090782458104764683216507838080730826167978475127732278439397286243352049047588755005869749021134217519802661880021974825100715194113800321812324871467685346135631537089236292869558566921710840446881954680749202557125029222651769059884804317080980279750027984336570748057958420060646572254400996667686770101009942516855483419994751886381717946165525885587145362591 true .nil (.node 11290184706 true .nil .nil)) .nil)) (.node 1584129 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143510728044113466378 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 78056692248036529049978795263897939846886412 false (.node 421776316898810593923634477419176019100776735347837303545465868400213729268300403369046723781852397232490414612791838860397227319842464322311911711710045123684915733630782253075268180718167040595533709611877629038699432948922500084520135383695586182221002450244049397821529499566428246030831071183156647673558955197528 false (.node 33557506 true .nil (.node 44755728909908680782721972934145027145238517334151328392865180239870079739108037106470775872327176642637707667809360448162580409152392805500873542697 false (.node 47593150607645729857697291129719329153403149037957954198293347544521986785967859703479350824965482095384923268387229558011640987157389314446442316403962649534565708301667303326000667465037589628698615072507876258047904587844416871006966002915529076406167493218729299517058422451633442683094363989289350714660650597967730430480421152858157874812866268769115809492782088497115274078841778572896601792184272046470492749998178550327021629761427128181976807310647465903052466320490734262441256185012797823958488109862216387960447215001588982473656591433223148407963 true .nil (.node 11298577410 true .nil .nil)) .nil)) (.node 26619425264643 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 3746616322 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346913078443426976766055898677892897758639485547306160776202454132770997273 false (.node 33557506 true .nil (.node 2667649323338787602348445232757629582002074559578378700784753575317268356031658476976798526783417263188225487936100986490403438159966042201127 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 12858643671374503870627322298333903677397168055098957503908881 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 10912409713667 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 213899221110820790037495689435659147900515168938548488163056948321756118164254902215242575535908855735378185954526843640531792049327677783960587289056367844738928930440660078606704751352290357 false (.node 15291893510179680087447913336823252002224193490376267206031596830808358315363350 true .nil (.node 38614481417219 true .nil .nil)) (.node 11265 true (.node 187117892657617687228708801146685311255828951467022 false (.node 14543559006669901185323513230279570375430541899759229117766996164395415778157349894582317440497440323334673333261147332122118380652671144650566698858494232839461840695492453778549394870677023564131408525988441511953042001196618604577989057213981579611306009970079882961320117345367223104252894528216453817354219040455247666139230798282723061752954844164535622424459130391497832 true .nil (.node 19056809630868293225092479312475082195979 false (.node 4836884158379996219444231 true .nil (.node 599360266461855690065252037703284788888044264252953787019003237900189315923946719666892320534486564641307412230227062433604248949752718647976133362185524092319989628071974545147497478088740641232365115728619305756148506191999584822233260300730621822831196035878188836247060596910496951130433060474522439429349432366815251545 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 6925421409283 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 139575754321584322178068627726732851661107594150422462720040481135278426878284002904151607093557363178061440758413215484513629324195396646 true (.node 4836884158379996202677255 true (.node 19705814087964809140196657846003845051258573706372801247721858352290684647881062987140757872207119986998545982950432 true .nil .nil) (.node 167766306474476115808340299219977 false (.node 157164307503854622604886024895630122367187486924876762615827792304096560219087886816366166114632753064739940117792444988057035086725038429561951363271722 true .nil (.node 19056809630868293225092479312475084962827 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 109173972119733252 true .nil .nil))) (.node 11265 true (.node 215732242341683068330761689036263658569126730127355059199364395437075 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666291625559604602857219544104836614821497872 true (.node 4836884158379996202677255 true (.node 766434888325602046882625396977312869155832533560296463 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) (.node 776119002194897658397788254587174570220556132510074411788999040648887288929526251206839960892264443204116194329731240235553958551440978122180409033278681099852091274864286195404653618 true .nil (.node 17822128442443704796844238538606482733686494746420822286885922477757722678796260181143177391253095081890781529207842829554974942372076054393873512561469825626772719153388646107473579229020186150536709658391609 true .nil .nil))) .nil) (.node 6945049299499575613480684063093353454771432695865131110570574935672150269941560985263862883092994172338505753480861144320812088313702645256378850948425999400351263837537327 true .nil (.node 156528501830698848070265751945213711689807079417454684259485382274826499199474780843802158517711777995258586944571880829556324284123800908669807734573772988884168751398454898704429381528578823304246 true .nil (.node 14351260472620513918351186314911499785435421568110244308912569451552391347170636744421070649777989154281840098321027467842639974789663390404036375922809546303068613001822428382863920647164605543499736607353158241275232798803091850796941982815299 true .nil .nil)))) (.node 82941557418947673723407781561035638532585276705665395807817354058005694986765915196015813080813039983144655131124960289 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 1622778167718138840731533412118207872590303162719442358753128155519246319884910140418624485350997113081451336337893752369771541417896810133325536923630960575194502749375955129031564240272248693344839507090318406998615534802687131928038629821909473871630747774288758848580479319107275084918220048150041367805652459586615606259307328099954719925983754321757023580529428965635131295945940402996157626370810752921027288436515006551670048785475137887721326469372857113064761648030937867971734490530801711347532165873015146860955485001217695862255047872020528645437467653520365044823698282400629582003337600523716556382583953411369467224296015393726844030937584811119061333305200013995349190138584323956307223371465404968664611552402127300777276205550300581911506607304544017687503861318603479379384274754227654900354762950917546505033860478731715468019395863704577741144888616462646179347979686761731226144309100262585757769983922457506502617642729304270464434558384110692949539627468590986588347130050191872483925831432715892524460116006082831264441370837711562357652568690786864298589665211345766152168251201990967781290579384091555103008431720632395395585138764773844946830233425881807093509696980629443163373559151008059505605517093680152689766862616543032437230199800172890343753254666919051235239664715887504237773104928732630323300821773701510395425805541492329405457223078845660600683906944848429202804101 true .nil .nil))))
def atlas38Trie_15 : WordTrie := (.node 6069556398447837751426483850443988937837876800628389224176418430889790121328829142999034806416363233073134427891828080718557351806943891395166349980871789304602554375023663 false (.node 2845373534976836806820979069663837770978938811309198172216707254722610690106263311216815506848918117744836233446612157397166881298663784032165263511158989505952364038273886385340764667341818793276114206156736594420796 false (.node 268271970226014300149575727797842804130217960580709782004269655548397650953439635109901293247226088224283605374428784876970136701835331164366393936690673307966452608250472122931514756067867888125707294450453557443922035452979774905253144053186165301903962902926409 false (.node 21771176663656526738567278193512937814734124357717865639065168984060218250725067780245839015271458862316885862118069331776345763061854401016953233190707436497757387088232306722615829507713644352052032004136785346878912771352014466142264048934519436938063554872291172003628413342050566474302545 false (.node 4598702639014811382785402929007661855786293965476744207 true (.node 17213426691 true .nil .nil) (.node 78056692248036529049978795263897941114121228 false (.node 216837010053708054191443572037439798333603982418278604121946482535252547610668081734730778413988687969752879488737453253092610290545368547813675365155086380924305672536019851660835232840094948383919532584562777386547090334464860916388557234028405534519877599223454018938027469471716708316274547156744081222287362843053333120422122471555485303905179413997740434475062996704600172723072392709773743309720688 true .nil (.node 37755294970883 true .nil .nil)) .nil)) (.node 5248625666 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346911352322310383279468436794714421336484661236167765656743456724314229785 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 15174284317699 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 187951983690921276985133887603428882196131977392410831030482426318607767006001373222840485727325484526552201247727003622340899795389519291398530221197556384966583206955061622559258668034105387079444911160821273540153266538312822208178289862290388416169881778437965663348273592527671915844410797574773542551162172303217562541624714299656167336779451489 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 9159509257219 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1164578131874164266576490958690438993227940002669942378644190463880325818064087158157943098006846396912254249034816706055961242921342508253851720621381589608993043830461196055211896329657540228618500413112966744478659422660327142464 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 12858643671374503870627322298333903677397168055098957503908881 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 187117892657617703451883402158277346462972468495374 true (.node 4836884158379996202677255 true .nil .nil) (.node 541818870918803034929532432020336335532741607324574412706587934493346235694522730469821374758352700691118809932102038552659372189023677208778295854514437400469450809177948417833821618234399077572780248204300238827678088639729448404613910107431253639853657102943877876810 true .nil .nil)) .nil) (.node 4715167884019672960162526888710175607333150267790532539298299984155723528683565037802720175977719900596774987450404670882583250585357805323450491311033901306749562285729462402879427278034683928495739045210821818683192498737911502465280106517347605138092084295 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 3994508619392418213531287827783383644238059692042316149670794564993042491327852263998061074915982023470385068205295408077692678783168420750039256952677310006701775861285746724035185300839929406714983175409304734376254049308583974286802655395636854079663754311 false (.node 1412390540946422043008761314329226625332459457968822801435957622207092812359842208916202343075382624292787630319972803973040787080690840192600828231898034541535642167788832489656706686100020422723871601936037669170702646253981716848092731696446670547187008590218712652784125397827328675480810116856437844 false (.node 8140102585358201090919914019273951852344543053189264888463464048184659427691304635490856430057129389844418685564026790389693620115608761018339850819391909120350730358266504863702493790652091002890203068525035082168063415416872938446796791003018779269883260196042668492632093181464898111817224339881043627294148727831383575462467570348443790431 false (.node 667168070818354127990988325851239351994865240597311773793134948296055019138493225651567049231974053853993393612629575764499059894331951425156890719270944760884465126990517372433440424495657638088663434017459337802901177536544063000382817367468942223601231880553714644477948410655530131610910459704851079327084219250286212497486395369950548445461921535539398512214045361255 false (.node 1122730136478225435250342511964761195260327513078798 false (.node 6730562419226039154173144472599216484694351201974725294353658567923311327054873361237701303261423759376098137151612236979077908447425036562105500512469684764997395742980967817839306453909310913979106656688159090204615213245636433929176554186543042158996965483631553894898179317529250228133568887056428696662168963568613802606508546758624244825749184417733579289766746870437840381302107213418360822167356496059572923537848117911072663750008400869646620511534143847592239589556790234246 true .nil (.node 3222529 true .nil .nil)) (.node 52956987908272679933042943336491346866874258320093835944041159909040026340989493180078879755247425888696991611104087240935049879079951880694320289720273450711985991884604262510555753580120108315471745923393269294336285527997509486676618271758455673182544324996354091557320682426681582068415746216715591046858693298634938386339449791374057696304833054849446811438859834178947881655085451904123499782305166924886715694866126518879418909910540515389001150655568043638130110221555607445718284703495530749030032057981107965072 true .nil .nil)) (.node 7522601986 true (.node 17213426691 true .nil .nil) .nil)) (.node 21326515145731 true (.node 17213426691 true .nil .nil) .nil)) (.node 12699602805763 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 579171765595722680037034578318808368515509083520427996649500925324238005903814889284116529608790552062832024783269649893349820448935276411103746604450477973223071488189167553140294687591237018694968222833011444439191853187604390048222996776495954218518789468856016904812255371521966686612095390487792220156095973870680 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 766434888325602046882625396977312869155832533560296463 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 1166634275174914693562190154961581053013541806611028296484369406840720069919879024046439177282378121951037871909375835797286249023521070676513361052529914846303275946123390656392773853262161712168729649156535481140635149918211499718964395121247905183403309416025933568808011 false (.node 531393565224960429185752040899656023881332946334655730406227748771178097355140148134532035940507179941363589697125981185614806503261468657168135895170328056884862732080960842801 false (.node 953748510348196162647653457073216205956197835873312452234351187670779345125289183084688838688510280308105901705816669760608355235397004268983840059578721014798396360979815044852048158392004311063832421400960575139886183344108013708844236458690122821 false (.node 444254659734897259837307584963091685195766133300912183600963421766323866275936853832379843583765362939428533957632823646089810113593482326232743390434330667475865751333195510140862747341185931876612390459591018348791375324011352505328286012296350141125923826260412166920975612165440781669219953824295421239886074754687581907818241663593806226805549728458828072140884089531472490068165015098210277391529669675379574732225304200074058330786643910716073402444611047715215678024626605658165161912647791918572113972524040019466331908713728729630586746218729585105286039854659937824100862263126735539873370277645837991195004079619879326507987279970513367149573872371311801608771346289483145240361825935867918337787360838098432190205455285894508442712037454336917985336459155044266081105053118764379603894088645611133718487862922663567674047501434587489271649221080179982538952250932594558020652704473513980239097798122587915389948108034185707199842259110287531499697517574429665915523619820124254618458642532248255443360152652090652 true .nil (.node 32393564695555 true .nil .nil)) (.node 5458402306 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 15655480089603 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 164252307605961378359304127892449103750904886373450127723732588047058350907421387796230075862110619821835558571428013453719351519108737099525524408288237268562576476438003354976804433345972749473586402094818933934946588308220786248657440535438949374377245472553574336171665928931379119571854355446564619461629395044620624390955454643940445 false (.node 41777840376259507460607823980376582720812056037258019182325220615619091621458992825096508636609348133067216381993296630716455978166318437365782244882208803460428301682003054651503412696020062874026230046983626885911221771750982216891121491662248935171645108085410421839984099461740474721010116444768507389905949554509512288658793259778554939236117922181873111063368376999118380676202 false (.node 249455430270332621404785056780165981060902516909683356564952448959380092024091184964400158285599380671595059369051172250607476869461815307298487887383400798808648972076207066950716729835799030710630232221745797498038740775577226611987462202198788885669010077874707940296627181748322088531541256726254664545595979301174196769373691119114152925710508275080807899088212022339689272664526331106734454670089462567841842718616693 true .nil (.node 30640722961411 true .nil .nil)) (.node 17889425308675 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 111523392375964213536453272540478484678762785250160573186359169989246637892528172113978618140082326559239310896896725162053216637167133242895078719927731351154891233888531215497437604051809181249621363725024175167006880901139554010189254471565757227889783667344903987629925136507055132537594711170995296256115961804057712400980147586327808496175360845002684835011443262795075290406378734101544116739759174997221851337952615053634573800517633954491642719622974591 false (.node 4500856791227410732698264293621613058938358851742053445998544933381065843938462701199997735488053482973862492625552600498461408996218947376106494216949751273187696162381552908400576269737930218548826431770860631205087875954299527216811532459419783481747996886567521270859 true (.node 17213426691 true .nil .nil) (.node 21807710917635 true (.node 17213426691 true .nil .nil) .nil)) (.node 408955277064053519757719467236411699883246214248103281445557110858836265507873522941612366213412172943351893798145143950596575544884929690409260306213100314741028434165687442856772368298474191942829717240031239567395550748657908766201179326253473201288418639623536576766331953886687399535792431325610385117595261974028216519151343867884099139009080335443509701130856158464647705633562948515197414875723681973361 false (.node 5071320595213951757613038240781047221147090495201188892431822272700864300853105086220203890079852694460655248591565636481882267292959685086780741766135923886331325865879629833576491682757877707336665754033374229588112437055251156839586790765532049446144407971870508877766521552645183976051135942353413062566616829357422088674354196671318551438250538324834923256214462054585795869959233873953330578215350995157189780913095420385680975999459732157519102274110861505665 true .nil (.node 25416481987587 true (.node 17213426691 true .nil .nil) .nil)) (.node 38571611075776510639320477455372649928144774320703912821148826112964494279992980667367108388216098813519374373729613869184015250815723463859950805396900084225948873389481947651447222903976512123157042349280371977164787880880376674297373053797030547979963190016564150652251533225980809693376749617915514318588557538339848844519830641797474290134957353224380676531540983193344489740958106367650909764518797584238112656242404434322463384665032684517336249055442672700830301437591361263333500267994709502615354851533982867822594460230608173519172448567390682655369518457970674830251096697150600274752387326077633654126078012702829351249071 false (.node 136568259336712977073799036202787253400384505224655785914967444444628439104813399191431364352057352113368018682143759292154614038501513155097067638604715047964494198978394537663387298064428911607145561164507314981111348222146607332876614270764502711867153751093210194517283035837563792039949725270641683240537428742952333824386118320731048530762898529 true .nil (.node 31121918733315 true .nil .nil)) (.node 40559430914010702043571873281956410791636070140819789490464334305236603047272936449703461807602845949732465207829734669812091618809769245083918107896814378181274242144639106887851824596269029887107437487545400883912859527574452543514504243146053866894453398239512477483696383142989 false (.node 63154434900136108921241121762134907501761436408575520248605328126713173188580121623 false (.node 7738195884478737555503157730380655505147103838161040469914202962785324018359188708014971257265837809853172086891653486513322272786977263762247769583746818603606195246 true .nil (.node 9888883714 true .nil .nil)) (.node 28166033038339 true (.node 17213426691 true .nil .nil) .nil)) (.node 1026851093671366248358087683306973583362524886039259972653720797167749661726789157307758349711374520573832224002919686137381251939001705358173698055488609125087809783544813239775378278067601760895898574158285222123290563750133482579771956491509254013647072180486534964482566632315085540621967260613632020733976766347141860501525330962339164701857187812142713621237001487444481187014676224399136722970983617468466857869178264777764335181643186493486437414464111281112794898556688270469 false (.node 4598702639014811382785402929007661855786171647929629711 true .nil (.node 19056809630868293225092479312474715278347 true (.node 4836884158379996202677255 true (.node 194548402498834978736413021722270932024666415729116995750425772973434763500620076828477623714623295011287204719990149293227432405372901619630775858909306160040697381651653775799696604756062185991517398231644935931961028514708529817730998736659476821470354357991193774460445141769887166614083883963293740021959594866077986838728826009186355945825207726459670240825865745742287790011411554163020442807600799389056527848551763283882954414233984213043490671669679492887438753514384425184142288473879291456422773781550649342429828684214837677222920572778268723424551762634793937182735521 true .nil .nil) .nil) .nil)) (.node 17189038833295117855973743437200689941463571046975847713407544059644395971207842327600851258012456368112442443830650784275907850831348450226313150662082652332207568566470223761205771546604169360320274782823674305165156283491769931981929148493635002196479369252067537456455736516923921993561566287676072853812145967911001033006642715415002369170657211879355157348245618968616972477099711221045533703485869278690106005907987841742391349984464220988028357433679679345687907012555820563347955461068422967283006960271948669918392390594180772381641663057110190535156121518772334024216148723666577812644 true (.node 4836884158379996202677255 true .nil .nil) .nil))))))))))

def atlas38Trie : Fin 16 → WordTrie
  | ⟨0, _⟩ => atlas38Trie_0
  | ⟨1, _⟩ => atlas38Trie_1
  | ⟨2, _⟩ => atlas38Trie_2
  | ⟨3, _⟩ => atlas38Trie_3
  | ⟨4, _⟩ => atlas38Trie_4
  | ⟨5, _⟩ => atlas38Trie_5
  | ⟨6, _⟩ => atlas38Trie_6
  | ⟨7, _⟩ => atlas38Trie_7
  | ⟨8, _⟩ => atlas38Trie_8
  | ⟨9, _⟩ => atlas38Trie_9
  | ⟨10, _⟩ => atlas38Trie_10
  | ⟨11, _⟩ => atlas38Trie_11
  | ⟨12, _⟩ => atlas38Trie_12
  | ⟨13, _⟩ => atlas38Trie_13
  | ⟨14, _⟩ => atlas38Trie_14
  | ⟨15, _⟩ => atlas38Trie_15
  | ⟨_ + 16, h⟩ => False.elim (by omega)

def W_Atlas38 (w : Word) : Prop := ∃ (c : Fin 16) (ns : List Nat), TrieMem ns (atlas38Trie c) ∧ w = decWord ns
def B_Atlas38 (w : Word) : Prop := ∃ (c : Fin 16) (ns : List Nat), TrieMem ns (atlas38Trie c) ∧ w = invWord (decWord ns)

theorem Atlas38_inv_iff (w : Word) : B_Atlas38 w ↔ W_Atlas38 (invWord w) := by
  constructor
  · rintro ⟨c, ns, hm, rfl⟩; rw [invWord_invWord]; exact ⟨c, ns, hm, rfl⟩
  · rintro ⟨c, ns, hm, hw⟩; exact ⟨c, ns, hm, by rw [← hw, invWord_invWord]⟩

def atlas38ObsU : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 100, .neg 70, .neg 80, .pos 1, .pos 70, .neg 79, .neg 112, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 138, .neg 70, .neg 80, .neg 90, .neg 102, .neg 115, .neg 124, .pos 1, .pos 115, .pos 102, .pos 90, .pos 80, .pos 70, .neg 123, .neg 146, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 123, .neg 70, .neg 80, .neg 90, .neg 102, .neg 115, .pos 1, .pos 102, .pos 90, .pos 80, .pos 70, .neg 114, .neg 130, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 114, .neg 70, .neg 80, .neg 90, .neg 102, .pos 1, .pos 90, .pos 80, .pos 70, .neg 101, .neg 122, .pos 1, .pos 101, .neg 70, .neg 80, .neg 90, .pos 1, .pos 80, .pos 70, .neg 100, .neg 113, .neg 301, .neg 355, .neg 424, .neg 506, .neg 1, .pos 7, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 100, .neg 70, .neg 80, .pos 1, .pos 70, .neg 79, .neg 112, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas38ObsV : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 13, .neg 21, .neg 29]
  | ⟨1, _⟩ => [.pos 1068, .pos 889, .pos 740, .pos 617, .pos 112, .pos 79, .neg 70, .neg 1, .pos 80, .pos 70, .neg 100, .neg 1, .pos 113, .pos 100, .neg 70, .neg 80, .neg 1, .pos 90, .pos 80, .pos 70, .neg 101, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 122, .pos 101, .neg 70, .neg 80, .neg 90, .neg 1, .pos 102, .pos 90, .pos 80, .pos 70, .neg 114, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 130, .pos 114, .neg 70, .neg 80, .neg 90, .neg 102, .neg 1, .pos 115, .pos 102, .pos 90, .pos 80, .pos 70, .neg 123, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 146, .pos 123, .neg 70, .neg 80, .neg 90, .neg 102, .neg 115, .neg 1, .pos 124, .pos 115, .pos 102, .pos 90, .pos 80, .pos 70, .neg 138, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 147, .pos 138, .neg 139, .neg 520]
  | ⟨2, _⟩ => [.pos 158, .pos 149, .pos 143, .pos 136, .pos 112, .pos 79, .neg 70, .neg 1, .pos 80, .pos 70, .neg 100, .neg 1, .pos 113, .pos 100, .neg 70, .neg 80, .neg 1, .pos 90, .pos 80, .pos 70, .neg 101, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas38ObsM1 : Word := [.pos 1]
def atlas38ObsM2 : Word := [.pos 79]
def atlas38ObsM3 : Word := [.neg 70]
def atlas38ObsPre : Word := [.pos 3, .neg 5]
def atlas38ObsTail : Word := [.neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
def atlas38ObsP1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 123, .neg 70, .neg 80, .neg 90, .neg 102, .neg 115, .pos 1, .pos 102, .pos 90, .pos 80, .pos 70, .neg 114, .neg 130, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 124, .pos 115, .pos 102, .pos 90, .pos 80, .pos 70, .neg 138, .neg 147, .neg 154, .pos 1, .pos 147, .pos 138, .neg 139, .neg 165, .neg 182, .pos 1, .pos 165, .pos 139, .neg 138, .neg 147, .pos 1, .pos 138, .neg 70, .neg 80, .neg 90, .neg 102, .neg 115, .neg 124, .pos 1, .pos 115, .pos 102, .pos 90, .pos 80, .pos 70, .neg 123, .neg 146, .neg 204, .neg 234, .neg 277, .neg 323, .neg 1, .pos 7, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 123, .neg 70, .neg 80, .neg 90, .neg 102, .neg 115, .pos 1, .pos 102, .pos 90, .pos 80, .pos 70, .neg 114, .neg 130, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas38ObsQ1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 13, .neg 21, .neg 29]
  | ⟨1, _⟩ => [.pos 945, .pos 789, .pos 653, .pos 269, .pos 130, .pos 114, .neg 70, .neg 80, .neg 90, .neg 102, .neg 1, .pos 115, .pos 102, .pos 90, .pos 80, .pos 70, .neg 123, .neg 1, .pos 146, .pos 123, .neg 70, .neg 80, .neg 90, .neg 102, .neg 115, .neg 1, .pos 124, .pos 115, .pos 102, .pos 90, .pos 80, .pos 70, .neg 138, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 147, .pos 138, .neg 139, .neg 201, .neg 1, .pos 457, .pos 201, .pos 139, .neg 138, .neg 147, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 138, .neg 70, .neg 80, .neg 90, .neg 102, .neg 115, .neg 124, .pos 1, .pos 115, .pos 102, .pos 90, .pos 80, .pos 70, .neg 123, .neg 146, .neg 1, .pos 204, .pos 146, .pos 123, .neg 70, .neg 80, .neg 90, .neg 102, .neg 115, .neg 1, .pos 124, .pos 115, .pos 102, .pos 90, .pos 80, .pos 70, .neg 138, .neg 1, .pos 147, .pos 138, .neg 139, .neg 165, .pos 1, .pos 139, .neg 70, .neg 80, .neg 90, .neg 102, .neg 115, .neg 124, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 80, .pos 70, .neg 155, .neg 276, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7]
  | ⟨2, _⟩ => [.pos 256, .pos 222, .pos 196, .pos 177, .pos 130, .pos 114, .neg 70, .neg 80, .neg 90, .neg 102, .neg 1, .pos 115, .pos 102, .pos 90, .pos 80, .pos 70, .neg 123, .neg 1, .pos 146, .pos 123, .neg 70, .neg 80, .neg 90, .neg 102, .neg 115, .neg 1, .pos 124, .pos 115, .pos 102, .pos 90, .pos 80, .pos 70, .neg 138, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas38ObsP2 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 112]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 101, .neg 70, .neg 80, .neg 90, .pos 1, .pos 80, .pos 70, .neg 100, .neg 113, .pos 1, .pos 100, .neg 70, .neg 80, .pos 1, .pos 70, .neg 79, .neg 112, .neg 136, .pos 1, .pos 112]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 70, .neg 79, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 112]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas38ObsQ2 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 70, .neg 1, .pos 80, .pos 70, .neg 100, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 113, .pos 100, .neg 70, .neg 80, .neg 1, .pos 90, .pos 80, .pos 70, .neg 101, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 122, .pos 101, .neg 70, .neg 80, .neg 90, .neg 1, .pos 102, .pos 90, .pos 80, .pos 70, .neg 114, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 130, .pos 114, .neg 70, .neg 80, .neg 90, .neg 102, .neg 1, .pos 115, .pos 102, .pos 90, .pos 80, .pos 70, .neg 123, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 146, .pos 123, .neg 70, .neg 80, .neg 90, .neg 102, .neg 115, .neg 1, .pos 124, .pos 115, .pos 102, .pos 90, .pos 80, .pos 70, .neg 138, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 147, .pos 138, .neg 139, .neg 616]
  | ⟨1, _⟩ => [.neg 70, .neg 1, .pos 80, .pos 70, .neg 100, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.neg 70, .neg 1, .pos 80, .pos 70, .neg 100, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 254, .pos 220, .pos 194, .pos 174, .pos 113, .pos 100, .neg 70, .neg 80, .neg 1, .pos 90, .pos 80, .pos 70, .neg 101, .neg 1, .pos 122, .pos 101, .neg 70, .neg 80, .neg 90, .neg 1, .pos 102, .pos 90, .pos 80, .pos 70, .neg 114, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 130, .pos 114, .neg 70, .neg 80, .neg 90, .neg 102, .neg 1, .pos 115, .pos 102, .pos 90, .pos 80, .pos 70, .neg 123, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas38ObsP3 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 112, .pos 79]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 101, .neg 70, .neg 80, .neg 90, .pos 1, .pos 80, .pos 70, .neg 100, .neg 113, .pos 1, .pos 100, .neg 70, .neg 80, .pos 1, .pos 70, .neg 79, .neg 112, .neg 136, .pos 1, .pos 112, .pos 79]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 70, .neg 79, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 112, .pos 79]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas38ObsQ3 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 1, .pos 80, .pos 70, .neg 100, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 113, .pos 100, .neg 70, .neg 80, .neg 1, .pos 90, .pos 80, .pos 70, .neg 101, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 122, .pos 101, .neg 70, .neg 80, .neg 90, .neg 1, .pos 102, .pos 90, .pos 80, .pos 70, .neg 114, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 130, .pos 114, .neg 70, .neg 80, .neg 90, .neg 102, .neg 1, .pos 115, .pos 102, .pos 90, .pos 80, .pos 70, .neg 123, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 146, .pos 123, .neg 70, .neg 80, .neg 90, .neg 102, .neg 115, .neg 1, .pos 124, .pos 115, .pos 102, .pos 90, .pos 80, .pos 70, .neg 138, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 147, .pos 138, .neg 139, .neg 738]
  | ⟨1, _⟩ => [.neg 1, .pos 80, .pos 70, .neg 100, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.neg 1, .pos 80, .pos 70, .neg 100, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 506, .pos 424, .pos 355, .pos 301, .pos 113, .pos 100, .neg 70, .neg 80, .neg 1, .pos 90, .pos 80, .pos 70, .neg 101, .neg 1, .pos 122, .pos 101, .neg 70, .neg 80, .neg 90, .neg 1, .pos 102, .pos 90, .pos 80, .pos 70, .neg 114, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 130, .pos 114, .neg 70, .neg 80, .neg 90, .neg 102, .neg 1, .pos 115, .pos 102, .pos 90, .pos 80, .pos 70, .neg 123, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 146, .pos 123, .neg 70, .neg 80, .neg 90, .neg 102, .neg 115, .neg 1, .pos 124, .pos 115, .pos 102, .pos 90, .pos 80, .pos 70, .neg 138, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private theorem atlas38Trie_0_ok : checkTrieNfa4 m4_3 atlas38Signed atlas38Trie_0 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas38Trie_1_ok : checkTrieNfa4 m4_3 atlas38Signed atlas38Trie_1 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas38Trie_2_ok : checkTrieNfa4 m4_3 atlas38Signed atlas38Trie_2 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas38Trie_3_ok : checkTrieNfa4 m4_3 atlas38Signed atlas38Trie_3 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas38Trie_4_ok : checkTrieNfa4 m4_3 atlas38Signed atlas38Trie_4 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas38Trie_5_ok : checkTrieNfa4 m4_3 atlas38Signed atlas38Trie_5 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas38Trie_6_ok : checkTrieNfa4 m4_3 atlas38Signed atlas38Trie_6 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas38Trie_7_ok : checkTrieNfa4 m4_3 atlas38Signed atlas38Trie_7 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas38Trie_8_ok : checkTrieNfa4 m4_3 atlas38Signed atlas38Trie_8 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas38Trie_9_ok : checkTrieNfa4 m4_3 atlas38Signed atlas38Trie_9 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas38Trie_10_ok : checkTrieNfa4 m4_3 atlas38Signed atlas38Trie_10 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas38Trie_11_ok : checkTrieNfa4 m4_3 atlas38Signed atlas38Trie_11 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas38Trie_12_ok : checkTrieNfa4 m4_3 atlas38Signed atlas38Trie_12 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas38Trie_13_ok : checkTrieNfa4 m4_3 atlas38Signed atlas38Trie_13 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas38Trie_14_ok : checkTrieNfa4 m4_3 atlas38Signed atlas38Trie_14 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas38Trie_15_ok : checkTrieNfa4 m4_3 atlas38Signed atlas38Trie_15 true [0] m4_1 false [] = true := Eq.refl true

private theorem atlas38Trie_all_ok : ∀ c : Fin 16, checkTrieNfa4 m4_3 atlas38Signed (atlas38Trie c) true [0] m4_1 false [] = true
  | ⟨n, hn⟩ => by
    match n, hn with
    | 0, _ => exact atlas38Trie_0_ok
    | 1, _ => exact atlas38Trie_1_ok
    | 2, _ => exact atlas38Trie_2_ok
    | 3, _ => exact atlas38Trie_3_ok
    | 4, _ => exact atlas38Trie_4_ok
    | 5, _ => exact atlas38Trie_5_ok
    | 6, _ => exact atlas38Trie_6_ok
    | 7, _ => exact atlas38Trie_7_ok
    | 8, _ => exact atlas38Trie_8_ok
    | 9, _ => exact atlas38Trie_9_ok
    | 10, _ => exact atlas38Trie_10_ok
    | 11, _ => exact atlas38Trie_11_ok
    | 12, _ => exact atlas38Trie_12_ok
    | 13, _ => exact atlas38Trie_13_ok
    | 14, _ => exact atlas38Trie_14_ok
    | 15, _ => exact atlas38Trie_15_ok
    | _ + 16, h => exact False.elim (by omega)

private theorem atlas38_obs_diag : ∀ i : Fin 3, W_Atlas38 (atlas38ObsU i ++ atlas38ObsV i)
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨5, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas38_obs_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas38 (atlas38ObsU i ++ atlas38ObsV j) :=
  fin3_lt_cases
    ⟨⟨15, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩

private theorem atlas38_obs_ann : ∀ i : Fin 3, B_Atlas38 (atlas38ObsU i ++ ((List.replicate (4 + 1) atlas38ObsM1 ++ [atlas38ObsM2, atlas38ObsM3]).flatten ++ atlas38ObsTail))
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas38_obs_pre : W_Atlas38 (atlas38ObsPre ++ atlas38ObsTail) :=
  ⟨⟨9, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))), by rfl⟩

private theorem atlas38_obs_p1_diag : ∀ i : Fin 3, W_Atlas38 ((atlas38ObsP1 i ++ atlas38ObsM1) ++ atlas38ObsQ1 i)
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨4, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨7, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas38_obs_p1_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas38 ((atlas38ObsP1 i ++ atlas38ObsM1) ++ atlas38ObsQ1 j) :=
  fin3_lt_cases
    ⟨⟨12, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
    ⟨⟨6, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
    ⟨⟨6, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))), by rfl⟩

private theorem atlas38_obs_p2_diag : ∀ i : Fin 3, W_Atlas38 ((atlas38ObsP2 i ++ atlas38ObsM2) ++ atlas38ObsQ2 i)
  | ⟨0, _⟩ => ⟨⟨13, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas38_obs_p2_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas38 ((atlas38ObsP2 i ++ atlas38ObsM2) ++ atlas38ObsQ2 j) :=
  fin3_lt_cases
    ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))), by rfl⟩
    ⟨⟨4, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))), by rfl⟩
    ⟨⟨4, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))))))))), by rfl⟩

private theorem atlas38_obs_p3_diag : ∀ i : Fin 3, W_Atlas38 ((atlas38ObsP3 i ++ atlas38ObsM3) ++ atlas38ObsQ3 i)
  | ⟨0, _⟩ => ⟨⟨10, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas38_obs_p3_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas38 ((atlas38ObsP3 i ++ atlas38ObsM3) ++ atlas38ObsQ3 j) :=
  fin3_lt_cases
    ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
    ⟨⟨5, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))))))), by rfl⟩
    ⟨⟨5, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))))))))))), by rfl⟩
end

/-- Concrete `EmThreeFactorObsSchema 4` (`1^5`, coupled-left-quintic active `e4`) instantiation on `Cpl_R5L7_zc6e4(8973)`! -/
def atlas38ObsE4Schema : EmThreeFactorObsSchema 4 W_Atlas38 B_Atlas38 where
  u := atlas38ObsU; v := atlas38ObsV; hdiag := atlas38_obs_diag; hupper := atlas38_obs_upper
  m1 := atlas38ObsM1; m2 := atlas38ObsM2; m3 := atlas38ObsM3; pre := atlas38ObsPre; tail := atlas38ObsTail
  hann := atlas38_obs_ann; hpre := atlas38_obs_pre
  p1 := atlas38ObsP1; q1 := atlas38ObsQ1; hdiag1 := atlas38_obs_p1_diag; hupper1 := atlas38_obs_p1_upper
  p2 := atlas38ObsP2; q2 := atlas38ObsQ2; hdiag2 := atlas38_obs_p2_diag; hupper2 := atlas38_obs_p2_upper
  p3 := atlas38ObsP3; q3 := atlas38ObsQ3; hdiag3 := atlas38_obs_p3_diag; hupper3 := atlas38_obs_p3_upper

theorem atlas38NFA4_certifies : NFAPromiseCertifies atlas38NFA4 W_Atlas38 B_Atlas38 := by
  constructor
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_3 atlas38Signed rfl (atlas38Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact (evalNfa4Nat_iff m4_3 atlas38Nfa4OpNat ns hpd.1).mp hc.2.1
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_3 atlas38Signed rfl (atlas38Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    intro hacc
    rw [← decWord_invWordNat hpd.1] at hacc
    have ht := (evalNfa4Nat_iff m4_3 (signedOpAt atlas38Signed) (invWordNat ns) (invWordNat_ge_one hpd.1)).mpr hacc
    rw [hc.2.2] at ht; cases ht

/-- Concrete `ActiveEmSideBSchema 4` instantiation for `Cpl_R5L7_zc6e4(8973)`! -/
def atlas38SideBSchema : ActiveEmSideBSchema 4 W_Atlas38 B_Atlas38 where
  obs := atlas38ObsE4Schema
  A4 := atlas38NFA4Dec
  hA4 := atlas38NFA4_certifies

/-- `[机证]` 38TH ATLAS FAMILY `Cpl_R5L7_zc6e4(8973)` (`48`c / `56` AST, `3,774` UNFILTERED WORDS):
    Direct instantiation of `theorem_general_em_3factor_obs_forces_rK_ge_4_every_field` at `m = 4` (`1^5`)
    proves `4 <= r_K` over EVERY `[FieldK K]` (char 0 AND every finite characteristic), 100% constructively! -/
theorem theorem_Atlas38_CplR5L7Zc6E4_rK_ge_4_every_field (K : Type) [FieldK K] :
    utCplR5L7Zc6E4.isClosed 0 = true ∧
    utCplR5L7Zc6E4.astSize = 56 ∧
    (∀ w, B_Atlas38 w ↔ W_Atlas38 (invWord w)) ∧
    (∀ w, W_Atlas38 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas38 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas38 B_Atlas38) := by
  refine ⟨utCplR5L7Zc6E4_isClosed, utCplR5L7Zc6E4_astSize, Atlas38_inv_iff, ?_, ?_,
    theorem_general_em_3factor_obs_forces_rK_ge_4_every_field K 4 W_Atlas38 B_Atlas38 atlas38ObsE4Schema⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_3 atlas38Signed rfl (atlas38Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_3 atlas38Signed rfl (atlas38Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩

/-- `[机证]` 38TH ATLAS FAMILY CROWN JEWEL (`Cpl_R5L7_zc6e4(8973)`, `48`c / `56` AST, `3,774` UNFILTERED WORDS):
    Direct instantiation of `theorem_universal_dormant_vs_active_em_dichotomy` at `m = 4` proves
    EXACT Side-B `4 = r_K = r_+ = r_NFA` over EVERY `[OrderedFieldK K]` (pushing cumulative Atlas
    to `38 / 38` and `66,430 > 65,000` unfiltered words!), 100% constructively! -/
theorem theorem_Atlas38_CplR5L7Zc6E4_exact_rK_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utCplR5L7Zc6E4.isClosed 0 = true ∧
    utCplR5L7Zc6E4.astSize = 56 ∧
    (∀ w, B_Atlas38 w ↔ W_Atlas38 (invWord w)) ∧
    (∀ w, W_Atlas38 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas38 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas38 B_Atlas38) ∧
    SignedPromiseCertifies (decNfaToNonNeg K atlas38NFA4Dec).rep W_Atlas38 B_Atlas38 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_Atlas38 B_Atlas38) ∧
    NonNegPromiseCertifies (decNfaToNonNeg K atlas38NFA4Dec) W_Atlas38 B_Atlas38 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_Atlas38 B_Atlas38) ∧
    NFAPromiseCertifies atlas38NFA4 W_Atlas38 B_Atlas38 := by
  have hbase := theorem_Atlas38_CplR5L7Zc6E4_rK_ge_4_every_field K
  have hdich := (theorem_universal_dormant_vs_active_em_dichotomy K).2 4 W_Atlas38 B_Atlas38 atlas38SideBSchema
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1,
    hdich.1, hdich.2.1, hdich.2.2.1, hdich.2.2.2.1, hdich.2.2.2.2.1, hdich.2.2.2.2.2⟩

end Track71L1Atlas38SideB
