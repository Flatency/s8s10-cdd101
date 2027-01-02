/-!
# Sprint 74A1 Pillar 2 (44th Atlas Family -- HISTORIC FIRST `5,000+`-Word 4-Way Coupled `T4096` Single Family & SMASHING `85,000+` Words (`85,554` Total!)):
# `Cpl_4way_R5L7R5R5_zc6e4(13750)` (`68`c / `76` AST, `5,646` Unfiltered Words)
# Exact Side-B Closure `omega = 3 < 4 = r_K = r_+ = r_NFA` Over Every `[OrderedFieldK K]` -- Pure-Kernel Constructive Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  100% constructive foundations (strictly `[propext, Quot.sound]` only!).
* **MAXIMAL SYMMETRIC 3D `K_4`-FREE 4-WAY COUPLED ACTIVE-`e4` SIDE-B CLOSURE (`T4096` ENGINE!)**:
  `utCpl4wayR5L7R5R5Zc6E4 = (lam x. (((R_5 x)(L_7 x))(R_5 x))(R_5 x)) zc6_e4` (`68`c / `76` AST, zero Church numerals!)
  activates `EmThreeFactorObsSchema 4` (`1^5`, `mid = [1, 1, 1, 1, 1, 172, -151]`) at step `13,750`
  (`2,823` pos + `2,823` neg = `5,646` unfiltered words, `maxL = 2,675 > 2,048`, strictly `K_4`-free `omega = 3`,
  setting an all-time first `5,000+`-word single-family record and lifting the cumulative Pure-Kernel Atlas to
  `44 / 44` families & `85,554 > 85,000` unfiltered words!).
* Verified via 16-case strict-WHNF compressed weight-balanced 13-bit (`8192`) Radix Prefix Trie (`WordTrie`, `16` chunks) +
  zero-check signed-pair `T4096` NFA4 engine (`217` custom matrices, `init = 1, acc = 1`, `1,899` full, `1,685` zero, `±1 = I_4`).
-/

namespace Track74A1Atlas44SideB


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


-- SECTION 7: RADIX-TRIE 13-BIT UNPACKER + ZERO-CHECK SIGNED `T4096` NFA4 ENGINE
--   (`T4096` + 13-BIT `8192` ENGINE: SUPPORTS UP TO `maxL = 4,095`, `3.2x+` PREFIX SHARING!)
-- ============================================================================

def B104_73 : Nat := 20282409603651670423947251286016

def unpack73WordAcc : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | k + 8, n, acc =>
      withStrictNat (Nat.mod n B104_73) fun c =>
      withStrictNat (Nat.div n B104_73) fun n' =>
      withStrictNat (Nat.mod c 8192) fun a0 =>
      withStrictNat (Nat.div c 8192) fun c1 =>
      withStrictNat (Nat.mod c1 8192) fun a1 =>
      withStrictNat (Nat.div c1 8192) fun c2 =>
      withStrictNat (Nat.mod c2 8192) fun a2 =>
      withStrictNat (Nat.div c2 8192) fun c3 =>
      withStrictNat (Nat.mod c3 8192) fun a3 =>
      withStrictNat (Nat.div c3 8192) fun c4 =>
      withStrictNat (Nat.mod c4 8192) fun a4 =>
      withStrictNat (Nat.div c4 8192) fun c5 =>
      withStrictNat (Nat.mod c5 8192) fun a5 =>
      withStrictNat (Nat.div c5 8192) fun c6 =>
      withStrictNat (Nat.mod c6 8192) fun a6 =>
      withStrictNat (Nat.div c6 8192) fun a7 =>
        unpack73WordAcc k n' (a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: acc)
  | k + 1, n, acc =>
      withStrictNat (Nat.mod n 8192) fun a0 =>
      withStrictNat (Nat.div n 8192) fun n' =>
        unpack73WordAcc k n' (a0 :: acc)

def unpack73Word (v : Nat) : List Nat :=
  unpack73WordAcc (Nat.mod v 1024) (Nat.div v 1024) []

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

structure T4096 (α : Type) where
  lo : T2048 α
  hi : T2048 α

def getT4096 {α : Type} (t : T4096 α) (d : α) (k : Nat) : α :=
  match Nat.blt k 2048 with
  | true => getT2048 t.lo d k
  | false => withStrictNat (Nat.sub k 2048) fun k' => getT2048 t.hi d k'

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
      match stepMask4 op m with
      | ⟨false, false, false, false⟩ => m4_0
      | ⟨true, true, true, true⟩ => evalNfa4Ops m4_15 rest
      | ⟨true, true, true, false⟩ => evalNfa4Ops m4_7 rest
      | ⟨true, true, false, true⟩ => evalNfa4Ops m4_11 rest
      | ⟨true, true, false, false⟩ => evalNfa4Ops m4_3 rest
      | ⟨true, false, true, true⟩ => evalNfa4Ops m4_13 rest
      | ⟨true, false, true, false⟩ => evalNfa4Ops m4_5 rest
      | ⟨true, false, false, true⟩ => evalNfa4Ops m4_9 rest
      | ⟨true, false, false, false⟩ => evalNfa4Ops m4_1 rest
      | ⟨false, true, true, true⟩ => evalNfa4Ops m4_14 rest
      | ⟨false, true, true, false⟩ => evalNfa4Ops m4_6 rest
      | ⟨false, true, false, true⟩ => evalNfa4Ops m4_10 rest
      | ⟨false, true, false, false⟩ => evalNfa4Ops m4_2 rest
      | ⟨false, false, true, true⟩ => evalNfa4Ops m4_12 rest
      | ⟨false, false, true, false⟩ => evalNfa4Ops m4_4 rest
      | ⟨false, false, false, true⟩ => evalNfa4Ops m4_8 rest

theorem evalNfa4Ops_m4_0 : ∀ ops : List Nfa4Op, evalNfa4Ops m4_0 ops = m4_0
  | [] => rfl
  | op :: rest => by
      dsimp only [evalNfa4Ops]
      have h0 : stepMask4 op m4_0 = m4_0 := by cases op <;> rfl
      rw [h0]; rfl

theorem evalNfa4Ops_cons (op : Nfa4Op) (ops : List Nfa4Op) (m : Mask4) :
    evalNfa4Ops m (op :: ops) = evalNfa4Ops (stepMask4 op m) ops := by
  dsimp only [evalNfa4Ops]
  rcases h : stepMask4 op m with ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3
  · exact (evalNfa4Ops_m4_0 ops).symm
  all_goals rfl

def withStrictStack {α : Type} (s : Stack) (k : Stack → α) : α :=
  match s with
  | [] => k []
  | h :: t => k (h :: t)

theorem withStrictStack_eq {α : Type} (s : Stack) (k : Stack → α) :
    withStrictStack s k = k s := by cases s <;> rfl

def withStrictMask4 {α : Type} (m : Mask4) (k : Mask4 → α) : α :=
  match m with
  | ⟨true, true, true, true⟩ => k m4_15
  | ⟨true, true, true, false⟩ => k m4_7
  | ⟨true, true, false, true⟩ => k m4_11
  | ⟨true, true, false, false⟩ => k m4_3
  | ⟨true, false, true, true⟩ => k m4_13
  | ⟨true, false, true, false⟩ => k m4_5
  | ⟨true, false, false, true⟩ => k m4_9
  | ⟨true, false, false, false⟩ => k m4_1
  | ⟨false, true, true, true⟩ => k m4_14
  | ⟨false, true, true, false⟩ => k m4_6
  | ⟨false, true, false, true⟩ => k m4_10
  | ⟨false, true, false, false⟩ => k m4_2
  | ⟨false, false, true, true⟩ => k m4_12
  | ⟨false, false, true, false⟩ => k m4_4
  | ⟨false, false, false, true⟩ => k m4_8
  | ⟨false, false, false, false⟩ => k m4_0

theorem withStrictMask4_eq {α : Type} (m : Mask4) (k : Mask4 → α) :
    withStrictMask4 m k = k m := by
  rcases m with ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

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
  | here (e : Nat) (c s : WordTrie) : TrieMem (unpack73Word e) (.node e true c s)
  | child (e : Nat) (h : Bool) (c s : WordTrie) (w : List Nat) :
      TrieMem w c → TrieMem (unpack73Word e ++ w) (.node e h c s)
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
      match fwdSignedSeg fS (unpack73Word e) ok stk m4 rk ops with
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
      rcases hseg : fwdSignedSeg fS (unpack73Word e) ok stk m4 rk ops with ⟨ok', stk', m4', rk', ops'⟩
      rw [hseg] at hchk; dsimp only at hchk
      have hInv' :
          ok' = (pref ++ unpack73Word e).all (fun k => Nat.ble 1 k) ∧
          stk' = evalWord (decWord (pref ++ unpack73Word e)) [0] ∧
          m4' = evalNfa4AuxNat (signedOpAt fS) m4_1 (pref ++ unpack73Word e) ∧
          (rk' = true → ∃ k ∈ pref ++ unpack73Word e, signedOpAt fS (invNat k) = .zero) ∧
          (rk' = false → ∀ m, evalNfa4Ops m ops' = evalNfa4AuxNat (signedOpAt fS) m (invWordNat (pref ++ unpack73Word e))) := by
        cases rk with
        | true =>
            dsimp only [fwdSignedSeg] at hseg
            rcases hk : fwdSignedKilled fS (unpack73Word e) ok stk m4 with ⟨a, b, c⟩
            rw [hk] at hseg; cases hseg
            have hs := fwdSignedKilled_spec fS h1 (unpack73Word e) ok stk m4
            rw [hk] at hs; dsimp only at hs
            refine ⟨?_, ?_, ?_, ?_, fun hf => by cases hf⟩
            · rw [hs.1, hok, List.all_append]
            · rw [hs.2.1, hstk, decWord_append, evalWord_append]
            · rw [hs.2.2, hm4, evalNfa4AuxNat_append]
            · intro _; rcases hrkt rfl with ⟨k, hkm, hkz⟩; exact ⟨k, List.mem_append_left _ hkm, hkz⟩
        | false =>
            dsimp only [fwdSignedSeg] at hseg
            have hs := fwdSignedUnkilled_spec fS h1 (unpack73Word e) ok stk m4 ops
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
                                    have hmI : invNat k ∈ invWordNat (pref ++ unpack73Word e) := by
                                      unfold invWordNat; exact List.mem_map_of_mem (List.mem_reverse.mpr hkm)
                                    have hn0 := evalNfa4AuxNat_m4_0_of_mem (signedOpAt fS)
                                      (invWordNat (pref ++ unpack73Word e)) m4_1 ⟨invNat k, hmI, hkz⟩
                                    unfold evalNfa4Nat; rw [hn0]; exact hit_m4_0 acc
                                | false =>
                                    simp only [Bool.false_eq_true, ite_false, Bool.not_eq_true'] at hHereB
                                    unfold evalNfa4Nat; rw [← hInv'.2.2.2.2 rfl m4_1]; exact hHereB
              | child _ _ _ _ w' hw' =>
                  have hc := ihC (pref ++ unpack73Word e) ok' stk' m4' rk' ops'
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
-- SECTION 6: 44TH ATLAS FAMILY `Cpl_4way_R5L7R5R5_zc6e4(13750)` (`68`c / `76` AST, `5,646` WORDS)
--   MAXIMAL SYMMETRIC 3D `K_4`-FREE 4-WAY COUPLED ACTIVE-`e4` `1^5` OBSTRUCTION SIDE-B CLOSURE (`4 = r_K = r_+ = r_NFA`)
--   HISTORIC FIRST `5,000+`-WORD SINGLE FAMILY -- PUSHES GLOBAL ATLAS TO `44 / 44` & `85,554 > 85,000` WORDS!
-- ============================================================================

def utZc6E4Body : UTerm := (.lam (.lam (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 5)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.app (.var 5) (.app (.var 6) (.var 0))))))) (.app (.var 1) (.var 0)))))))))))
def utDriver4wayR5L7R5R5 : UTerm :=
  (.lam (.app (.app (.app (.app (.var 0) (.app (.var 0) (.app (.var 0) (.app (.var 0) (.var 0))))) (.app (.app (.app (.app (.app (.app (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.app (.var 0) (.app (.var 0) (.app (.var 0) (.app (.var 0) (.var 0)))))) (.app (.var 0) (.app (.var 0) (.app (.var 0) (.app (.var 0) (.var 0)))))))

/-- `68`-cell / `76`-AST zero-Church closed UTLC term `utCpl4wayR5L7R5R5Zc6E4` (4-way coupled active-`e4` Side-B family). -/
def utCpl4wayR5L7R5R5Zc6E4 : UTerm := .app utDriver4wayR5L7R5R5 utZc6E4Body

theorem utCpl4wayR5L7R5R5Zc6E4_isClosed : utCpl4wayR5L7R5R5Zc6E4.isClosed 0 = true := rfl
theorem utCpl4wayR5L7R5R5Zc6E4_astSize : utCpl4wayR5L7R5R5Zc6E4.astSize = 76 := rfl

private def a44_d8 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a44_8_0_0_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨(.mat m4_0 m4_0 m4_1 m4_0), .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a44_8_0_0_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_0_0_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_0_0_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_0_0_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_0_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a44_8_0_0_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a44_8_0_0_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_0_1_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_12 m4_1 m4_2), (.mat m4_11 m4_1 m4_5 m4_10)⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a44_8_0_1_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_0_1_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_7 m4_7 m4_3 m4_11)⟩ ⟨.id, .id⟩
private def a44_8_0_1_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a44_8_0_1_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_5 m4_15 m4_3 m4_11)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_0_1_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_5 m4_15 m4_3 m4_11)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a44_8_0_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_0_2_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_0_2_4 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_8 m4_0 m4_4), .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩
private def a44_8_0_2_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_2 m4_1 m4_8 m4_4), (.mat m4_14 m4_4 m4_6 m4_1)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩
private def a44_8_0_2_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_8 m4_0 m4_4), .id⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a44_8_0_2_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_0_3_0 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_4 m4_8 m4_0), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩
private def a44_8_0_3_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_8 m4_0 m4_6), .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_0_3_2 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_0 m4_1 m4_2), .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩
private def a44_8_0_3_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a44_8_0_3_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨(.mat m4_0 m4_4 m4_8 m4_0), .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_0_3_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_1 m4_0 m4_0), .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_0 m4_0 m4_8 m4_4), .full⟩
private def a44_8_0_3_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_0 m4_2 m4_4), (.mat m4_15 m4_4 m4_15 m4_5)⟩
private def a44_8_0_3_7 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_2 m4_12 m4_0 m4_3), (.mat m4_2 m4_5 m4_0 m4_0)⟩ ⟨(.mat m4_1 m4_3 m4_8 m4_5), (.mat m4_9 m4_3 m4_4 m4_6)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_0_4_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_1 m4_0), .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .full⟩ ⟨.full, .full⟩
private def a44_8_0_4_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_1 m4_6 m4_0 m4_9), (.mat m4_5 m4_2 m4_12 m4_0)⟩ ⟨.id, .id⟩
private def a44_8_0_4_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_1 m4_0 m4_0), .full⟩ ⟨.id, .id⟩
private def a44_8_0_4_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_0_4_4 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_1 m4_4 m4_1 m4_10), (.mat m4_3 m4_12 m4_4 m4_10)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_1), .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩
private def a44_8_0_4_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a44_8_0_4_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨(.mat m4_2 m4_6 m4_1 m4_8), (.mat m4_13 m4_5 m4_2 m4_5)⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_1 m4_0), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩
private def a44_8_0_4_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_2 m4_1 m4_0 m4_4), (.mat m4_5 m4_6 m4_0 m4_8)⟩ ⟨.id, .id⟩
private def a44_8_0_5_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_0_5_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_0 m4_2 m4_1), (.mat m4_3 m4_5 m4_8 m4_11)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a44_8_0_5_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_0_5_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a44_8_0_5_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_0_5_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a44_8_0_6_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_0_6_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_0_6_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a44_8_0_6_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩
private def a44_8_0_6_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_0_7_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a44_8_0_7_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a44_8_0_7_3 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_0 m4_2 m4_8), (.mat m4_2 m4_5 m4_5 m4_13)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_0_7_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_0 m4_0 m4_1 m4_0), .full⟩ ⟨.id, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a44_8_0_7_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩
private def a44_8_0_7_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_1_0_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a44_8_1_0_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_1_0_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨(.mat m4_0 m4_0 m4_1 m4_4), (.mat m4_10 m4_5 m4_5 m4_13)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_1_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_0 m4_0 m4_1 m4_0), .full⟩ ⟨.id, .full⟩ ⟨.id, .id⟩
private def a44_8_1_0_6 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.id, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_0 m4_0 m4_1 m4_0), .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a44_8_1_0_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩
private def a44_8_1_1_0 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_2 m4_2 m4_0 m4_3), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_1_1_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_1 m4_8 m4_0 m4_0), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_1_1_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨(.mat m4_0 m4_0 m4_2 m4_12), .id⟩ ⟨(.mat m4_10 m4_0 m4_0 m4_4), (.mat m4_0 m4_1 m4_8 m4_0)⟩ ⟨.full, .id⟩ ⟨.id, .id⟩
private def a44_8_1_1_4 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_8 m4_0 m4_0 m4_2), (.mat m4_0 m4_1 m4_0 m4_1)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_0 m4_1 m4_0 m4_0), (.mat m4_0 m4_0 m4_5 m4_8)⟩ ⟨(.mat m4_0 m4_8 m4_9 m4_10), .full⟩ ⟨.zero, .full⟩
private def a44_8_1_1_5 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨(.mat m4_1 m4_4 m4_0 m4_0), (.mat m4_2 m4_0 m4_4 m4_4)⟩ ⟨(.mat m4_1 m4_2 m4_0 m4_5), .id⟩ ⟨.full, (.mat m4_4 m4_0 m4_4 m4_4)⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_2), (.mat m4_0 m4_0 m4_4 m4_0)⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_6), (.mat m4_2 m4_4 m4_3 m4_0)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_1_1_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_1_2_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.full, (.mat m4_0 m4_0 m4_2 m4_0)⟩ ⟨(.mat m4_0 m4_9 m4_4 m4_5), (.mat m4_4 m4_9 m4_10 m4_1)⟩ ⟨.id, (.mat m4_1 m4_0 m4_1 m4_0)⟩ ⟨.id, .id⟩ ⟨(.mat m4_0 m4_0 m4_1 m4_0), .full⟩
private def a44_8_1_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.id, .full⟩ ⟨(.mat m4_0 m4_4 m4_0 m4_10), (.mat m4_8 m4_0 m4_0 m4_8)⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_4 m4_0 m4_0 m4_4)⟩ ⟨.id, .id⟩
private def a44_8_1_2_2 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_0 m4_1 m4_0), .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_1), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_1_2_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.id, .full⟩ ⟨(.mat m4_0 m4_4 m4_0 m4_2), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_1_2_6 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_0 m4_5 m4_10), .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_1_2_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨(.mat m4_5 m4_0 m4_8 m4_0), (.mat m4_1 m4_0 m4_0 m4_4)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_6 m4_0 m4_6 m4_0), (.mat m4_4 m4_0 m4_0 m4_1)⟩
private def a44_8_1_3_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_4 m4_1), .id⟩ ⟨.full, .id⟩ ⟨.id, (.mat m4_8 m4_4 m4_1 m4_8)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_1_3_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, (.mat m4_3 m4_0 m4_13 m4_9)⟩ ⟨.full, (.mat m4_0 m4_4 m4_0 m4_1)⟩ ⟨(.mat m4_8 m4_0 m4_8 m4_2), (.mat m4_0 m4_10 m4_3 m4_0)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_1_3_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.id, .id⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_1_3_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_1_3_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_0 m4_1 m4_0 m4_0)⟩ ⟨(.mat m4_0 m4_9 m4_0 m4_4), (.mat m4_13 m4_0 m4_0 m4_2)⟩ ⟨.id, (.mat m4_0 m4_0 m4_8 m4_8)⟩ ⟨(.mat m4_5 m4_8 m4_0 m4_0), (.mat m4_0 m4_1 m4_0 m4_8)⟩ ⟨.zero, .full⟩
private def a44_8_1_3_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.full, .id⟩ ⟨.full, .id⟩ ⟨.id, (.mat m4_0 m4_0 m4_0 m4_6)⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_1_3_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_0 m4_1 m4_0 m4_0)⟩ ⟨.zero, .full⟩ ⟨(.mat m4_1 m4_0 m4_0 m4_1), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩
private def a44_8_1_4_0 : T8 Nfa4SignedOp := T8.mk ⟨.full, .full⟩ ⟨(.mat m4_0 m4_4 m4_0 m4_4), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_4), .full⟩ ⟨(.mat m4_0 m4_8 m4_0 m4_0), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_1_4_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_2 m4_4), .full⟩ ⟨(.mat m4_0 m4_2 m4_0 m4_0), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_1_4_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_1_4_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨(.mat m4_0 m4_12 m4_0 m4_2), .id⟩
private def a44_8_1_4_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, (.mat m4_11 m4_0 m4_5 m4_0)⟩ ⟨.id, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_0 m4_0 m4_8 m4_1)⟩ ⟨(.mat m4_8 m4_0 m4_4 m4_0), (.mat m4_5 m4_1 m4_8 m4_1)⟩ ⟨.full, .id⟩
private def a44_8_1_4_7 : T8 Nfa4SignedOp := T8.mk ⟨.full, .full⟩ ⟨.full, .id⟩ ⟨(.mat m4_0 m4_10 m4_3 m4_9), (.mat m4_5 m4_8 m4_1 m4_0)⟩ ⟨(.mat m4_2 m4_0 m4_0 m4_8), .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨(.mat m4_8 m4_4 m4_0 m4_0), .full⟩ ⟨(.mat m4_1 m4_0 m4_0 m4_8), .full⟩
private def a44_8_1_5_0 : T8 Nfa4SignedOp := T8.mk ⟨.full, (.mat m4_0 m4_5 m4_0 m4_0)⟩ ⟨(.mat m4_8 m4_0 m4_2 m4_4), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.full, .full⟩
private def a44_8_1_5_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_4 m4_9 m4_0), (.mat m4_2 m4_1 m4_0 m4_12)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_1_5_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_6 m4_0), .id⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_1_5_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_0 m4_8 m4_0 m4_0)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_1_5_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, (.mat m4_1 m4_1 m4_0 m4_0)⟩ ⟨(.mat m4_0 m4_8 m4_1 m4_4), (.mat m4_0 m4_3 m4_0 m4_13)⟩ ⟨(.mat m4_4 m4_2 m4_1 m4_2), (.mat m4_12 m4_0 m4_0 m4_10)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩
private def a44_8_1_5_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.full, (.mat m4_1 m4_4 m4_0 m4_0)⟩ ⟨.id, (.mat m4_8 m4_1 m4_12 m4_7)⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_4 m4_13 m4_2 m4_12)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩
private def a44_8_1_6_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, (.mat m4_0 m4_0 m4_0 m4_2)⟩ ⟨.full, .zero⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_8 m4_0 m4_0), .id⟩ ⟨.zero, .full⟩
private def a44_8_1_6_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_1_6_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨(.mat m4_8 m4_0 m4_6 m4_0), .full⟩
private def a44_8_1_6_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, (.mat m4_1 m4_0 m4_0 m4_0)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_1_6_6 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_0 m4_0 m4_4), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_1_6_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_2 m4_2 m4_4), (.mat m4_0 m4_4 m4_1 m4_4)⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_1), .id⟩ ⟨.full, .id⟩
private def a44_8_1_7_0 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_4 m4_0 m4_0 m4_1), (.mat m4_5 m4_0 m4_2 m4_1)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨(.mat m4_2 m4_5 m4_1 m4_1), (.mat m4_9 m4_4 m4_8 m4_0)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_1_7_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_9 m4_0 m4_8), (.mat m4_0 m4_13 m4_0 m4_0)⟩ ⟨.full, (.mat m4_0 m4_0 m4_5 m4_1)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_1_7_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_4 m4_8), .id⟩ ⟨.zero, .full⟩
private def a44_8_1_7_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨(.mat m4_4 m4_11 m4_10 m4_10), (.mat m4_2 m4_10 m4_0 m4_0)⟩ ⟨(.mat m4_0 m4_4 m4_0 m4_1), .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a44_8_1_7_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_2_0_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_2_0_1 : T8 Nfa4SignedOp := T8.mk ⟨.full, (.mat m4_1 m4_8 m4_0 m4_0)⟩ ⟨(.mat m4_1 m4_8 m4_4 m4_4), (.mat m4_2 m4_1 m4_8 m4_4)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.full, .full⟩
private def a44_8_2_0_2 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_1 m4_0 m4_0 m4_1)⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_0 m4_1 m4_1 m4_0)⟩ ⟨(.mat m4_0 m4_0 m4_2 m4_8), (.mat m4_1 m4_8 m4_0 m4_4)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a44_8_2_0_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_0 m4_0 m4_0 m4_2)⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_12), (.mat m4_8 m4_0 m4_15 m4_5)⟩
private def a44_8_2_0_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_8 m4_1 m4_0), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_2_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_0 m4_8 m4_0), .id⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_2_0_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_4), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_2_0_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_4 m4_1 m4_0), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_2_1_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_3 m4_0 m4_2 m4_4)⟩ ⟨.zero, .full⟩
private def a44_8_2_1_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_4 m4_2 m4_10), (.mat m4_0 m4_9 m4_0 m4_4)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_8), .id⟩ ⟨.full, .id⟩ ⟨(.mat m4_2 m4_9 m4_0 m4_12), .full⟩
private def a44_8_2_1_6 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨(.mat m4_8 m4_0 m4_0 m4_1), (.mat m4_7 m4_8 m4_1 m4_0)⟩ ⟨.id, (.mat m4_5 m4_0 m4_12 m4_1)⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨(.mat m4_0 m4_0 m4_1 m4_2), .full⟩
private def a44_8_2_1_7 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_0 m4_0 m4_12), .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_2_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_2_2_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_2 m4_8), .id⟩ ⟨.zero, .full⟩
private def a44_8_2_2_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, (.mat m4_0 m4_0 m4_1 m4_0)⟩ ⟨(.mat m4_14 m4_1 m4_2 m4_1), (.mat m4_6 m4_9 m4_2 m4_4)⟩
private def a44_8_2_2_4 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_4 m4_0 m4_2 m4_1), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩
private def a44_8_2_3_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_0 m4_0 m4_0 m4_8)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_2_3_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_1 m4_0 m4_0 m4_0)⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_2), (.mat m4_5 m4_8 m4_0 m4_0)⟩
private def a44_8_2_3_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, (.mat m4_0 m4_0 m4_0 m4_12)⟩ ⟨.full, (.mat m4_0 m4_0 m4_4 m4_8)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩
private def a44_8_2_3_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_0 m4_1 m4_0 m4_0)⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_4), (.mat m4_9 m4_5 m4_0 m4_3)⟩ ⟨.full, (.mat m4_0 m4_0 m4_0 m4_9)⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩
private def a44_8_2_3_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_2 m4_0 m4_0 m4_0)⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_4 m4_0 m4_3), (.mat m4_0 m4_5 m4_15 m4_0)⟩
private def a44_8_2_3_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_2 m4_0 m4_9 m4_0), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_2_3_6 : T8 Nfa4SignedOp := T8.mk ⟨.full, .zero⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_5), (.mat m4_0 m4_0 m4_9 m4_4)⟩ ⟨.full, (.mat m4_0 m4_8 m4_0 m4_0)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_2_3_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_2_4_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_0 m4_1 m4_4), .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩
private def a44_8_2_4_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_2_4_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_4), .id⟩ ⟨.zero, .full⟩
private def a44_8_2_5_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_2_5_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_1 m4_0 m4_1 m4_8)⟩
private def a44_8_2_5_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_2_5_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_2_5_6 : T8 Nfa4SignedOp := T8.mk ⟨.full, (.mat m4_0 m4_0 m4_4 m4_0)⟩ ⟨(.mat m4_4 m4_8 m4_0 m4_0), (.mat m4_0 m4_4 m4_1 m4_8)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_2_6_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_2_6_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, (.mat m4_1 m4_2 m4_0 m4_0)⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_4), (.mat m4_0 m4_3 m4_1 m4_12)⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.id, .id⟩
private def a44_8_2_6_6 : T8 Nfa4SignedOp := T8.mk ⟨.full, (.mat m4_0 m4_1 m4_0 m4_0)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_2_6_7 : T8 Nfa4SignedOp := T8.mk ⟨.full, (.mat m4_1 m4_0 m4_0 m4_1)⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_2), (.mat m4_4 m4_11 m4_0 m4_1)⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_2_7_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_0 m4_0 m4_2 m4_0)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_2_7_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_1 m4_0 m4_12), (.mat m4_8 m4_0 m4_5 m4_0)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_2_7_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩
private def a44_8_2_7_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_3_0_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_3_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_0 m4_0 m4_0 m4_8)⟩ ⟨(.mat m4_0 m4_0 m4_3 m4_4), (.mat m4_0 m4_0 m4_0 m4_1)⟩ ⟨.full, .id⟩ ⟨(.mat m4_4 m4_0 m4_1 m4_6), (.mat m4_1 m4_0 m4_8 m4_4)⟩ ⟨.zero, .full⟩
private def a44_8_3_0_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_3_1_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_3_1_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a44_8_3_1_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_8 m4_0 m4_1), (.mat m4_1 m4_9 m4_0 m4_0)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_3_1_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_3_1_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_0 m4_0 m4_0 m4_2)⟩
private def a44_8_3_1_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_3_1_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩
private def a44_8_3_2_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_3_2_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩
private def a44_8_3_2_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_0 m4_4 m4_0 m4_1)⟩ ⟨.zero, .full⟩
private def a44_8_3_3_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_0 m4_1 m4_1 m4_0)⟩
private def a44_8_3_3_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_0 m4_0 m4_0 m4_1)⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_3_3_6 : T8 Nfa4SignedOp := T8.mk ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_3_4_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_3_4_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩
private def a44_8_3_4_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a44_8_3_5_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_3_5_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_3_5_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, (.mat m4_0 m4_8 m4_0 m4_0)⟩ ⟨(.mat m4_0 m4_0 m4_1 m4_0), (.mat m4_1 m4_0 m4_0 m4_0)⟩ ⟨.full, .zero⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩
private def a44_8_3_5_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_3_5_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a44_8_3_5_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a44_8_3_5_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_3_6_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a44_8_3_6_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩
private def a44_8_3_6_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a44_8_3_6_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a44_8_3_7_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_3_7_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_3_7_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_2 m4_4 m4_0 m4_0)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_3_7_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_3_7_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a44_8_3_7_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_3_7_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_4_0_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_4_0_1 : T8 Nfa4SignedOp := T8.mk ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_4_0_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_4_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.full, .zero⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_4_1_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_4_1_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a44_8_4_1_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_4_1_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_4_1_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a44_8_4_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a44_8_4_2_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_4_2_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_4_2_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_4_2_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_4_2_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_4_3_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a44_8_4_3_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a44_8_4_3_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a44_8_4_3_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_4_3_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_4_4_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a44_8_4_4_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a44_8_4_4_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a44_8_4_4_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a44_8_4_4_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_4_5_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a44_8_4_5_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a44_8_4_5_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_4_5_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_4_6_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_4_6_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a44_8_4_6_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a44_8_4_6_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_4_6_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a44_8_4_7_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_4_7_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a44_8_4_7_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a44_8_4_7_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a44_8_5_0_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a44_8_5_0_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a44_8_5_0_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a44_8_5_1_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a44_8_5_1_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a44_8_5_1_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a44_d64 : T64 Nfa4SignedOp := T64.mk a44_d8 a44_d8 a44_d8 a44_d8 a44_d8 a44_d8 a44_d8 a44_d8
private def a44_64_0_0 : T64 Nfa4SignedOp := T64.mk a44_8_0_0_0 a44_8_0_0_1 a44_8_0_0_2 a44_8_0_0_3 a44_8_0_0_4 a44_8_0_0_5 a44_8_0_0_6 a44_8_0_0_7
private def a44_64_0_1 : T64 Nfa4SignedOp := T64.mk a44_8_0_0_6 a44_8_0_1_1 a44_8_0_1_2 a44_8_0_1_3 a44_8_0_1_4 a44_8_0_0_2 a44_8_0_1_6 a44_8_0_1_7
private def a44_64_0_2 : T64 Nfa4SignedOp := T64.mk a44_8_0_0_1 a44_8_0_2_1 a44_8_0_1_2 a44_8_0_2_3 a44_8_0_2_4 a44_8_0_2_5 a44_8_0_2_6 a44_8_0_2_7
private def a44_64_0_3 : T64 Nfa4SignedOp := T64.mk a44_8_0_3_0 a44_8_0_3_1 a44_8_0_3_2 a44_8_0_3_3 a44_8_0_3_4 a44_8_0_3_5 a44_8_0_3_6 a44_8_0_3_7
private def a44_64_0_4 : T64 Nfa4SignedOp := T64.mk a44_8_0_4_0 a44_8_0_4_1 a44_8_0_4_2 a44_8_0_4_3 a44_8_0_4_4 a44_8_0_4_5 a44_8_0_4_6 a44_8_0_4_7
private def a44_64_0_5 : T64 Nfa4SignedOp := T64.mk a44_8_0_5_0 a44_8_0_5_1 a44_8_0_5_2 a44_8_0_0_7 a44_8_0_5_4 a44_8_0_5_5 a44_8_0_5_6 a44_d8
private def a44_64_0_6 : T64 Nfa4SignedOp := T64.mk a44_8_0_6_0 a44_8_0_1_4 a44_8_0_0_1 a44_8_0_6_3 a44_8_0_6_4 a44_8_0_0_1 a44_8_0_6_6 a44_8_0_6_7
private def a44_64_0_7 : T64 Nfa4SignedOp := T64.mk a44_8_0_7_0 a44_8_0_7_1 a44_d8 a44_8_0_7_3 a44_8_0_0_1 a44_8_0_7_5 a44_8_0_7_6 a44_8_0_7_7
private def a44_64_1_0 : T64 Nfa4SignedOp := T64.mk a44_8_1_0_0 a44_8_0_7_0 a44_8_1_0_2 a44_8_1_0_3 a44_8_0_1_2 a44_8_1_0_5 a44_8_1_0_6 a44_8_1_0_7
private def a44_64_1_1 : T64 Nfa4SignedOp := T64.mk a44_8_1_1_0 a44_8_0_0_1 a44_8_1_1_2 a44_8_1_1_3 a44_8_1_1_4 a44_8_1_1_5 a44_8_1_1_6 a44_8_0_0_1
private def a44_64_1_2 : T64 Nfa4SignedOp := T64.mk a44_8_1_2_0 a44_8_1_2_1 a44_8_1_2_2 a44_8_1_2_3 a44_8_0_0_1 a44_8_0_0_1 a44_8_1_2_6 a44_8_1_2_7
private def a44_64_1_3 : T64 Nfa4SignedOp := T64.mk a44_8_1_3_0 a44_8_1_3_1 a44_8_1_3_2 a44_8_0_0_1 a44_8_1_3_4 a44_8_1_3_5 a44_8_1_3_6 a44_8_1_3_7
private def a44_64_1_4 : T64 Nfa4SignedOp := T64.mk a44_8_1_4_0 a44_8_1_4_1 a44_8_1_4_2 a44_8_0_0_1 a44_8_1_4_4 a44_8_0_0_1 a44_8_1_4_6 a44_8_1_4_7
private def a44_64_1_5 : T64 Nfa4SignedOp := T64.mk a44_8_1_5_0 a44_8_1_5_1 a44_8_1_5_2 a44_8_0_0_1 a44_8_0_0_1 a44_8_1_5_5 a44_8_1_5_6 a44_8_1_5_7
private def a44_64_1_6 : T64 Nfa4SignedOp := T64.mk a44_8_1_6_0 a44_8_1_6_1 a44_8_1_6_2 a44_8_0_0_1 a44_8_1_6_4 a44_8_0_0_1 a44_8_1_6_6 a44_8_1_6_7
private def a44_64_1_7 : T64 Nfa4SignedOp := T64.mk a44_8_1_7_0 a44_8_1_7_1 a44_8_1_7_2 a44_8_0_0_1 a44_8_1_7_4 a44_8_0_0_1 a44_8_0_0_1 a44_8_1_7_7
private def a44_64_2_0 : T64 Nfa4SignedOp := T64.mk a44_8_2_0_0 a44_8_2_0_1 a44_8_2_0_2 a44_8_2_0_3 a44_8_2_0_4 a44_8_2_0_5 a44_8_2_0_6 a44_8_2_0_7
private def a44_64_2_1 : T64 Nfa4SignedOp := T64.mk a44_8_0_0_1 a44_8_0_6_7 a44_8_0_0_1 a44_8_2_1_3 a44_8_0_0_1 a44_8_2_1_5 a44_8_2_1_6 a44_8_2_1_7
private def a44_64_2_2 : T64 Nfa4SignedOp := T64.mk a44_8_0_0_1 a44_8_2_2_1 a44_8_2_2_2 a44_8_2_2_3 a44_8_2_2_4 a44_8_0_0_1 a44_8_0_0_1 a44_8_0_0_1
private def a44_64_2_3 : T64 Nfa4SignedOp := T64.mk a44_8_2_3_0 a44_8_2_3_1 a44_8_2_3_2 a44_8_2_3_3 a44_8_2_3_4 a44_8_2_3_5 a44_8_2_3_6 a44_8_2_3_7
private def a44_64_2_4 : T64 Nfa4SignedOp := T64.mk a44_8_2_4_0 a44_8_0_0_1 a44_8_2_4_2 a44_8_0_0_1 a44_8_0_0_1 a44_8_0_0_1 a44_8_0_0_1 a44_8_2_4_7
private def a44_64_2_5 : T64 Nfa4SignedOp := T64.mk a44_8_2_5_0 a44_8_2_5_1 a44_8_0_0_1 a44_8_2_5_3 a44_8_2_5_4 a44_8_0_4_5 a44_8_2_5_6 a44_8_0_0_1
private def a44_64_2_6 : T64 Nfa4SignedOp := T64.mk a44_8_0_0_1 a44_8_0_0_1 a44_8_1_7_7 a44_8_2_6_3 a44_8_0_0_1 a44_8_2_6_5 a44_8_2_6_6 a44_8_2_6_7
private def a44_64_2_7 : T64 Nfa4SignedOp := T64.mk a44_8_2_7_0 a44_8_2_7_1 a44_8_2_7_2 a44_8_0_0_1 a44_8_0_0_1 a44_8_0_0_1 a44_8_0_0_1 a44_8_2_7_7
private def a44_64_3_0 : T64 Nfa4SignedOp := T64.mk a44_8_3_0_0 a44_8_0_0_1 a44_8_0_0_1 a44_8_0_0_1 a44_8_0_0_1 a44_8_3_0_5 a44_8_3_0_6 a44_8_2_7_7
private def a44_64_3_1 : T64 Nfa4SignedOp := T64.mk a44_8_3_1_0 a44_8_3_1_1 a44_8_3_1_2 a44_8_3_1_3 a44_8_3_1_4 a44_8_3_1_5 a44_8_3_1_6 a44_8_1_0_0
private def a44_64_3_2 : T64 Nfa4SignedOp := T64.mk a44_8_0_0_2 a44_8_0_0_4 a44_8_3_2_2 a44_8_0_0_1 a44_8_3_2_4 a44_8_0_0_1 a44_8_0_0_3 a44_8_3_2_7
private def a44_64_3_3 : T64 Nfa4SignedOp := T64.mk a44_8_0_0_6 a44_8_3_3_1 a44_8_0_0_1 a44_8_3_3_3 a44_8_2_5_4 a44_8_0_0_6 a44_8_3_3_6 a44_8_0_0_1
private def a44_64_3_4 : T64 Nfa4SignedOp := T64.mk a44_8_3_4_0 a44_8_0_0_2 a44_8_0_0_1 a44_8_3_4_3 a44_8_3_4_4 a44_8_0_4_5 a44_8_0_0_1 a44_8_2_5_4
private def a44_64_3_5 : T64 Nfa4SignedOp := T64.mk a44_8_3_5_0 a44_8_3_5_1 a44_8_3_5_2 a44_8_3_5_3 a44_8_3_5_4 a44_8_3_1_0 a44_8_3_5_6 a44_8_3_5_7
private def a44_64_3_6 : T64 Nfa4SignedOp := T64.mk a44_8_3_5_0 a44_8_3_6_1 a44_8_3_1_0 a44_8_3_2_2 a44_8_3_6_4 a44_8_3_5_7 a44_8_3_6_6 a44_8_3_6_7
private def a44_64_3_7 : T64 Nfa4SignedOp := T64.mk a44_8_3_7_0 a44_8_3_1_1 a44_8_3_7_2 a44_8_3_7_3 a44_8_3_7_4 a44_8_3_7_5 a44_8_3_7_6 a44_8_3_7_7
private def a44_64_4_0 : T64 Nfa4SignedOp := T64.mk a44_8_4_0_0 a44_8_4_0_1 a44_8_3_1_1 a44_8_4_0_3 a44_8_0_0_1 a44_8_4_0_5 a44_8_2_7_7 a44_8_3_7_4
private def a44_64_4_1 : T64 Nfa4SignedOp := T64.mk a44_8_4_1_0 a44_8_2_7_7 a44_8_4_1_2 a44_8_4_1_2 a44_8_3_1_0 a44_8_4_1_5 a44_8_4_1_6 a44_8_4_1_7
private def a44_64_4_2 : T64 Nfa4SignedOp := T64.mk a44_8_0_0_4 a44_8_4_2_1 a44_8_4_2_2 a44_8_0_0_5 a44_8_4_2_4 a44_8_4_2_5 a44_8_4_2_6 a44_8_4_2_7
private def a44_64_4_3 : T64 Nfa4SignedOp := T64.mk a44_8_4_3_0 a44_8_4_3_1 a44_8_3_5_4 a44_8_4_3_3 a44_8_4_3_4 a44_8_0_5_4 a44_d8 a44_8_4_3_7
private def a44_64_4_4 : T64 Nfa4SignedOp := T64.mk a44_8_4_4_0 a44_8_4_4_1 a44_8_4_4_2 a44_8_0_6_4 a44_8_4_4_4 a44_8_4_3_4 a44_d8 a44_8_4_4_7
private def a44_64_4_5 : T64 Nfa4SignedOp := T64.mk a44_d8 a44_8_4_5_1 a44_8_4_5_2 a44_d8 a44_8_4_5_4 a44_8_4_5_5 a44_8_4_3_7 a44_8_0_5_4
private def a44_64_4_6 : T64 Nfa4SignedOp := T64.mk a44_8_4_6_0 a44_8_4_6_1 a44_8_0_5_2 a44_8_4_6_3 a44_8_4_6_4 a44_8_4_4_4 a44_8_4_4_7 a44_8_4_6_7
private def a44_64_4_7 : T64 Nfa4SignedOp := T64.mk a44_8_4_3_3 a44_8_0_5_4 a44_8_4_7_2 a44_8_4_7_3 a44_8_4_7_4 a44_8_0_5_4 a44_8_4_7_6 a44_8_4_7_6
private def a44_64_5_0 : T64 Nfa4SignedOp := T64.mk a44_8_4_3_1 a44_8_4_3_0 a44_8_4_7_6 a44_8_4_7_3 a44_8_5_0_4 a44_8_4_7_6 a44_8_5_0_6 a44_8_5_0_7
private def a44_64_5_1 : T64 Nfa4SignedOp := T64.mk a44_8_4_6_3 a44_8_5_1_1 a44_8_5_1_2 a44_8_0_6_3 a44_8_5_1_4 a44_8_5_1_2 a44_8_4_4_0 a44_d8
private def a44_d512 : T512 Nfa4SignedOp := T512.mk a44_d64 a44_d64 a44_d64 a44_d64 a44_d64 a44_d64 a44_d64 a44_d64
private def a44_512_0 : T512 Nfa4SignedOp := T512.mk a44_64_0_0 a44_64_0_1 a44_64_0_2 a44_64_0_3 a44_64_0_4 a44_64_0_5 a44_64_0_6 a44_64_0_7
private def a44_512_1 : T512 Nfa4SignedOp := T512.mk a44_64_1_0 a44_64_1_1 a44_64_1_2 a44_64_1_3 a44_64_1_4 a44_64_1_5 a44_64_1_6 a44_64_1_7
private def a44_512_2 : T512 Nfa4SignedOp := T512.mk a44_64_2_0 a44_64_2_1 a44_64_2_2 a44_64_2_3 a44_64_2_4 a44_64_2_5 a44_64_2_6 a44_64_2_7
private def a44_512_3 : T512 Nfa4SignedOp := T512.mk a44_64_3_0 a44_64_3_1 a44_64_3_2 a44_64_3_3 a44_64_3_4 a44_64_3_5 a44_64_3_6 a44_64_3_7
private def a44_512_4 : T512 Nfa4SignedOp := T512.mk a44_64_4_0 a44_64_4_1 a44_64_4_2 a44_64_4_3 a44_64_4_4 a44_64_4_5 a44_64_4_6 a44_64_4_7
private def a44_512_5 : T512 Nfa4SignedOp := T512.mk a44_64_5_0 a44_64_5_1 a44_d64 a44_d64 a44_d64 a44_d64 a44_d64 a44_d64
private def a44_d1024 : T1024 Nfa4SignedOp := T1024.mk a44_d512 a44_d512
private def a44_1024_0 : T1024 Nfa4SignedOp := T1024.mk a44_512_0 a44_512_1
private def a44_1024_1 : T1024 Nfa4SignedOp := T1024.mk a44_512_2 a44_512_3
private def a44_1024_2 : T1024 Nfa4SignedOp := T1024.mk a44_512_4 a44_512_5
private def a44_2048_0 : T2048 Nfa4SignedOp := T2048.mk a44_1024_0 a44_1024_1
private def a44_2048_1 : T2048 Nfa4SignedOp := T2048.mk a44_1024_2 a44_d1024
private def a44Tbl : T4096 Nfa4SignedOp := T4096.mk a44_2048_0 a44_2048_1

def atlas44Signed (a : Nat) : Nfa4SignedOp :=
  match Nat.blt a 512 with
  | true => getT512Unchecked a44_512_0 a
  | false => getT4096 a44Tbl ⟨.id, .id⟩ a

def atlas44Nfa4OpNat (k : Nat) : Nfa4Op := signedOpAt atlas44Signed k
def atlas44NFA4Dec : DecidableNFA 4 := nfa4OfOpDec m4_1 (fun l => atlas44Nfa4OpNat (encLetter l))
def atlas44NFA4 : PromiseSafeNFA 4 := atlas44NFA4Dec.toNFA

def atlas44Trie_0 : WordTrie := (.node 33561602 true (.node 75567088223988540770310 false (.node 2199484718083 true (.node 1025 false (.node 37783544111994295563270 true (.node 41543446089725120676767795035380745 true (.node 309522793365457063020344327 true (.node 41543446089725120676770269339251721 true (.node 309522793365457063020344327 true (.node 102856590568728786910454959515257397015634292321837512881343504 true .nil .nil) (.node 1135522202678276 true (.node 309522793365457063020344327 true (.node 102856590568728786910463125295142502700070508634560580108160016 true .nil .nil) (.node 2819582579226485064344933284395646906797067 true .nil (.node 261807123510926340 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 102856590568728786910463125295142502700070508634560580108160016 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil) (.node 9275172986162572293 false (.node 23100808254183592304548155108511502419078679564 true .nil (.node 24811145735171 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162188820917649338051992449979259080221887826961 true .nil (.node 11265 true (.node 41543446089725120676773568276595721 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 186520876919984787839430292988351933891406910795431796272353652511517287923241457814550 true .nil (.node 217584607805276751466543832894883570536598102392344252136777363556419776577005688982550 true .nil .nil))) (.node 2008816622906109486502563196300241735927420562106480221752335 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) (.node 67235654509544172327431692605917535285712057498481241050038268544319160869636682069030328856358923306253717024875200445141587556828045536632069283868038793557336519220205284288113689837281203745695556460144036040299129456695903995053803186785359806428076780564407942901557806357400338597234887897353026235008079 false (.node 205767573717466539021796679508037247229895439238692487800801961743900665760286487430629747629281413144497785049295925388439801661757437863006720359323201817600295979611260632529030577150524419577966901819116708125162936590946880571 false (.node 34460753421396170103273548680061133568662251619801319560163152509563259040428093128557113377713985214031663894577397118000561833459827532668822765431452011498671806360971463362242435900624550501740930471213908894772095045199694541280435882011027292128017713406673988 false (.node 67111938 true .nil (.node 162816133409492137566907544919393617502665963667661590518439902750367323541784799076708947609873676497154480444888714515196917539505931299 true (.node 68786588675 true .nil .nil) .nil)) (.node 2589697 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 15177176066 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162094032541170731028384889612740734378498329617 true .nil (.node 11265 true (.node 41543446089725120676769444588073993 true .nil .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 9254903488851452933 false (.node 23025535071614054601293333759842344365151226892 true .nil (.node 18763026371587 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162113547735079800348737628630589922167960374289 true .nil (.node 11265 true (.node 41543446089725120676770269339251721 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 12555736153409275769385605422990454213300719738771422055439 true .nil (.node 11478680979429341755761006214084573326453943263933722250397657644579199912979 true .nil .nil)) .nil) (.node 14296513598340900618322012367103677682471005770090771207470189584 true .nil .nil)) (.node 1135522202930180 true (.node 309522793365457063020344327 true (.node 1532682635914218230701433499085046391190149018683442190 false (.node 67111938 true .nil (.node 186520876916987863188058123736341731741376744969113180081685861892895818489240003546134 true .nil .nil)) .nil) (.node 42015054512418583994283278053934089 false (.node 67111938 true .nil (.node 186520876916987863188058123736341731741376744969113180081685861892895818489240003546134 true .nil .nil)) (.node 389049208210840580 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 1532682635914218230701433499085046391190149018683442190 false (.node 67111938 true .nil (.node 186520876916987863188058123736341731741376744969113180081685861892895818489240003546134 true .nil .nil)) .nil) .nil)) .nil) .nil))) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 3299197707267 true (.node 1025 false (.node 37783544111994295563270 true (.node 41543446089725120676769444588073993 true (.node 309522793365457063020344327 true (.node 41543446089725120676772606120268809 true (.node 309522793365457063020344327 true (.node 102856590568728786910461425710996392212012517004258129152576528 true .nil .nil) (.node 1138133878383620 true (.node 309522793365457063020344327 true (.node 102856590568728786910469931731710043966633575663344657513843728 true .nil .nil) (.node 2826389015794026330908000313179724312480779 true .nil (.node 286579258158582788 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 102856590568728786910469931731710043966633575663344657513843728 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil) (.node 9294315896254594053 false (.node 23156566583251042732993536765790812027213581324 true .nil (.node 27422854994947 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162244579246716788480437831636538389830022728721 true .nil (.node 11265 true (.node 41543446089725120676776179952256009 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 186520876920946104499626281052382771026558523483172735076310536473591492625109019003926 true .nil (.node 217584607805276751466543833120889886475707965414684802834586319267434530472990682909718 true .nil .nil))) (.node 2234822938845219349524903746998050691638435316002465215679503 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) (.node 1428565939926504166036894952419974099461021374402516041066950316240758871397628984285882144250561938560402674823552397176312763213267341806174859612189230371061902784259569621001881890451002682471805043933367862707681974391865 false (.node 1025 false (.node 159328008810828815406122857977438387803332366838688652852009566558079564122898236444200985206197580029520720111198018999883657662903758311266149367136106440664382276882029551555743888042171301569611293483188284718156072084043765432294285416779346507496585478455790191397613225099760467969603648376784357043396824564965417378536097462126659845731013181756835196455448780510074613309933150895078793647237854784410998907507839519267599653092595756334557787495991001452638397627583477679615505163424537735987918990889385341107156128587885980384046505768189298397810576209198425064746701942970617323006143978923486496427435898079602045058304703528476394777168087052581520977537227571765265994079702965853578276072407243760166193303504201363189355657396806931116683121128701613028766859226279539648761470946546664184031976479452190676982088924897216371622103899059571959531749188171339073628073878505011008865713318852576690408316092619271811764937430152944406900323231130234282883817926659490439017449625328130020072537009351947509939288775760498103135943701773 true (.node 68786588675 true .nil (.node 87308786952639944925708429650224577595538288873962196256079032098355583810687957485539275563752929030620937174213971242954420527592661913537807178520458970941643794360248940873016851016591752371821740402573551660233698048096772128696921500990603889559445245757383692815126928118473955081194571 true .nil .nil)) (.node 6401046858320345213380693616403088965440811960533684091208049038121670273137352841462747984399236727472777735115641793687667878175269384450977722756367316801907603803128820027540820660649493630935361557336277051022187560927134261003722396901163300412943179137356191461504428375533103916672127103136933744677236551542641238755965048414803523733433962450837697173700900605659914332429680700330793963156508599164505079206545052987607875505864625925576388209105258339763364871408379025064239322366053940538251842548182788116088178055231544832988771976977528578022608373325746111157453650361635119504650257255719979175877700879608074872117773610561316406512698788834487867139727658726516257923888130012688182043700471761437313236002421819194936372742440538948956346619742204038001103527116690842858611673874445162463623592191406214239040682170355514554259225054292347206755804451529600870293734667974319572892417783049037317825779698902523046670663002410156868979464886445665300062051698609128123835786292158951730527290818919495012314996893041288411358384369972328325511971854144601876495821211954402406851488962542402916006422305717833275775232397040443434249840439535059770602027030020315232280365597416282249912916335430865616211347187407667299278915996260492762740158035133951595603893057668235180135023949 true .nil .nil)) (.node 44342442823503924163570892481733119011742344879558536975769068649964180570308696493502937905408123156855473279454578132634656 false (.node 278110493421764965149414176366181181193381237529808961093513275217142387631388766151602333748303253826774421138159975971153379824386613180473961119631405098940036438335643950755433727845009638496020806039677281540529701701967363960310980651518199348242890112751909669957 false (.node 2352757983339109792358678730619772455042354439905054263376999297704697255570137488552606530754678806939346920264483692044748397575734760660689899963014934594447677809261287794117288365919912212358694659292558170758000185003040998618801413109626886167305101942583515714939009666195130678352650503259182820295931971021175832507762306569307466403216274160813172917341 true .nil (.node 3011585 true (.node 68786588675 true .nil .nil) .nil)) (.node 15026148354 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 14353365326583219957985960665927990853836348684152171012034827489606781320237738384750397535781869583642858883017312338612187454514700135867738680670770078525676038899381680439103935844875611727203379 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil)) (.node 9268416624514575365 false (.node 23078505126759262985627703420447138211392654348 true .nil (.node 20824912702467 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162166517790225008733071998291194716014201801745 true .nil (.node 11265 true (.node 41543446089725120676772606120268809 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 12555736153409275775851801161985650591525402159387693288463 true .nil (.node 12722672461380426256407522441104985738977559009848987165688349387030450408467 true .nil .nil)) .nil) (.node 15839425234019542254140539816031935205935199519551639367683410960 true .nil .nil)) (.node 1138133878621188 true (.node 309522793365457063020344327 true (.node 1532682635914218230701534922893495022753381366481552398 false (.node 67111938 true .nil (.node 186520876918231854670009208236988247968397157381636795827601126808186510231691254041622 true .nil .nil)) .nil) (.node 42116478320867215557515625852044297 false (.node 67111938 true .nil (.node 186520876918231854670009208236988247968397157381636795827601126808186510231691254041622 true .nil .nil)) (.node 414948892519418884 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 1532682635914218230701534922893495022753381366481552398 false (.node 67111938 true .nil (.node 186520876918231854670009208236988247968397157381636795827601126808186510231691254041622 true .nil .nil)) .nil) .nil)) .nil) .nil))) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 3849054198787 true (.node 1025 false (.node 37783544111994295563270 true (.node 41543446089725120676770269339251721 true (.node 309522793365457063020344327 true (.node 102856590568728786910454959515257397015634292321837512881343504 true .nil .nil) (.node 1135522202629124 true (.node 309522793365457063020344327 true (.node 102856590568728786910463125295142502700070508634560580108160016 true .nil .nil) (.node 2819582579226485064344933284395646906797067 true .nil (.node 231404252277808132 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 102856590568728786910463125295142502700070508634560580108160016 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil) (.node 25392684629208500943988750918310647353359196039257834448688608964823636941835854023849378903472529058057518336501670143804642887718714462384554526840184505920779652134570797873735502307890691506851769514002070138658633247813802958130507620545598 false (.node 8442980868224933009934712708958091386687957841342697580374249183321908586508244822573593468369421189228394427649129330651339099752762981554043778906189957980745274526949775979247356390627159698058988455243062803148476363914232030304912202135994690626558504036534783091787485083630240988196334479265363922964824413744653043493661304326943615496809784995601055767747528059235930697596279043506675575416984552949850588030766277932953174051044929937316996846099488855954274090168840673815593081816129900748995810469444226472487740294900085090668731566958959083032717789729258906425425366443726381446184531399491321575236591884328770902477585085593178551453103030768349570632161182025634070754388487406513909202577448906856471806088814707519914046149680862227159377466640011713315135970733048154091007825449219387715272639317063128464739568035253150404386953912285310216145116126548233948408400180501026737589244410565795328214633087827931966185340945469456242867108841992334796074957521842173140438100519914946859495051882460447179784205554779807607130073105329333329643548026921585984874950241801077410718005595192715005849714725548203905508573425119802560982897482192916316734720521302592762206793988678740891358701338520460094620053028214681499354008956661696455866043754693398639704465327252619466226526103484490803349495148492679888206567076162395675495447972599908150835534556082601114507801153280528528861657603143029888127887950993754362058558625125707125 true .nil (.node 365031702761767193777323474311893508716819750740565265541513292843742134118367700903733299559282888101551126534311765354383229985 false (.node 205767573717466539021796679508037247229895439238692487800801961743900665760286487430629747629281413144497785049295925388439801661757437863006720359323201817600295979611260632529030577150524419577966901819116708125162936590947753019 false (.node 34460753421396170103273548680061133568662251619801319560163152509563259040428093128557113377713985214031663894577397118000561833459827532668822765431452011498671806360971463362242435900624550501740930471213908894772095045199694541280435882011027292128017713406673988 false (.node 67111938 true .nil (.node 162816133409492137566907544919393617502665963667661590518439902750367323541784799076708947609873676497154480444888714515196917539507477539 true .nil .nil)) (.node 3634177 true (.node 68786588675 true .nil .nil) .nil)) (.node 21184291842 true (.node 1025 false (.node 67111938 true .nil (.node 48313488277890559767012453129971719337888791190082318626872048064924690 true .nil .nil)) .nil) .nil)) .nil)) .nil)) (.node 9275172986162533381 false (.node 23100808254183592304548155108511502419078679564 true .nil (.node 21512208143363 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162188820917649338051992449979259080221887826961 true .nil (.node 11265 true (.node 41543446089725120676773568276595721 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 186520876919984787839430292988351933891406910795431796272353652511517287923241457814550 true .nil (.node 217584607805276751466543832894883570536598102392344252136777363556419776577005688982550 true .nil .nil))) (.node 2008816622906109486502563196300241735927420562106480221752335 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 4673822153731 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 5071221446499648527398351350792 true (.node 309522793365457063020344327 true (.node 41543446089725120676774667956251657 true (.node 309522793365457063020344327 true (.node 102856590568728786910466530403422329840029298934053282647116816 true .nil .nil) (.node 1140195647263748 true (.node 309522793365457063020344327 true (.node 102856590568728786910473675460821797313910988207685966470581264 true .nil .nil) (.node 2830132744905779678185412857521033269218315 true .nil (.node 300091431564459012 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 102856590568728786910473675460821797313910988207685966470581264 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil) (.node 9311206456626113541 false (.node 23187235212757601776914279644458474560313887756 true .nil (.node 29484674202627 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162275247876223347524358574515206052363123035153 true .nil (.node 11265 true (.node 41543446089725120676778241721107465 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 186520876921511578393108045027791477832557704625529850449665185194592424478678630534166 true .nil (.node 217584607805276751466543833296665595323567725923491958011818431877462354450251251715094 true .nil .nil))) (.node 2410598647693079110033710902175282804248463139979725784484879 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 3387883928000263929767725426247292842968417536680931944784410817684124852765376940018896647132369962302925750354810915191343085255288406183282427750323502505758447970253253861126956602002812315505452517870142688310 true .nil (.node 9742577850594356191628353307261824893785099466174795116756308676120095184142870433083103073188645577094508768905373222552426367680779706229592547470744303975932543207506085263439118264912100396636155805696460354622835742221853441479160116285 true .nil (.node 1908752727520379561822284252031604956191393146048272044955027495269170287931400231820343309617018099863417896979149141557563227411653106843704734750451756177061905773407647301905679739343082402793338022691180321027098803401511968050325362933902155445459462716997975167140488262 true .nil (.node 39065254098129698860289206313175505973478669681224629613286534388678811101327606132303974841201648118266782040835073657400723112560416380514044510939068595854318462908310016442923064620098120170851268501413923995101763076095009752324948075088810081434193722829010849235049090452739636975479766657178215367758 true .nil (.node 5534919495305290564439472831410191324435631862836414915559689140347318046723494872843421799927597986835980294931470527510879951960907942786658588518452611641404364047275084004271737178150968820036446345103529154269923294408902788136773196642055114988068527055493040727764660275399569775475060922187265101 true .nil (.node 113565577043313400678697085686285786821872278160604814341740902809211264060175380415431590788774015066722976981504928820265218580121667450003344620310091142057206046933907163622654151324847270758641990531993505301413890494460445026440285313777220099771439649396756790096245867702973429509372642970329540567898404866753939587807135675477 true .nil (.node 65386801161199921896625667537103582746289822683397856271798075338765957182868362886468516364952390778260396995058703303401539748406613940856720771388004191785305975788170459592970519147367710695311950253201519990268849749197013670251369346051648763694832495004085688474659758843420398026670238645465926867191608447046085613931434847572641720351398272737931492710806699027428277067517327195168139271803072283368682489348649891641383537219002087033289300160401911377887745775826916715222023226102139093591739618219383186839028870 true .nil (.node 1095917209222196055466913997723386154203996380600536090421841780435116504577758624562652741612049284092299517912103350775784001851789500543921209586677391663565789237978781068104675269512791271702617996084555478984957697204713936602378187991675066884553779416797180004476652839087160255879107950769056635182828477561036121636657457950536790 true .nil (.node 22462581674960130091978120327463546224555588010074753361416998032178589091909628864326891232555670288799199899645696910258930843804132258377122478788437176185602207207422435263252477029546743958552786817993669345152078186993413556745191101076318214186110599731003178003561907714489925416772669107911418818698145069006142272081749939189163328758555428381614847438270585950 true .nil (.node 192579669746939308073117167769711861099566455555512024626420966107462210138675311097273640787073387155516259244412086834424134946434406463443717019524284767663180018636016899955495500852832821758283731874068004987915619829676476889786405861000081679242610187929218281460769356257849774845781265331472233947048358873740928699069805951751280472786149000164157283802055616929165162692585957344614673325326526144405443925754445452902549338170934467758740794753345167929216432851233076618409037265978084221191946864525066696964063083323933366240839995725198477 true .nil (.node 264214530380558193401654089610757634734816156546673305425427399077075436240883796453739363861364668299523277954766804367047405980099727980131874888235026749864362584742483682842801128946568807234692432824200409262274946151917873069492165136204851269533790867504652520107743240324334428315540265554576682465959752309022963301203579291382842575588937019983976110927278053699777094639307258391627906056550433603081052536897060969735198262908157083726705452902310416063609560409109710236546851098439516263928455008256637861658978113162256819714472693186694130774366107101761481213189974506262760599 true .nil (.node 3196081276827411083538746856890789193861551628728394785951302418178738394168416612383858958240826798587215537432199786589162760366502727865166901894347776330095883775607743949094622969154736596388875436548379881967020466074068158941845075325583915991120331129787041428968883985060112329550281605005573112376821419282508868723539455478439136189714113179874369992668253 true .nil (.node 65494826454896312187532640362507147998625003878699150492222588783691760121979142446835485461433931094073409539559132176524340756429511049627134342081395866958076024656978454047827240279624059951102116726610325373646438639562192085491461166924740227604405605238728640074702187444390978317087948623688075796588981705823552837477717330037162477854727713791237521822551707351235672344987178119865578597 true .nil (.node 37759967180666796348218766744238411989238459374666057570335478855677315470956823401038798981895789294380860548583674379210167951687702065332418159466199184763407213452592055124820626693315577556794502481230339139695525873085144396711460643267349781293590146561125774874646074784141077708702451307684428237910484848487579506373411445013572525809673431959486030268709061033216831902949121617132901233469843570335929893359681071113162178439475853591508465481566827332977271377615515888883974685599992075478800142487642408146401685817109126593721629252805666007816937834400489134345494041025686 true .nil .nil))))))))))))))) .nil) (.node 2034860820928013830648312767635772462724445169844538941551545752402209931184770360690828437266344926609635709853083199603743 false (.node 8529860897591253430772374126347498273268050543371523152494667146431160272595803796684965995974127943042731755763276946225884486725624615672212202208000084157694520653217318180572959580501741744107566972119036015677428371417337805940340695169740102650406032360820395500885928099481389846982047104879255244169304185815066713815977044 true .nil (.node 24534443567351628536963886590885901868434916663745432447015744723504593756082684861226807931729097780813356693954049852551511299462515769751998424681417550507848659903250673346679066672085332121975454317854486359785887013718684297159982023060220057734871404118246150356613084313705950906793709118530123712458825551749025385878066618304978185918871590257308763 true .nil (.node 34065080038672457589712914809481419617582803586119167040097238072757523257970760096557198497176801658530842054066359692517476171711871631769708432043395378693296207236014696246476633743081316883140058695545592461316223634229582145306153630844198220602790265100027858920783641535846294964050365416066963336057932435509523334869032228539510679596591071039212422545905556972133369562073774559305141349 true .nil (.node 4807688686240927790557118323768889195447436043341988352171936348268649017450921980996252072773710403291875142061309011043550770623031508642137455601818602238868289249421149740918433171094131022718812621925557347312699334797486021902460058970222825807361697807547978101946005056846662385429724100506456272041444755447663803971681769266226386938728171589625240511803103243874670524586859234976868 true .nil (.node 98396920131668736159882040543988482740670397755832390643729855851451994846459718808764450553762372513778124644854314743708384605306684698368376341962723602441035441568609528494142317682423311948331128891785957925196488933079296589347406638008459898162126230613062550589058775948463937308549814214338516555152240134159486274045237404145857575495054619431753169773371296519714198646068859204512644268899560807307695357490873452 true .nil .nil))))) .nil)) .nil) .nil)))) .nil) .nil)
def atlas44Trie_1 : WordTrie := (.node 10143371272461672851443239880712 false (.node 4673822153731 false (.node 2830645974391597777967480789146050505033373416101261957844275781394433014007169607799912496501127202359930968585672688671 false (.node 1025 false (.node 135136103733999626311497309422844828072181824621027690854230247524604956930474072649185622733791335915328458854323203312411511733883446267945793512949451258883103558550957918009995004512722949950742888841537509671391681943198994993241199338913532267587032632776983973872518310463217100798327588669255450919448650169007378570211485031625711594670629232864964620488998512665905491144166959105288234039503265514780825267067105979271626902742323413564421210393563874422 true .nil (.node 1237249887685321011445139719354338258545206439362169649222001710801567312734483920685476654540804652075906893606657219516798322643425667512073233307107688556874314516884543435958999646693573722993345902484019954345929069293029672171633177965689776469610454426712013966299956511974044669620387754879889297364735748855210711875877440153111020308819312028629856712923585495713340997787523311964541350991760851495145060226940241375634331829975068613381997669142209400754004640253049384038266381945510187171560016975426759316406337714518927611572491531589129948374191429402366083568613125356242467199752861059886902597459266908865567782162183615171479746321432212782427408024095201663669828298144598734928104908381467550712738385090034103123057151439611218890630418407742151630471108234164830000154597787308793109831200627541747774842789693759186265063220432329853760511574820335520085363522670474579609883808847108913707255290249874765098442127278423367420772598439666556087884076258804149349974256212081065731329 false (.node 14487221561987464465651623270424592543871625004478635296806469947526968680381988606173908873304665952954783912746736363304734416870065919501305003219279019484405907378248895588617312785417037246472757239242174409002814994833539423521329585331542908455282864801439086723264761947125039275834819978158561906985863953803992239178836 false (.node 67111938 true .nil (.node 66978672382684196308363918707556608929526424630627097843052928412007201686811075199116907264949575061424885953716416487825127432432465226578993372183273245914437998430956446176518847233531317192631347 true .nil .nil)) (.node 3593217 true (.node 68786588675 true .nil .nil) .nil)) (.node 13943311172075974228964286068711049372916798539689659956988793402763270831013029299086789868311762106978679203277986613745216699463589693834850973498410081033990865158087624378183991797405746705754734500052162035079987429070730024031293205858132921342218382720649933253306727152512005091980490325236886584174430752647144239996746623732737833919483163933038943979863277929501163466281463867203901325267369417257669946782827 true .nil (.node 19162543957882261248230543965451223720757772177799743283194250801530011235568211566802881563081562437793391515959930524389833381184971214031309641805905464520446658490181101250683224700476474985708653237408224910795674607842886130455473426367683655354385371913902854403649588789217578966872219179531379534869906211019004151393445737337983552505738645025901264033748977694639273001556582758181969088812626860792712371281969723309163583549972016866693703819857013 true .nil (.node 286092197996070559782451038228336918081480109934143380259860827111000633914452490999488584553141804911522548344744540111423699022579935632403650393211635630654180349793310123730533706752653769901415343972221722472987525517714936017944143017508146093285423413268206686925266169006571138239374815495036780798898689884296525144867439678575834962508862285657738745303194716643675221899198380029612759616227934516557250825828852876976136849561189905525126259 true .nil (.node 392765321209898378343377053534704235667609542708596839133040383932931820872421983820099694272484265635240291150331491249883463178794640780124427069044765718643431071636278493441200089168450049231995475908901452639809897470007145427011010656282654615253733457438682794353192340305692341590421349381121123314090547264722106552968102564418505607353030313352436011606114616161058990732629129820011188047377886867037977661972300496642886304337317278210758846020088042305965484712478817379885790333 true .nil (.node 2761196063746416822989597712245719366478394945619960757410578195380428826704300593780144375533245139925911818482640160799904146388182618340548758980809797451724836087075718173174852342208128986028658371416993207506197439103997325587113630013127284619018961191317750486631093743904982057322539574102469597045484586411808649437773061422481519941520161929732405511999387528082421468963073446279152821480727063782887487004505470890357524710173909953817870513268 true .nil (.node 48887941325327945293611282064573474093125755254449479841651598042592524990360691848465415296951354032353163537814886145178377296496611462141780482072145442087809235545316436887861441186608108371871547623015977366568897045607918430823581606389720907408359807904110687840977485639365866988014922355142341795181572916884108423681002797426214162184753639410384632203517497854959618219390763725676926974497373969278888583841670389478363840525165106365835954443987910418492312712647760932129925556485004755176620477207308225455817990212085580279106546281673993165095701819426762975530039996836321901993295226874561701050519162863636795629752333816178773184576527552837072185393898395670779455075543073522180519120927549905997830838528039635200777570106427925804791490317957397444279872490708174210132948979710947663278563037747212944528255841186579820471436380720733855392628142838499430214961482276460798647788255263615948737671866867197526346197024845134313566466445362503129467326582934630461235182204320590587801700387709223825938709685515419774745183845926461742277520389878047618000736681072549411013686101513458984891826685405596978091898460574114872116271849634548732436674360268887308856048012273986921737618671557283718905122262366566660115213563642019137 false (.node 412688506554964565913691791887226811476877456112982598106343091738361912944995675484654465629405388776612887528280611496342417354230343340000903092936631482251680887689538413318875091794784662276547738687904440950774030068664156773327362098721391511338409206194160647824901135819810905208433335571619867326976415996697727204517317295881352296766892978521575413925246295507482362553704006619129449574 true .nil (.node 5053441 true .nil .nil)) (.node 56595593249038590458889740574897634044304533273102050607468478226933682993144860456406392759017021947292860470385152183565738056235391179853827741053832884871532086317797434736000850270411092094762519346298076880072250666577079034369426856477056588523785489396373536111329479859273424437966755822308067232727027284242402340024329472334621729492565632849353947769265597392193870618674275703030408089695792182910775962458970970944728499511816978477362645128667955749483796681884084652301436 true .nil (.node 77653645350289289813686042006467896164177198859086910448823267791647646024011816653215712365320677621735129604828630096209735481890080750850472648300219642084105348079466862919269580044500002698754556606768096782240071700421976051835536275479125277441603646543136442802451346010895304449542035685502040169140450781490311888854229392505065874009918294964739379340123545396977403456930709357098060444803661029106873186460659586710062938845196519203429108388777356560132309113198106088938591699053852344521465617544814904479931526 true .nil (.node 8053548978318202710841621997208755974431238510501764524519511215725397938795684143836279142427424774425661309808194544039363520217875322137286962800443717908569397569398961532679794448967750217349840907968732483421073885671895884996956504884309482970988444626294266930042640956895378880288880799705332883388280925712670904169589480804546598860704873879659853773796642273774108356100298599664056964702042197837567732864757246598697188390449781353196400856742419244994188261451477562491 true .nil (.node 11014877050935770298699111830636613705493372921179669269768853098016378591737902924343493428120376040792879025425761847570490660030508739849166508103203925308964465817565835898449470602509834485796452297578286228671375650714862842860018985247086417936886761018908542995877585840491765125249876504318811298334287934805922200103162842376824131746798190924596994757112682192397172757209793336145541830592406157223768107715148575701778560429410738622336447830836054768540694708828629705757695677097781258962047525278577992928389 true .nil (.node 165036263409363786607674984279185694060542342008634385432519424668429738968491369084776853122341285665584444548998581567351139043414198017673188874233015288306706168159123194504554844404243459960037355580674860983791429819055743524739080520470372896107432403619038718444278251087534629052440188212153970067390247936235529112819724715719632420178546818718675557018480723685684638960598520940888422482600441294191993623501166614632805708460364817445891330765756871120779122511449290305604873602722610364874258749863043 true .nil (.node 226323497125599568959517558823752403517402704438890876282196757969650755217224138862755245839843011268579332991459573958976024679281897738528802260154006946060692955129549965157798340899904049744660753874408964705957167003285517592857966482802039047290176998140695401847205030686334377517591871599916278474408659307521372090304296087029370207446908898337125032094678952424792270320677639790638458264931414670707926804966482048217365381129641750882904785395310090240389057192899212885571792869390177246695551164585928252808548121271241920101047385379058829 true .nil (.node 1593920514385441068653759871606294525046739495813571727042890092869886007423493630290377572585436808285778918031431968956383411256786498303853852639648637280056795616351782138858209905398138703971802177643605879466399494185977541273493573252848891792037660032192700710539123150791352753132413788042732505850376414280611814723373624488871439643160471221828896865200765231033798008980039206645701479594122983622357767621352829103350331916978883071476847706076082278685217464379089684542682365145837793420933250364488258692 true .nil (.node 32646954598546752615188682191355040320367520610831071865813835182026471825906363626476747100392956003339855092445792038697437329547172449809033785656918551459917755979197402471536971456557037617562706251921971331237724299866362402655224686749259010211695803720846264281336534496468832942927048328609745527780364122730190489497064151946676060521346800171124623138929146258064241834624350107084071766377651376863342814882797689119712073237497721525518302560459514781940703522927399358050969067755936597237516158973315889281373815234815404554741862243468 true .nil (.node 44717161783513542076772445503365349036597313690910883087738630267101170339107187169753162718888820196459075410339384857049600602351099905201750746237623073915699445284853055190188607301282765439744581954959580612653399272508696160893533952338050533860827532859143779346081324716689331745054454369051609753232639410422174653156462595942101256671988282865525353100072287013562687912304927536468638102777183301621472248114925342597220535481692926733510253446994295700285553043852530594786205387900256214595364913362737714493435542035954904727111747671515889932530855739502022448903359511534742 true .nil (.node 4693991567899077804531468518430299184303323885383350952093210632023706884471078359990991533474185114899374460042865122706858370309696761111708367358336029406894141193374179577245607899663208354471306656169255519274411749316707583911382950794851952274123458564311477343235581265086213312705466301202078616103935672256808160407197226271536217462372576297068588486883460703384379857116201913107655114322939832166324355776119748416545712944557072921806141573829640396016488971921326972275855013921620207258917112152761215900426831950073012588094960779 true .nil (.node 8550797446082367795559670718766045959519140501074445452944021218090064760738935285813464775385731685715624615048340806787448445043881587899763905720501154859967477917663689132957271030177047412149143208171468287567390385000325639681593968287933215620090666222843054179035179919495625846745258332762158154670075765613444892032898277747201380104418369800380329413034078125432689218760837598720420115469867754457751922080374543392013060232259608503727651599929581584116753877686797523666358622309163505435437968498480010087230428389221512 true .nil (.node 96272030134320783225424289180635873360811494611917293693409387385160867498974442843348194885497939232152645279368685771796592609937821737126689023537594282682245634328429837375940891287487971965130781813217644854244659306793905318465916075581468859249773018649241137309756040327798060136010529560517859991410354229006200966290933421781634405827443875721400677014720192172337462902925914960695690917854146147075691141893791473752852362048938407416479328890850686028095471637747907476616273352973261481982189885151836324781548091009565253991406518423495102991298790980246285857939 true .nil (.node 131796126959358709434896778118325326702763428912520987896495843570281673114681329781718840612517312012985548426816833341110570664532759953928017167733141407076965847114210626744024698141316310544005220807919605449659023216907222030344811620234177698597133135721437594037389280589382365097105876393992648978511694586715176762968853391388738239559313907634255251396617544892763915216438142801965072177222914417370552625870807644077126733370660666604046973730795589204315880751757332618096904468473779581666714020006619636067276613489572483107660266162135470369101087341724559481652076357726073575481346865182997559129245 true .nil .nil))))))))))))))))))))) (.node 265229855912313881796049209142506529727762367889318451585051390659823878869124595867274263 false (.node 33154017440578336261661398620240867881561256775988231803903650655816137251934153234157606424021900378447550880046072417502390872699279614940545260886342009617067781368132875309 false (.node 508402290308614034668408145246792520030476426918464655438487388823513979277347858629153409430666932511766958554707801136009097568773349966789970088518612967923189268043835164057631621036079269272374072778956635795847353338759147961943572588594127217161667650 false (.node 67111938 true .nil (.node 824742774787 false (.node 4603641206736319042328267954638724332169677264374034362768129328425800178962051993492168152919840496470523579420 true .nil (.node 12956567626583744589846839183283428244012077824815541108470717094210668892079344170271148425983321794512139212768443756075929946868353610787 true .nil (.node 32482038468373920089082738291592584647757740290327916426899833738849938263797133306785423250395806847748505708524879639834507989815476122836803042505448530874443482154 true .nil .nil))) (.node 1309539723781047431474341953887800897278673571687437 false (.node 216679236331842734124578897816004501150499857698753997841161855631435898484196132934998593369009784983900755654149874658057384333831448542551623887599878167627099985309168615234246295538742868637535186027492330737187171809101737877189757429706366946727154894089912159038516992423545070692193354349503643460411357239686571970140108108523021757383010360518329933434004273889071043362081454777429432779744020005993 false (.node 67111938 true .nil (.node 36152444018331872392237335490094825532965862631228600660865140593509606791576535952995540634686505527795678857681768776735 true .nil .nil)) (.node 24087182338 true (.node 68786588675 true .nil .nil) .nil)) .nil))) (.node 1793025 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050563462154 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 10747329538 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213340109133652401603143265561747538502101764802404513808815712920558050894702214419317787 false (.node 67111938 true .nil (.node 824742774787 false (.node 4603641206736319042328267954638724332169677264374034362768129328425800178962051993492168152919840496470523579420 true .nil (.node 12956567626583744589846839183283428244012077824815541108470717094210668892079344170271148425983321794512139212768443756075929946868353610787 true .nil (.node 32482038468373920089082738291592584647757740290327916426899833738849938263797133306785423250395806847748505708524879639834507989815476122836803042505448530874443482154 true .nil (.node 2500619039606223024581547645146353341038500833648980437651924715104804140902035473908970012412198859748771011395749381064120288199607702653143516338033173872680663373947462700 true .nil (.node 51110518994398445257936194226878136307042092336150336154922053660362579176604808624343540281715146963745564720308376576376151506415168825689155343071925126264945182577869246733280437278939042998611913983028 true .nil (.node 93539867033962302579394550188657605979937715323707283336257801938062467613900856027981055515150532304350244111988985021992279730460147318394458637488563523544558854811733688323581863232949728305 true .nil .nil)))))) (.node 19513662513808122746264069585320366881197067 true (.node 309522793365457063020344327 true .nil .nil) .nil))) (.node 11265 true (.node 56546008661856279049529690060931098194633978712522211252894846607814097939 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 102856590568728787604593049832585768537186290134570390012849168 true .nil (.node 3212859208199731694458914741927072755593542230835271445782364367202574229277982601939561449824803033679162434350962393598995763229204400943309634866663661714279465 true .nil .nil)) .nil) (.node 4552508393534421371433999618587238296416985319982509412928189085892632457294146457949723857400085415723513061842407766784129775972597482101755619576870 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 9284181285046350853 false (.node 344519676697605087850256793755633845258 false (.node 67111938 true .nil (.node 824742774787 false (.node 3387883928000263929767725426247292842968417536680931944784410817684124852765376940018896647132369962302925750354810915191343085255288406183282427750323502505758447970253253861126956602002812315505452517870142688310 true .nil (.node 9742577850594356191628353307261824893785099466174795116756308676120095184142870433083103073188645577094508768905373222552426367680779706229592547470744303975932543207506085263439118264912100396636155805696460354622835742221853441479160116285 true .nil .nil)) .nil)) (.node 22474415055875 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 18832837888795956509742264997844238500501144385456598680591 false (.node 67111938 true .nil (.node 824742774787 false (.node 3387883928000263929767725426247292842968417536680931944784410817684124852765376940018896647132369962302925750354810915191343085255288406183282427750323502505758447970253253861126956602002812315505452517870142688310 true .nil (.node 9742577850594356191628353307261824893785099466174795116756308676120095184142870433083103073188645577094508768905373222552426367680779706229592547470744303975932543207506085263439118264912100396636155805696460354622835742221853441479160116285 true .nil .nil)) .nil)) (.node 11265 true (.node 41543446089725120676774667956251657 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 12555736153409275780956493587923278608307331954541187828751 true .nil (.node 13514323484392555227933275475177333348506474747910252590872156395628457364499 true .nil .nil)) .nil) (.node 17073691771238864488907398301359701116090090805051171440410233872 true .nil .nil)) (.node 1140195647478788 true (.node 309522793365457063020344327 true (.node 1532682635914218230701590708804455359487399283166020622 false (.node 67111938 true .nil (.node 186520876919023505693021337208514001002469504991165711565662392233370317240289260997654 true .nil .nil)) .nil) (.node 42172264231827552291533542536512521 false (.node 67111938 true .nil (.node 186520876919023505693021337208514001002469504991165711565662392233370317240289260997654 true .nil .nil)) (.node 419453316914746372 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 1532682635914218230701590708804455359487399283166020622 false (.node 67111938 true .nil (.node 186520876919023505693021337208514001002469504991165711565662392233370317240289260997654 true .nil .nil)) .nil) .nil)) .nil) .nil))) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 5498606892035 true (.node 1025 false (.node 37783544111994295563270 true (.node 41543446089725120676772606120268809 true (.node 309522793365457063020344327 true (.node 102856590568728786910461425710996392212012517004258129152576528 true .nil .nil) (.node 1138133878328324 true (.node 309522793365457063020344327 true (.node 102856590568728786910469931731710043966633575663344657513843728 true .nil .nil) (.node 2826389015794026330908000313179724312480779 true .nil (.node 256177074170563588 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 102856590568728786910469931731710043966633575663344657513843728 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil) (.node 130859284989911365451020149905906999568190663601958474120175412239385843321491257535874851802977652752943909262538175870167630969342971562243172828430776285334872960416937482848683030804938606544564161022706433759663330199439087950025620379525951890899171136122889437616829303873839107687477994285621607279274775671552556865140081022773761172967333250378328765775751736973974968515282700240079051251923118490422377 false (.node 2278281162111098594504000932791756236336179097844195009278060750578830439476336772313926318066100255348936057963806523155688487521375135174442689492020470570516778502845595244588513098506318958559402443077036290380019316342516645562867553497237089060805755803663652156894278 true .nil (.node 20764787714 true (.node 68786588675 true .nil .nil) .nil)) .nil)) (.node 9294315896254548997 false (.node 23156566583251042732993536765790812027213581324 true .nil (.node 23986428118019 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162244579246716788480437831636538389830022728721 true .nil (.node 11265 true (.node 41543446089725120676776179952256009 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 186520876920946104499626281052382771026558523483172735076310536473591492625109019003926 true .nil (.node 217584607805276751466543833120889886475707965414684802834586319267434530472990682909718 true .nil .nil))) (.node 2234822938845219349524903746998050691638435316002465215679503 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 6323358069763 true (.node 1025 false (.node 37783544111994295563270 true (.node 102856590568728786910454959515257397015634292321837512881343504 true .nil .nil) (.node 115290480532595470895275014807386688176190126412225251980909583834136903670938140801100909858389524471046425415290486059202173144447569507127502293336324797456324330335810732037782266452840016811999089658868691419447058404242532038402608988513693298045724650518478449706754226787182080829807993785694332629710372617357949842275841230273218674212264707776084393402475141554031265091783162264507660370903401582259220469390799113638929683396868927169876901277128349959744433499549128798103653947203021238288763897243840251917210988222009822025455220505443601064004243509244906661857111945076817292459344058157101114984795136024130445847277391891351070681831420626064468626195577792858869840404304045130705412009161185214044669882717330238749530873323287962555563948879279555593632556242327596426039462191142929336893923940020951201659207410177746302200618787821986412434920105697814968749346948612436795555670815432430590042081926419123361811696 true .nil .nil)) .nil) .nil))) .nil)
def atlas44Trie_2 : WordTrie := (.node 10143371272461672851443239880712 false (.node 6323358069763 false (.node 266379414196206577382800240843980991690182401485558954167674907734831797972131566186382246279324045984974696080096900100819327704164117898566816796849479025068543708492326931577377286817101417710662645518675884280667191522393974250884148648452554847889847977706189150900490478570853637005715715052724662556057881697693877458901122630448481723438846637740334307323341829355663171078599817196772323833541771107262344554763585866995768136816 false (.node 1685647963893485887666558398529841129307303438243368860064169670606034253908266905031718892579073336479725855123832220782098855213116930973751053183575669289781624664975447101677818488017096045182704859702204072961334776553054365748284 true .nil (.node 29741937666 true .nil .nil)) (.node 1135522202582020 true (.node 309522793365457063020344327 true (.node 102856590568728786910463125295142502700070508634560580108160016 true .nil .nil) (.node 2819582579226485064344933284395646906797067 true .nil (.node 204378943225592836 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 102856590568728786910463125295142502700070508634560580108160016 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 7423003929603 true (.node 1025 false (.node 37783544111994295563270 true (.node 41543446089725120676774667956251657 true (.node 309522793365457063020344327 true (.node 102856590568728786910466530403422329840029298934053282647116816 true .nil .nil) (.node 1140195647210500 true (.node 309522793365457063020344327 true (.node 102856590568728786910473675460821797313910988207685966470581264 true .nil .nil) (.node 2830132744905779678185412857521033269218315 true .nil (.node 271941322301590532 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 102856590568728786910473675460821797313910988207685966470581264 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil) (.node 126563454298051083285814619346597158936396082235842255066667173168018932142466225390199035237208689491911416575664085953446427559767556610856890731879265595361327851262163098709081134 false (.node 3240799246791873630510065716967841654538942146950377133774316207027228318407544913913046074457677937880132782187958347537780069162919013193889267960472351208384407590500133077914041441350984313271316527027522423691437203682347333145700199069804304987667780859810001229297413592634302600034387686294848643973063522257309847803670207532601868840418932537683926188330400951020128439585836547053959551302021614064852276040920146761037265073677197810780760509677317940128336511637391329206793868244283933794374866268175994230028928655934677295165063922846772042703139157626718690781593079613439176391862541917694464561311242249420166329829918540805627539005671263167204738497276423893587112950200338542233566158297034325686111635942422289065022177585232996666286829862786644247836264871424696466425124621138535939724117530692050887977465884578571280654674587771464299924039427112637573429275831837450698018369307020886776810737426568295432185785503722967549917585916370932078116395549280402389864973389767889941540941209093761452177180594954632128114468813931886602980340485647668752369839056104358838282863756358907637239076474014561036794808835828836819703185111351898338608520021387873200706253081135781542436383539372384522078588961676725554908338682876043382689396592074643372422609647634297557099277039905451058496736548396303822727028618642789142370100191768993492015652206224997850041214344454952163640610941156190001936887734242138104780627110760057329486750549543260433937892925764388805269731425648275480497491968206258886538623027768327928725362476779048915915381149934058685830431338975110852874248129948 true .nil (.node 265229855912313881796049209142506529727762367889318451585051390659823878869124595867659287 false (.node 33154017440578336261661398620240867881561256775988231803903650655816137251934153234157606424021900378447550880046072417502390872699279614940545260886342009617067781368133448749 false (.node 508402290308614034668408145246792520030476426918464655438487388823513979277347858629153409430666932511766958554707801136009097568773349966789970088518612967923189268043835164057631621036079269272374072778956635795847353338759147961943572588594127217161667650 false (.node 67111938 true .nil (.node 1309539723781047431474341953887800897278673572672525 false (.node 14541097402617492913754524310804143091096738482325035010578824571557665836093724434460741442592179475153838000691574974044619509454825279165095140452091510367856255628514994552823362789813301902366214094333683084484913655481642489363976133543154139362007882894414318852862207606240716546952789678744648476489235157053541560970344576000168707985257438194615573009951645791840419735324027105580662074012983393388484103275 true .nil (.node 33903305730 true .nil .nil)) .nil)) (.node 2497537 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050564914186 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 14656994306 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213340109133652401603143265561747538502101764802404513808815712920558050894702214419317787 false (.node 67111938 true .nil (.node 19513662513808122746264069585320366882649099 true .nil .nil)) (.node 11265 true (.node 56546008661856279049529690060931098194633978712522211252894846607814097939 true .nil .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil)) (.node 9311206456626064389 false (.node 23187235212757601776914279644458474560313887756 true .nil (.node 25910825153539 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162275247876223347524358574515206052363123035153 true .nil (.node 11265 true (.node 41543446089725120676778241721107465 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 186520876921511578393108045027791477832557704625529850449665185194592424478678630534166 true .nil (.node 217584607805276751466543833296665595323567725923491958011818431877462354450251251715094 true .nil .nil))) (.node 2410598647693079110033710902175282804248463139979725784484879 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 8660139086851 true (.node 1025 false (.node 37783544111994295563270 true (.node 102856590568728786910461425710996392212012517004258129152576528 true .nil .nil) (.node 4935406257231783286966663178169671736698168749084117907482599210385818980008532947747799166463343827006733548785288438269377268842153065012599890031826204656356844741163005036559280121478824837226529070874355823508219835483665083094239600803106240213701861246301137333013426601488840994960639694803853722671034989868124367129369089841115144012924301986099048200020239007678381949683409124256978341073083874497449501384108563998854558993179263668304954016691532115593693438671499320443 true .nil .nil)) (.node 1138133878279172 true (.node 309522793365457063020344327 true (.node 102856590568728786910469931731710043966633575663344657513843728 true .nil .nil) (.node 2826389015794026330908000313179724312480779 true .nil (.node 225774065481712644 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 102856590568728786910469931731710043966633575663344657513843728 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 355000041798524368058922701947912 false (.node 67111938 true .nil (.node 312920284562604394935009894198483007759231733477996429564242186475755519018953680471388192494665660304738869958181925923231897378915747012005224529929427513073041958411455981556271568867419108630230439183265135589553416627240398494077894294877867571822241934564431364824948397492673251128324084973394417278444565759212114200016247124328585011058615249677606738845825560696658812354737324583480421 true .nil .nil)) (.node 10721975069699 true (.node 1025 false (.node 37783544111994295563270 true (.node 102856590568728786910466530403422329840029298934053282647116816 true .nil .nil) (.node 68282108914718556082030669240413615693193516659431357675095820671826157611968259645101863332643320677564909249207606855522394763795547364487659356750770560486124561663006476813060862630019235772309202676043422487774870819288020617670533102115902 false (.node 100224520105988922634432199311117717967207473975416365402104875084386274401457328193104646995328031838564599896286505022389501256574311026302935661942149657722451052549899977192614395669511259545713294945085168985733406935133959431929572714831893103606801309605889272205398160669246812300688053250069186486794383040101114658662857236485487356052802217375447357510074901225691784372713040989800289240653988024133041904724389867509565452436730370435865605958417922699123299778579834445970650510716749999606425759360027437112321738881068078512244298727972616334708080539641395252859822666416676191172471240966680268425330209499673342128237618954308955648322062437434356612205345341015088335439606287926943799543457260942739141286743882024128786873087238518329101199527077556517896280838120497729028901510030315312007332595472492953643434183648847228354958073320955508099886824388911831228050940427858618929671234877943292753653103583444975866026417511947532533577019186606585835580145397307807193081229594411145186245712920238012869221788292776178327891429708618060149198730051019810011390565176898303438939746609011253298516585822788176249841254086760588667027786444412265472563851168865611324388491850564651154310422067049114797169574180134557300850001706566971501959950225688577249169674514985812723013581113016273710142863327629318653544732662938900361397402737234780185389814821015898909784005234879824926535434181926636157678044056335017256521001665874852673791820613207368710746891216608554224206731603683457266438128817207296388416753503401855205792250839980261381296857002125166094893855841778650660333078622933151084840256214070554928314650391063804374743239746670315336763606731755756329939905886025375043899671307954860164098991207650938461378504973751439581770256180019055799892991304747256266639979190766719775475961193782001586366074457832674973191644 true .nil (.node 265229855912313881796049209142506529727762367889318451585051390659823878869124595868232727 false (.node 33154017440578336261661398620240867881561256775988231803903650655816137251934153234157606424021900378447550880046072417502390872699279614940545260886342009617067781368134286381 false (.node 34118300157609297281053487315859245662942518389277183650628310542272319637422355725435082588618944603229347221341522386175480031505541389745712619234463559132993671035413280063161288618209782774819130607249102933521051799970733589333948388522091234615200815974976580 true .nil (.node 3482625 true (.node 68786588675 true .nil .nil) .nil)) (.node 20429194242 true (.node 1025 false (.node 67111938 true .nil (.node 4413140138956527391630534111585680183011389521673229225973881172323805389797869524157846593588708200998307169510099998 true .nil .nil)) .nil) .nil)) .nil)) .nil)) (.node 1140195647159300 true (.node 309522793365457063020344327 true (.node 102856590568728786910473675460821797313910988207685966470581264 true .nil .nil) (.node 2830132744905779678185412857521033269218315 true .nil (.node 242664488431047684 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 102856590568728786910473675460821797313910988207685966470581264 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 30289845264046683594976870012150762966026 true .nil (.node 18925664576665838295544731246518411377157984788885651377074616786388631248753405653228625806988148638846638084509763350014675522477738263338036338473764518675107745870998220218228186389131399943193015141979377734091003523530323202183808320838465283100687720433987247760539794038235660229580088324512602795995151115932446052327246282394082323634820673514887684499773367222186681399533669596505398178692157931637865 true .nil (.node 14295739925507 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 51047503274593304461604435227098884765654464044166248284089744521120826662293586250157664679360207614210361803543849784213360944936832347638737319986332511680576549296714380359097185805838730137113364795672125208098614808284973237517393778809837682245777459981507179841518760728086755398161994741741435252427697852900863699269841799829208151 true .nil .nil)) (.node 319695184298654256120510818703580614958102471479814015085136830077819665098098944629397907582753470831866566494877486433301108531176715943611037937718674205377226743586608123534446792473612952981244893347232707892414501009536828190977368581153495013199822829093056005479535828252621935504010993270227724532065333653093935948991411023549283680601657903127855884395265340171608455147741909101522484679782 true .nil .nil)) (.node 2096570250158518133196862193737746268080698052224243772981595155887691042868959346761109348984066325071216875459022357680710902985142722307118264725352272351583194661228025508518406096844424647095551528266590381441600495428867562225406822952337933685573050033429011971796296640049677281153600718704090574909124172288122950634674760290909812835458637999582768894376958920851406597067873154385216273191662063320064334630620333248839149946583435559171399562873973 true .nil (.node 7468079887903335953086925162299515311370221708247053956336966916260576641209682524028494960890637627634219718229654003142576904201171215493959220289420633984031553909016089380607250769813472474415392911125225689236563273316529841655653203003036641546353177006462732210465133937622960859520491169651989923996982193286214164527177440880809812028504 false (.node 17799274329159068218763142113652027322612361771002239020111798208800990950980556303268170814919705 true .nil (.node 196085049904131 true .nil .nil)) (.node 20756159267843 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 824742774787 false (.node 25706687157964466279767554068718621585061043232312509313966391924628121823036983345173637264047777087856075140500509 true .nil (.node 262008899824949878113588400525937667706998760574797012020159088443171587237835543071242058733875836294042858475180264004315945071083077556120541181216693361029659727126747948678294152191645823923916599736667189 true .nil (.node 213229098836411240219953594192175268675150855466748520550305334495823564306110559679490389697833083118918197825407808730720064696353099731465970150511687126176523679651635623575054282103817466835270819175270049880626676395628053016788121832806390968410641895013138534136199223686854061672906795971324969729657935 true .nil (.node 15106037091492774317445462119685497242273683275529270785478318164709981022259770132941784461183024352652303333632265544562099582792643721367076694905323480478478007467215230310231803190464191406187858716908297734293906600479164360956174901076054058528894183033278889715486935469210369692498517738059914034714006404088230877821012820401167936782685586761384154211800459128424748598323364264415038826876369784698308657155179 true .nil .nil)))) (.node 3242263314206551782288310438391164329196373365298397329053240791861212502557716 false (.node 67111938 true .nil (.node 824742774787 false (.node 122011683562365876035357295827342635719255222554799932168459091282674725738831412724667023745401754166301499333047918039409407036449 true .nil (.node 88309180303827695648165162032545723597223817774368139190827547715015375328916927128942247393910900219981786101889430752589067188094208347284687074553407877928343282095235122021457435226999958019019099087923560794934397143962489982011 true .nil (.node 5885507323176400422809496499866666095327639969489399540042768277809458238804224897853728760744969521327605582729377934489057892887126690657722682980879904041272712813675276267594541974650833392257214336137294654083026619509380691709462342218064147641795121089422700207274877885331469084813928248567650279429954817980173862808699795015536217175 true .nil .nil))) (.node 217584607805276751466543834012403854021434610241781395277726077463601960210126409303062 false (.node 67111938 true .nil (.node 824742774787 false (.node 590077933738205951236929057357002401935907557611283549974914530765559146331732684167043043841383967297343550385957630575957700445110662193953639461 true .nil (.node 34901939055263557643445016812333501048921217939937411932536524934359384551718693924671477827026906538784192229536746729880984487892866087848437503234217663032479442520935184068443881876498038121604097280511840254513284075241529452272085634077725866846063681 true .nil .nil)) (.node 14601855853697655996530090724469552396952784945902530904580152178546600134381273377299878642712 false (.node 67111938 true .nil (.node 23190291543372673348873453003122784674575074525855863694891271525800100120003401430032509919479024547478015144441875649148201386742331308568002845168750402739455109082647596 true .nil (.node 979913958633399893389922331353978920411691178759765098775005596794863752597419935373974557849867519002 false (.node 67111938 true .nil (.node 65760912581630459303118796819235089168122254634994703918306248967704257217017852129904130005668225899313497116 false (.node 67111938 true .nil (.node 19513662513808122746264069585320366880439307 true (.node 309522793365457063020344327 true .nil (.node 1774112282663656452 true .nil .nil)) .nil)) .nil)) .nil))) .nil))) .nil))) .nil))) (.node 46397836180615455412495902328742467722762632403354637 false (.node 67111938 true .nil (.node 824742774787 false (.node 122011683562365876035357295827342635719255222554799932168459091282674725738831412724667023745401754166301499333047918039409407036449 true .nil (.node 88309180303827695648165162032545723597223817774368139190827547715015375328916927128942247393910900219981786101889430752589067188094208347284687074553407877928343282095235122021457435226999958019019099087923560794934397143962489982011 true .nil (.node 5885507323176400422809496499866666095327639969489399540042768277809458238804224897853728760744969521327605582729377934489057892887126690657722682980879904041272712813675276267594541974650833392257214336137294654083026619509380691709462342218064147641795121089422700207274877885331469084813928248567650279429954817980173862808699795015536217175 true .nil .nil))) (.node 217584607805276751466543834012403854021434610241781395277726077463601960210126409303062 false (.node 67111938 true .nil (.node 824742774787 false (.node 590077933738205951236929057357002401935907557611283549974914530765559146331732684167043043841383967297343550385957630575957700445110662193953639461 true .nil (.node 34901939055263557643445016812333501048921217939937411932536524934359384551718693924671477827026906538784192229536746729880984487892866087848437503234217663032479442520935184068443881876498038121604097280511840254513284075241529452272085634077725866846063681 true .nil .nil)) (.node 14601855853697655996530090724469552396952784945902530904580152178546600134381273377299878642712 false (.node 67111938 true .nil (.node 23190291543372673348873453003122784674575074525855863694891271525800100120003401430032509919479024547478015144441875649148201386742331308568002845168750402739455109082647596 true .nil (.node 979913958633399893389922331353978920411691178759765098775005596794863752597419935373974557849867519002 false (.node 67111938 true .nil (.node 65760912581630459303118796819235089168122254634994703918306248967704257217017852129904130005668225899313497116 false (.node 67111938 true .nil (.node 19513662513808122746264069585320366880025611 true (.node 1025 false (.node 37783544111994295563270 true .nil (.node 78905346577474074284547601057745928681341295803497638394647971863475218042541147911913920511847440670253462083836221952297936578637372734185139233252431591302385185856513623321608434082477739681484566598572443054923282027311585636504469352087772558409502402354829675831351880448477752391954711480023621589890540138448773100373888423667266137876624585587944922445395808653456023139215449914585857477835473073375844726150222011203929344918637679469467201875706299164649714206717064850763715475065566383754238026076927085979517827466117542076552824146862163816226499656561104658575164813547782438717752549031903318695631346774009229493278242798450596255769570788002119709827943405905626973454537909908906584774275068399890313411318372202986854527079544979166645729611152671129759944866024954511128647346569699005803025717612887376106526058045705981229778278071721862550841438897669363606534309670680174404394815764758451201456367242111984879 true .nil (.node 232180058854939857458993920259832902175344755945635893182334598355365579796335247890417236459525071839900003290871288066893207843256097509215835235691172359876835658317209717007056220816210611953862953237843984235754943370729492798930739308004514929050929002473493678802016326684547768334009580051352041123942441260803537408740774551809637100136119475592542464797740058799462211132184963558544612148951824215477566780085470010648387982640148256378102648588947991150486719116778331431679334296155229355548813937385318982445570506615624616552760891435948557027403665565962814573073518856257871499335002055122016092289011355251766911179347131069794302232122290981971937957789810994331062505978471127653696308101525385052883584895853203192911365503223839643913124246233229846834527291713180930101524877262249732823383146292245955711885840704304835062165434698525800332441301541674185563600711256129939831558254619787553296945944826800331083484252134868374925115910010102 true .nil .nil))) .nil) .nil)) .nil)) .nil))) .nil))) .nil))) .nil)) (.node 79673466534188809624338362253569547171609658558674309333090217560198224271864852 false (.node 1025 false (.node 8938532673163184578525556979124561680791901016743437451836175868301818970283367330807861748504933465924819105406023861243200505299201622895205887636715538112499760466530912512366305992510711940999657625970736102201760210987743411084383108332957898224269022828998329314743519378313512246392362766274675637870168488882211880675773390598630504231259853444112479029773407416707947017426028249117174709433770777114322206872542652197848755756933003499695058396332609930977572937945196001961705945105690883995505659226443698942927393771148869483950467831276298486195213439798045842 true .nil (.node 26265238823646206191772882531875730728985457043951262475949723247131531131066501434589811719979816061298849878317340487387591018707630866244863478443211613790916493424908739211844744537449905950953810797371253129544131578708065337509040000969132622000113964490525147338359656401554441769748567313789289111173972698764174498699782998137176425618272313311022943362469598124315304953829429188473578862558954893742302167217541830900340654455406905776052255945452936390608368087469721541093485506297861532940538109185749499452103935362758968259160240720664079869209714110086876181111730547737747067896870041 true .nil (.node 406445304150236678978603089646435881318011775616773854649611623092992898377706795135978100600314693815111358582817896379107347727081846565889089573756754000582096415922936503846557401596803744196555743810779901814779884215406993938246948164542191645568467525805452908250652878801298141911306252194474536472239507406989626721260751158784730886516135636396158951365406482471409704107748379666241588639353450484779224062973101175188355257970231017366533303152391287688882343287867008567285037149752229553648277370150665750638987487611351644827192033996869758520777536292161153647112886561125100569017357056040025949630401400093800002890373462056220951520196521763399835216478387568886862580970073810549728215521101350777348747063853144478481296409631113977429789813242930924741 true .nil .nil))) (.node 289964459640667686676454528176394311774238148051226688257802811994746784924718645144728583896991222122712445307836234265285749184039472264574422951736883994425020478846799878335397605354672069540441709855993749029310811891914988731512689861518479518426842688851634331018126597466959727592214935957926404017111311401958200127418214115113371393057516077521533661324311550577685320368907213549627192511677931874553783649977587882892311405291594690988633058860174606768879049876537114934687412456218915732087999313025253134987733487703407201418 true .nil .nil)) .nil)))))))))))) .nil)
def atlas44Trie_3 : WordTrie := (.node 10143371272461672851443239880712 false (.node 872236767982761597207412234781704 false (.node 41415954426169310573231990332001462698773348821921703749363365734888466 false (.node 265229855912313881796049209142506529727762367889318451585051390659823878869124595867304983 false (.node 494033358105694297874888757172835884713549267887893793045038739678504128037902015956604576468794053471796972752303964160441196454738707679474055037319172634020882684971 false (.node 5669525849060401791996991771158542993679538336664845985969472048976251459222935308429982205283358688044437483638742551000139555255062118430616100084663227180241630740067603662202236597865188017386192748328393222236544132384619189300844912935108550523537408742678394076528972231528354498450406764950605 false (.node 48647217314300178337468164894721160146005522980682720315278946120187546304181301288554667800133387657519690518413451135560933879968763787187464921022754073875782187131274933361376353872773226627713030660495891089156863123036890434374502672585333734957975835170004860511111607474816127859772175923199580557845033979402927800943694694983960537724959774316067480875542901276080542084065010162599013 false (.node 67111938 true .nil (.node 36152444018331872392237335490094825532965862631228600660865140593509606791576535952995540634686505527795647353239303592991 true .nil .nil)) (.node 25194642434 true (.node 68786588675 true .nil .nil) .nil)) (.node 124881285397507 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 26592098540024389153784262012767462230050180062881760251505956599161450387829934761479341837941918157579066025327053805909316139445668749902985745656370323153297213622577003896382157322677218976695106423141531699632282617543220019368008677455488017466042596666873738576978250823 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 11066156034 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213340109133652401603143265561747538502101764802404513808815712920558050894702214419317787 false (.node 67111938 true .nil (.node 19513662513808122746264069585320366881358859 true (.node 309522793365457063020344327 true .nil .nil) .nil)) (.node 11265 true (.node 56546008661856279049529690060931098194633978712522211252894846607814097939 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 102856590568728787604593049832585768537186290134570390012849168 true .nil (.node 3212859208199731694458914741927072755593542230835271445782364367202574229277982601939561449824803033679162434350962393598995763229204400943309634866663661714279465 true .nil .nil)) .nil) (.node 4552508393534421371433999618587238296416985319982509412928189085892632457294146457949723857400085415723513061842407766784129775972597482101755619576870 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 68385435329539 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213340196417737920182810797304176014651438166657572007062770768571691749029152356695524379 false (.node 2166905443809244587291682202979777858469546969966294754797449187922483293827556016507785841688 true .nil (.node 206531987659779 true .nil .nil)) (.node 11265 true (.node 17089982466867630711754478937968540380206604949032069759265691623420172024761903011485984149734425 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 1016542056878274539973766820106671353489458703658164562755408050410855470056133007162903881829444822204152800406977554725015098448836158554935041078296121446541981020175753350206904670129987145782616770348264944309285007375209844061533009862431420974451481251403210564145447822167112 true .nil .nil)) (.node 27979586363743707148495685064898185063554276439602765417530305948938460384020368393010933350876482983187013046322348183754114308194233258005811369242382975119702795277652805644338837320843378683104396140183013375463953297928225394430343230363114224459189313 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19513662513808122746264069420917951345722379 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 4332903483518917907849414663 false (.node 133277631694045915409328013308860967939606833304174842287793773007388286759981410804154669350788805175766515272134632231589074250502026340595507459888196007191554026281630494275410990343989036212711690250668690944603855796090472180296851204960717447898627983587411435405649278028806598078768027511085402686705446759299537716394992028101005506404072567273072190813378774245349352922664390376801573483325455644853289780947219166523813090272468612086622038699914021749342174658523433248531385565708163163075011233550355078583099463537589188308167809747965482358934826128 true .nil (.node 391588341503772656656593182936652555971467751777688543983047600221389276670449639197223992000740748663680333426750894459447412926162364646712667511429872152968602873873292481592878683366447073723173052518905510634154840404887889534504720701645666637187321500354942318181181697219537209515425834435487769630099622941092612335590643009225175066757527731399035241465292789362421631128299605488578899550332593515491215327906096543016462695884225000694880666679731676736743692843927422598533141556950796373394213788778182539887314430130942429285134529151189348964616852531200510965208540799230293143 true .nil .nil)) .nil)) (.node 133277631694045915409328013308860967939606833304174842287793773007388286759981410804154669350788805175766515272134632231589074250502026340595507459888196007191554026281630494275410990343989036212711690250668690944603855796090472180296851204960717447898627983587411435405649278028806598078768027511085402686705446759299537716394992028101005506404072567273072190813378774245349352922664390376801573483325455644853289780947219166523813090272468612086622038699914021749342174658523433248531385565708163163075011233550355078583099463537589188308167809747965482358934826128 true .nil (.node 391588341503772656656593182936652555971467751777688543983047600221389276670449639197223992000740748663680333426750894459447412926162364646712667511429872152968602873873292481592878683366447073723173052518905510634154840404887889534504720701645666637187321500354942318181181697219537209515425834435487769630099622941092612335590643009225175066757527731399035241465292789362421631128299605488578899550332593515491215327906096543016462695884225000694880666679731676736743692843927422598533141556950796373394213788778182539887314430130942429285134529151189348964616852531200510965208540799230293143 true .nil (.node 293333736065355735064008285854089527305386602494843642707172200567621900108860743095799325113828557018921862295427611552366165586570112635957915385272451941213811830071678546407296063347903513800713855920599930201730095899117230343598039026364515860865704674028056902785105861293629495845983972521338425095795062936733729897377610015192898985790809666431603474695139658240995181334611427448466612001889818497558785154841502899686853557255325309805748443759383094459390167939337954364183393497532939969695553025155297347282364974483908926703989279927285907859018847270084124515142762246021657574272333724303771472572377151713977659294401193802916 true .nil .nil)))) .nil)) (.node 137422717410200783632992812039 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 187095048329372343482029058580006202578001314448397 false (.node 41415954426169310573231990332001462698773348821921703749363365735011346 false (.node 265229855912313881796049209142506529727762367889318451585051390659823878869124595867495447 false (.node 494033358105694297874888757172835884713549267887893793045038739678504128037902015956604576468794053471796972752303964160441196454738707679474055037319172634020882967595 false (.node 7576654306162067083517458700798312189988894617956444498373804494108958250159788097465711624324585368595934961350910332670536734325253618162252677489330424448285182093433597245721266444232295231097684819801580629487948045086682452113379217969573266496 false (.node 67111938 true .nil (.node 1309539723781047431474341953887800897278675216432141 false (.node 3264659490723815923224897182249416654160504784959511304788091917242993699421005579516639957964330694167767488322297788027004275463816093242488525889686744049175819689815279649557668584863811768600372405623048927661039801990497947143339424922165690013906846037710273063379159354848818949548062025014075096513466518399129882995349478943200089907551194900047665588899409487901915551765795334160468339068007 true .nil (.node 29976847362 true .nil .nil)) .nil)) (.node 147562085417987 true (.node 1025 false (.node 67111938 true .nil (.node 1016542056878274539973766820106671353489458703658164562755408050410855470056133007162903881829444822204152800406977554725015098448836158554935041078296121446541981020175753350206904670129987145782616770348264944309285007375209844061533009862431420974451481251403210564145447822167112 true .nil .nil)) .nil) .nil)) (.node 12979041282 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213340109133652401603143265561747538502101764802404513808815712920558050894702214419317787 false (.node 67111938 true .nil (.node 19513662513808122746264069585320366882057227 true (.node 309522793365457063020344327 true .nil .nil) .nil)) (.node 11265 true (.node 56546008661856279049529690060931098194633978712522211252894846607814097939 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 78420039447555 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213340196417737920182810797304176014651438166657572007062770768571691749029152356696001563 false (.node 2166905443809244587291682202979777858469546969966294754797449187922483293827556016507785841688 true .nil (.node 245707811310595 true .nil .nil)) (.node 11265 true (.node 17089982466867630711754478937968540380206604949032069759265691623420172024761903011485984149734425 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 1016542056878274539973766820106671353489458703658164562755408050410855470056133007162903881829444822204152800406977554725015098448836158554935041078296121446541981020175753350206904670129987145782616770348264944309285007375209844061533009862431420974451481251403210564145447822167112 true .nil .nil)) (.node 27979586363743707148495685064898185063554276439602765417530305948938460384020368393010933350876482983187013046322348183754114308194233258005811369242382975119702795277652805644338837320843378683104396140183013375463953297928225394430343230363114224459189313 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 48313488277890559767012453442219932723103334967159298323779486748773394 true .nil .nil)) (.node 3551605793133244894395758997732531851724217710182604513369127841826427487977583771299994638387925511029067624440179900770862767537153150998722156543704702777013818356388904150431841879723698049372632353257942712542196268895050800415815120599270007582839356753637354418930691155742285479222946907477612681004918557125796311508432495032915160310773687792783835657665427586589097488918884065549600949932173533262790636502054994259919266075106848858044083315828 true .nil .nil)) .nil) (.node 3915939350193765518200608855454992073778581756113194954139952307978777385001280869173518485837105667572960739454901963160970423998533759647716514288950897210428690766902359948776587483610537945129903775515942086274839237138440665383619170114811552601422732372485089989613826004293500176894745623768007534819789068317423828851058785539278970585057960263827212579974526608638605961695240606821364516739171359699374250828178300742595479702043468913 true .nil (.node 11484792426502846439472336164991331141246326496804421990597370394366323825850242249844340084109036814483976956820912380912156058391061436153944177433052628429863267972437062434857694529005862400063780255639425625315076768220607855335405265591462261708372308568915020390822789760745938480256726276042156135406450505750865156669314254961152737311363032547214758789745281160596413615845652096415301717226461018352454657978737783566099399575956709081496877032982441706280465528 true .nil (.node 771409815652642519709265038989713815253890565704945321351707729779562145420237676476441958260699176691843183938264251733406539074182732191703647198866483395515389859848316450406268820247216289447055672472436098875041691998270163856898006669559173541720267234047425467328387739934423707779589733339764698943781401265351115500341839272415360538917626777845265713030188713401150505031212789122206416431462811546851528389908801904830349814609529622642943782314716442279651838177313914 false (.node 345562272400737820712437473134159468382854861788045814299501232725494856306084962718728353815898262018435974970120157386300087767999662926714817418281414449818504234 true .nil (.node 19513662513808122746264069420917952724702219 true (.node 309522793365457063020344327 true (.node 42312747132841149731129029642794668499033112605478854007962086657027182404998773866565303245459717783140855447132270093143072 true .nil .nil) (.node 1192806631344280265850752449842213330778932294776616662980212153237508756073926855498430178345019248741403 true .nil .nil)) .nil)) (.node 2711745966696011430367924147056273449010056429864989855228466460817554567386220954104695687965051793159808265718397430147572846868750558920735638331964881998464102674782912179782808933447905396486666640766918955895783728312420827084194749582651442312898529642677714776373993521458418415241344792857270778321403213231626247273342329756342051134227187781988492020852654347621481328213608974013533138090475855148440072210110101538537991922028472499489822759531761240086084005008645983475373267741088360975170715231806178971631147621191911027783505955771962553884772496874208094627849604399916168252568 true .nil .nil))))) (.node 42410611636261382625451382868542473 false (.node 1122581694110335241894911993926075522342324055862285 false (.node 80405069719431926996071964917770038464054354984186818725719325188331065553456930593591302990423322434128706538525 true .nil (.node 7374609410 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050561848330 true (.node 309522793365457063020344327 true (.node 42312747132841149731125670025681451707031087938742173105533095273636234914850488960075651460330870528358910734920747466099744 true .nil .nil) (.node 480413823159678178892568867918541427350984267454687719266223244237352008102932 true (.node 309522793365457063020344327 true (.node 42312747132841149731129029642794668499033112605478854007962086657027182404998773866565303245459717783140855447132270093143072 true .nil .nil) (.node 1192806631344280265850752449842213330778932294776616662980212153237508756073926855498430178345019248741403 true .nil .nil)) (.node 1216710727846861828 true (.node 68786588675 true .nil .nil) .nil))) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502864170037157705688154494012502404593003448166450265106 true (.node 309522793365457063020344327 true (.node 842601189939026222370948814519196044319697949494527460424500669457 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil) (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil (.node 2773634595927732947845668871336459310697472790378051259741074615776570022526232867708147216511373476032662493844505916093471 true .nil (.node 150027697414538150102646038818562046156704627627481127584144222775313528877897783115915610503500888716227997511645393527810811974075313559534134367728530165530609989315984748820532203946529185323249422427653068598682440975075833285691 true .nil .nil)))) .nil) (.node 1366086367706862223125340483226467294865080752016843899525434347411610149853910967317 true .nil (.node 3626514452020989584131588257847734507099972631621063319423690577125242434784365294886211260506299264056552338460 true .nil (.node 2720709839233597271080863592444125164664809000956877380128534197729627409531666192118986306346033633924978744318662542476791183593519116260238739732676468330652713 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 5165130265239398206449928697321950015212895764855973744563759465211765874847733753193777317939552895017877530775161670687 true .nil (.node 3816243142484394332682706516209936957819220090344311817973517499564861351817575708738948596521596623088192173866148330588786784635216047547511661263105570824946644599435423680427959912726917343756689356703888836912968502275638190833241064819843813460289278488427471119854105019740546504404204892801406492921721348849059141521216616230662398065824674641055650051211493243731102201968006520568896740864822375 true .nil .nil)) .nil) (.node 4212931812962803908061249499712672631887352933966240161192373289802156794341662631249070049618801157521327333605114266432604976280329806091672158190103184618480610260547551637796015194441403687604105483990388048018503158820659127368181519979170753746235740007180974474870585033658786303164895325030574321616437276111735007841714807097292725283486060096520345791687051730629038861362228589759588 true .nil .nil)) (.node 1192806631344280265850752449842213330778932294776616662980212153237508756073926855498430178345019248741403 true .nil .nil)) (.node 755206519109536043918725406764816763170749229298073450247052413970694565787738979090939061737789602774948080687694236992885028131902542803358258202596067161114330503449769889967039524243218217440696081485206861598210490278329759834311740 true .nil (.node 611671064503915393189457754536287239181951741244093920444101698725259421135831469818368447268504275903483448900039456655677337760766942566513772672908399009516509295183454967832510875166072151730123965293068346508806097879318626633771650628894399556416249531458 true .nil .nil)))))) (.node 24028318276404416612767640515911793195329712782893531033546240567657147643332314931069828429952534815738240026623186155792090012877587491 false (.node 67111938 true .nil (.node 6881405762344284290516537861905358535962989960676243507949619313665218544098270728346217097130025593512987 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19513662513808122746264069420917951346363403 true (.node 309522793365457063020344327 true (.node 42312747132841149731117550950991007252454005713790940731036713220451282519946034912005630277579343009544081366104699031260192 true .nil .nil) (.node 1181327939540619019271645558154300053853558858200716777927473198677835788193552081901656097317448186858523 true .nil (.node 362022386910604292 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 42312747132841149731117550950991007252454005713790940731036713220451282519946034912005630277579343009544081366104699031260192 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil)) (.node 9263820828074645401402470818996798473 true (.node 309522793365457063020344327 true (.node 187095048329372342615000315715567723760208885300237 true (.node 309522793365457063020344327 true (.node 1532682635914218230701829056208889189821317123498050574 false (.node 41415954426169310573231990332001462698773348821921703749363365735160850 false (.node 265229855912313881796049209142506529727762367889318451585051390659823878869124595867728919 false (.node 494033358105694297874888757172835884713549267887893793045038739678504128037902015956604576468794053471796972752303964160441196454738707679474055037319172634020883305515 false (.node 7576654306162067083517458700798312189988894617956444498373804494108958250159788097465711624324585368595934961350910332670536734325253618162252677489330424448285182093433597245721266444232295231097684819801580629487948045086682452113379217969573266496 false (.node 67111938 true .nil (.node 1309539723781047431474341953887800897278675217015821 false (.node 3264659490723815923224897182249416654160504784959511304788091917242993699421005579516639957964330694167767488322297788027004275463816093242488525889686744049175819689815279649557668584863811768600372405623048927661039801990497947143339424922165690013906846037710273063379159354848818949548062025014075096513466518399129882995349478943200089907551194900047665588899409487901915551765795334160468339068007 true .nil (.node 35698758658 true .nil .nil)) .nil)) (.node 175191224740867 true (.node 68786588675 true .nil .nil) .nil)) (.node 15294635010 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213340109133652401603143265561747538502101764802404513808815712920558050894702214419317787 false (.node 67111938 true .nil (.node 19513662513808122746264069585320366882937867 true .nil .nil)) (.node 11265 true (.node 56546008661856279049529690060931098194633978712522211252894846607814097939 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 91203775005699 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 14353365326583219957985960665927990853836348684152171012034827489606781320237738384750397535781869578670281063393433666796576922551982813072642552624482430088963175889254158821772735391419873338854451 true .nil (.node 11265 true (.node 17089982466867630711754478937968540380206604949032069759265691623420172024761903011485984149734425 false (.node 309522793365457063053888519 true .nil (.node 27979586363743707148495685064898185063554276439602765417530305948938460384020368393010933350876482983187013046322348183754114308194233258005811369242382975119702795277652805644338837320843378683104396140183013375463953297928225394430343230363114224459189313 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 48313488277890559767012453442219932723103334967159298323779486748773394 true .nil .nil)) .nil) (.node 42410611636261382625451382868542473 false (.node 1122581694110335241894911993926075522342324055950349 false (.node 80405069719431926996071964917770038464054354984186818725719325188331065553456930593591302990423322434128706538525 true .nil (.node 8398169090 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050562186250 true (.node 309522793365457063020344327 true (.node 42312747132841149731125670025681451707031087938742173105533095273636234914850488960075651460330870528358910734920747466099744 true .nil .nil) (.node 480413823159678178892568867918541427350984267454687719266223244237352008688660 true (.node 309522793365457063020344327 true (.node 42312747132841149731129029642794668499033112605478854007962086657027182404998773866565303245459717783140855447132270093143072 true .nil .nil) (.node 1192806631344280265850752449842213330778932294776616662980212153237508756073926855498430178345019248741403 true .nil .nil)) (.node 1441922737290529796 true .nil .nil))) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502864170037157705688154494012502404593003448166450265106 true (.node 309522793365457063020344327 true (.node 842601189939026222370948814519196044319697949494527460424500669457 true .nil .nil) .nil) (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil (.node 2773634595927732947845668871336459310697472790378051259741074615776570022526232867708147216511373476032662493844505916093471 true .nil (.node 150027697414538150102646038818562046156704627627481127584144222775313528877897783115915610503500888716227997511645393527810811974075313559534134367728530165530609989315984748820532203946529185323249422427653068598682440975075833285691 true .nil .nil)))) .nil) (.node 1366086367706862223125340483226467294865080752016843899525434347411610149853910967317 true .nil (.node 3626514452020989584131588257847734507099972631621063319423690577125242434784365294886211260506299264056552338460 true .nil (.node 2720709839233597271080863592444125164664809000956877380128534197729627409531666192118986306346033633924978744318662542476791183593519116260238739732676468330652713 true (.node 309522793365457063020344327 true .nil .nil) (.node 755206519109536043918725406764816763170749229298073450247052413970694565787738979090939061737789602774948080687694236992885028131902542803358258202596067161114330503449769889967039524243218217440696081485206861598210490278329759834311740 true .nil (.node 611671064503915393189457754536287239181951741244093920444101698725259421135831469818368447268504275903483448900039456655677337760766942566513772672908399009516509295183454967832510875166072151730123965293068346508806097879318626633771650628894399556416249531458 true .nil .nil)))))) (.node 1612513143359938403465564250983214365541507130306263587693322084265466507800362009015250875559292014623417324241015988875534745832604454640159781 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19513662513808122746264069420917951346402315 true (.node 309522793365457063020344327 true (.node 42312747132841149731117550950991007252454005713790940731036713220451282519946034912005630277579343009544081366104699031260192 true .nil .nil) (.node 1181327939540619019271645558154300053853558858200716777927473198677835788193552081901656097317448186858523 true .nil .nil)) .nil)) .nil)) .nil) .nil) .nil))) .nil)
def atlas44Trie_4 : WordTrie := (.node 10143371272461672851443239880712 false (.node 9263820828074645401402470818996798473 false (.node 1025 false (.node 309522793365457269254260743 false (.node 190559672220485426082334878475107113400911809332365542988188373045131874359540266801335105596334653487832699320650020224124701214460024331300 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 42312747132841149731117550950991007252454005713790940731036713220451282519946034912005630277579343009544081366104699031260192 true .nil .nil) .nil)) .nil) (.node 1380203126088521538974212539522724808394316127965910614765566901881741972274921831507839428924983644277076974356194455519528852891608423208331454355750498085519645538484792452008281792815223902846314944917980530705990238108167431636309525867249607082381862485898617671811200709131482520765570411780823241936203293858911017687271301936593306854291768529629881413530997058935389280 true .nil (.node 4026259434778690317014953025854098539339620278351900206253945699785961044451339664421270266016707727496775490285471016595862795899308152307434967205507364555332979393858341136742262841586174011435768060652972542286119116467253418667126501092212096043852745210577422621630200490784790046415164765274745869398935299119125927200211953716417153091986889736728482715202312428739530822659422927292782882574054503 true .nil .nil))) (.node 1549454653341498623342970034008957006686852978108094344565555142159784545519343713820571335934110486032780306508489352914490052057215213020962105779214349731701067999907841160934101073373479584363941057945455855876516074251767093188749464981648799485369303232806430538242170279574754244006464170819687626955631561031535182451114471163839406182498101580589585648516189 true .nil (.node 4491074383394125177931663927662333609857997679996338879284630075827072978726353770963598246003474143613421189228942821953014839304881200565228031895330288128934402680374758041315825709935542265653946902482379644296762363863022366301782524639394870883635097916624083197704654574393162098709852318584227775121927472650037908963596893875370978442799022737761306472387736995367332442996010486084708 true .nil (.node 301757096568092611029963179846310346860380291817541485048858388197901230331846567449855461076749695503901609508117518513002540869166818867011239131788161833474754868536951710521583844148122177325088652912060346238784175499198447026401366777235270036111547170739258679673969860904067926210060946100148211940492529814380166347457231460354601199490014954453388197074425098357274252934978167338966573909094 false (.node 345562272400737820712437473134159468382854861508764394379457164068861020076267028068323161866839176036018471320826481469927858954295343712090535356244035254523792426 true .nil (.node 19513662513808122746264069420917952723794955 true (.node 309522793365457063020344327 true (.node 42312747132841149731129029642794668499033112605478854007962086657027182404998773866565303245459717783140855447132270093143072 true .nil .nil) (.node 1192806631344280265850752449842213330778932294776616662980212153237508756073926855498430178345019248741403 true .nil .nil)) .nil)) (.node 1054605986466882130498594214393417745648310597345832597753397141795263991493620763090606069070413276513879514309957714373111919923438440723009580135017013803894761373378047217497526975528235154669017086167927280158641582329706530143569153338943694329810787832573457185731975738852414070414329561455051425762284964622141463606242309838963737600143718421218899778612952796391970770345188084585710653439937179163041509244128312758174779376115943192225993319694132444154189478503108086452711000656205605899121513805878660228 true .nil .nil))))) (.node 42664141769302985847765447750544393 false (.node 105957740910714579668260825319771268118852258804337460132187152 true .nil (.node 43229962202115 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 5691875995095523564100435538908225741083491192839393194195169509136766260788333589 true .nil (.node 11265 true (.node 1532682635914218230701829056208889189821317123498050574 false (.node 137033898206828032457874999258554140910928229388 false (.node 7014638926843136236036439672195754537367583145474434370326798226118298207223134810720501701004689503281728177033399856782752978966237363361575603238 true .nil (.node 78500461721098552677382 false (.node 265229855912313881796049209142506529727762367889318451585051390659823878869124595868412951 false (.node 494033358105694297874888757172835884713549267887893793045038739678504128037902015956604576468794053471796972752303964160441196454738707679474055037319172634020884270123 false (.node 508460663407244521866649777577490624187506890426770991764915866957746880391651197701645186060017691357494470274143497791381806510837576826758544867267336905362245318323470570593883051713748685071583101286928781449341094996788040890063278519146448475087965250 true .nil (.node 251755997799427 true .nil .nil)) (.node 21972931586 true (.node 1025 false (.node 67111938 true .nil (.node 4413140138956527391630534111585680183011389521673229225973881172323805389797869524157846593588708200998307169510099998 true .nil .nil)) .nil) .nil)) (.node 129417408476163 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 19513662513808122746264069420917951345722379 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 345562272411423420920050807487842268428579172226448556924218184168075281467341756195855889195224763676693878890466342805243710016579732019847086825042703343197097002 true .nil (.node 403113221178480825320368487610718942823264297819917255770997596206637496198752557102853579554484046857843788037134297069145630017102230162469255424200409108602424362 true .nil .nil))) (.node 7303976839690799306826248093772481567729156966743443491380077415642215744315959017391424002088613881482871135249151566962438905136404237347 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 232332802180059656864423575329473730288226447325608617521297059513057507571390194927197230567605125612822391184756594023469705351088775473804737484470392528401820769135784431623373961983765846902640735646559180879327512904284963664575162855043837981640399000703270237738074979397274257479023692109480532829046523099402915272862222742581070567237011915228753909862071467782516016679140649362933433263048554624220984550301090853497709881096520318777926283000253473121596462512715750469105087179885206660937611497595190258979948085443754550664077497468275620583839469476208299261696559833638815946548630936177819 true (.node 309522793365457063020344327 true (.node 42312747132841149731125670025681451707031087938742173105533095273636234914850488960075651460330870528358910734920747466099744 true .nil .nil) (.node 480413823159678178892568867918541427350984267454687719266223244237352010466324 true .nil .nil)) (.node 696949507116669750901460714784405456811486219 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 1532682635914218239923239272647273208598336559626306574 true (.node 309522793365457063020344327 true (.node 187095048329372342615000315715567723760208885300237 true (.node 309522793365457063020344327 true (.node 1532682635914218230701829056208889189821317123498050574 false (.node 41415954426169310573231990332001462698773348821921703749363365735351314 false (.node 265229855912313881796049209142506529727762367889318451585051390659823878869124595868011543 false (.node 494033358105694297874888757172835884713549267887893793045038739678504128037902015956604576468794053471796972752303964160441196454738707679474055037319172634020883717163 false (.node 7576654306162067083517458700798312189988894617956444498373804494108958250159788097465711624324585368595934961350910332670536734325253618162252677489330424448285182093433597245721266444232295231097684819801580629487948045086682452113379217969573266496 false (.node 67111938 true .nil (.node 15713859690124944145756450182961675701419404547652916133411582472751476473993102493809593381426110663069207704562755561791054236511176730803380420800184400284291586240840602049153791553850802793308447417657173191695450317925410945207364993611362534226791473408144437473417875337608471575623556369953224991029143868727264617682432631252419332638313885677979168928495797678437769365623372783038023358736474880333840347507102875479944157762931403900709768308 true .nil .nil)) (.node 207219283104771 true .nil .nil)) (.node 18063287298 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 115444960345719855281620369595436842458723381099199163672311048284551390181935679448773041597649227964834595736605 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 106874131295235 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 14353365326583219957985960665927990853836348684152171012034827489606781320237738384750397535781869584497253697385676371570196136982520981708820489613431186504492682028269570751360155854060446501833779 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 48313488277890559767012453442219932723103334967159298323779486748773394 true .nil .nil)) .nil) (.node 42410611636261382625451382868542473 false (.node 1122581694110335241894911993926075522342324056075277 false (.node 80405069719431926996071964917770038464054354984186818725719325188331065553456930593591302990423322434128706538525 true .nil (.node 9623096322 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050562595850 true (.node 309522793365457063020344327 true (.node 42312747132841149731125670025681451707031087938742173105533095273636234914850488960075651460330870528358910734920747466099744 true .nil .nil) (.node 480413823159678178892568867918541427350984267454687719266223244237352009389076 true (.node 309522793365457063020344327 true .nil .nil) (.node 1704296728864246788 true .nil .nil))) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502864170037157705688154494012502404593003448166450265106 true (.node 309522793365457063020344327 true .nil .nil) (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil (.node 2773634595927732947845668871336459310697472790378051259741074615776570022526232867708147216511373476032662493844505916093471 true .nil (.node 150027697414538150102646038818562046156704627627481127584144222775313528877897783115915610503500888716227997511645393527810811974075313559534134367728530165530609989315984748820532203946529185323249422427653068598682440975075833285691 true .nil .nil)))) .nil) (.node 1366086367706862223125340483226467294865080752016843899525434347411610149853910967317 true .nil (.node 3626514452020989584131588257847734507099972631621063319423690577125242434784365294886211260506299264056552338460 true .nil (.node 2720709839233597271080863592444125164664809000956877380128534197729627409531666192118986306346033633924978744318662542476791183593519116260238739732676468330652713 true .nil .nil)))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19513662513808122746264069420917951346553867 true (.node 309522793365457063020344327 true (.node 42312747132841149731117550950991007252454005713790940731036713220451282519946034912005630277579343009544081366104699031260192 true .nil .nil) (.node 1181327939540619019271645558154300053853558858200716777927473198677835788193552081901656097317448186858523 true .nil (.node 509540567518372868 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 42312747132841149731117550950991007252454005713790940731036713220451282519946034912005630277579343009544081366104699031260192 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil)) .nil) (.node 42664141769302985847765447750611977 false (.node 105957740910714579668260825319771268118852258804337460132187152 true .nil (.node 48178653871107 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 5691875995095523564100435538908225741083491192839393194195169509136766260788333589 true .nil (.node 11265 true (.node 1532682635914218230701829056208889189821317123498050574 false (.node 137033898206828032457874999258554140910928229388 false (.node 7014638926843136236036439672195754537367583145474434370326798226118298207223134810720501701004689503281728177033399856782752978966237363361575603238 true .nil (.node 78500461721098553719814 false (.node 17799274329159068218763142113652027322612361771002239020111798208800990950980556303287690015652889 true .nil (.node 212717545989123 true .nil .nil)) .nil)) (.node 19513662513808122746264069420917951345722379 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 345562272411423420920050807487842268428579172226448556924218184168075281467341756195855889195224763676693878890466342805243710016579732019847086825042703343197097002 true .nil (.node 403113221178480825320368487610718942823264297819917255770997596206637496198752557102853579554484046857843788037134297069145630017102230162469255424200409108602424362 true .nil .nil))) (.node 7303976839690799306826248093772481567729156966743443491380077415642215744315959017391424002088613881482871135249151566962438905136404237347 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 8050466949785512784711193795876497846693264267308143050267437528812306905159229828746568918175351494107009433745271961392769538505448421392495934832494325991211952667014454366336908575797327357620737233586172730828100075484984369273606419363482432760344024899844234177090437630833675920643146 true .nil (.node 23286176861572202436258255960359681723786646895173443631693451618204561287127275468106188113777654116613191326048946754415511540679581953656361403704947046468938926685314678749183479355284277958671329616442094007281262161735868422071645631811514483775365783065842380949023017568127388635150996267701222891530023447049297 true .nil .nil))) .nil) (.node 9413421081429218831300159428737972820199409520360337864625181287750279666959816113697768308456813415305508127966440779180920274513868431849783346135414686635055736557254530714803313974110685620587183508764472592608855890824099727295021523320962944917385983179843805458139014140999 true .nil (.node 26773732138186239311255222692001896779595947994879676438392387361766639863839958507338902471784779294815891065112293957998940539278319176876663483481563634909293357815900469217064667745727950793449172954221221015454156498562720054994044350231483773351279200399712551196739546020530754783535921471677410587726 true .nil (.node 1799700089266127958993704102551857916847502142421751977556846980545804526519811621014615703580718916035985570473243892864144494406087635191550877299034097626527225634936474622334946202519190446802325758008397107774571530957541274552517911702056113977491504420420111499265394732991017995536323733636503624730338657360 false (.node 5149279123555687378532252805443994229776484687796818425475263776984327841620859654731807523971024440570673614030538601253477159326265727097196546600527201320 false (.node 67111938 true .nil (.node 168902020111923102718364971073182410359528421777139499176094841875084950330451857793346017022649507684444131331874155004408765959550369194993842107681048009264036129830575193409152949571407419265316792514689951071695186310659718345165326064786231679275107016030152691948164979197442449035303712355617223431779285435473 true .nil .nil)) (.node 19513662513808122746264069420917952723153931 true (.node 1025 false (.node 37783544111994295563270 true (.node 42312747132841149731129029642794668499033112605478854007962086657027182404998773866565303245459717783140855447132270093143072 true .nil .nil) (.node 1706372994881693178565290079444309600340385114596508404676179640860084324492173500151140839254405185960912774039449356907393991828166978043215342827475891444424054254657844348846955965549360045145937698591068499785490446498988287066968794811665470944252346096339795921282688948534489502895901339584883905915219393352157976242749105800793524272803465167965993248072629911031803483303038042099993797533914966211909740958199825020096872780885248644885365179563355221910076478137224543141429518672008937373912313815499819281731050813939279487651503192131544898575005165081389249262365468991236985159261721152856633740251386368783591682606599790870359171492007551397627329213295306684789597317141588237870581978613045283767306677873627396835044801166803211756455135353675440529072799085250337438518428323701877399782996971568084477372380449971588624405734289577879837407346401490671331994607682609313006165570550610992387329094070703500968188768793285824373536138995566473884472034270399822563586274741116477057733766210356973353627863216217283795021344622166268201817473280518799766053779176907866569726377320562794074510446481286132953416805612690558245 true .nil (.node 5017683156376317955538452176425846452252575888357669686647482264974136595944725320196205898079387626023626250968134553728129364916667938446453794893448926751277788627584829181697575174007554650896866280027489235068027592442879511174655831965891011739709270134685597932504544110309664130211780627813006926882695100641091370373251598111558642884299051035279743288874197214317781907728309390807531983083428218985280897550524617489855059576426540736237819492283006935456311689499514844838920593685275497996706069769306042354676325033572687002499889838477751716497348727055226617289181121258093408393664863161176315810463084611311527931922745278384948036014416104449920027207073733637351166239816965350251064278830419188618958176008435173919524193697583043602603130692625743995746846592317972435160417932832127367882828778298306887442002487240178551091267263727292014397110478462705061099438968528846531162801142580023587407315162742669982015692993973503941745847439467020091820977544325240797799828983121770531298926119532331769902892406908565336228198896703335058625907713649960304954209463595604674464338273622115973056579744424539160020018982840967630280142949772408568712017196 true .nil .nil))) (.node 17774203886751536516111380604538520139141862016567836150232138532959055246024233929789516007080985 false (.node 67111938 true .nil (.node 2516836227654264907812550232904887353770858373897366213442308334634973858750639226933509365061663205689849426327260658210646598928427237197665007526890158791304173019983994862573637806943169523258757479707746968741643224815424060004432887804303045262025401235076080142679288673362768427063580041462438155146319 false (.node 67002356591298308851125677373667124684344843835012409136360342545629896371604279759544829757274389428725947783669141723402925334423336800244471756400866695358776277469728291846946702648257480467655478000690079816919366981312158077720334892698967283942740305456724693428202069267181016759401920120030268212462276049180394978416495959376774998267158342823878784288713681171496162780143117897077928136943828544948487013067734468089875567 true .nil (.node 32107867138 true .nil .nil)) .nil)) .nil)) .nil)) (.node 6157516816374160612983407513750146620258470430520417160444516533956213637172145044898541275554635289634934060309871318118234512254726373336893599072059889238919860090765921405848186280230308066983895322410824699950914578098885149851639436881668243554939043701038140039398539223157927528990913018094840653897221771857235944515928616869848585637812649130665508903057574350156707346026671867412505746634520689945408727783878892644732014 true .nil (.node 6944816686063706637239389922932956493600111499688424472132062027492924005826177030508930310978664456550118890114663383524593670415493117494648713417713191015051026485873237108833726222662141254080512674962034091230034126298565240311154162634487708484188720067783296806440133769057538937140095401071897905343953688538556184591046587048086936976861503673089447256010476574301987858350399513064570873887116561143225372603100101059367103609643279457995620924527016986597292368795817716754629228070429469021231210449463168457861 false (.node 949494719992166118604914557022621138751175757917576135795739733959081402039882404589861862340062318393143424409582782961701733437998690155051691118798959668247484723555851529341401080445506492993596904897213732053579622538652702506892075755162563257460030853127443597531263110283703611936504086299824960246208015373854567879274620984368332703967409367604606793473554767259233753216336782358478671573337023753063523922133126253 true .nil (.node 30513804290 true .nil .nil)) .nil)))))) (.node 2863482370039915387820253825030266961910795 false (.node 7111551265059734513001069021184538138347158150328252014198361851694098 true .nil (.node 44467130924035 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 381975332059730157872012258561894183382897811283728863306820786123741171187114803520867351 true .nil (.node 11265 true (.node 187095048329372342615000315715567723760208885300237 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 187095048329372343482029058580006202578001314448397 false (.node 41415954426169310573231990332001462698773348821921703749363365736678418 false (.node 17799274329159068218763142113652027322612361771002239020111798208800990950980556303287964927118361 true .nil (.node 212855018501123 true .nil .nil)) (.node 48313488277890559767012453442219932723103334967159298323779486748773394 true .nil .nil)) (.node 25706687157964466279767554068718621585061043232312509313966391924628121823036983345173637264047777087856075140500509 true .nil .nil)) .nil) (.node 42279420165702715755218183385494510282640245894766590596739943661048802338549641703860164289513520106522 true .nil .nil)) (.node 42410611636261382625451382868542473 false (.node 1122581694110335241894911993926075522342324057324557 false (.node 1198128904691814288438438846435696459771012589099806826199879127566979312203182735943664654946674740823067 false (.node 67111938 true .nil (.node 253879061920009378109477138910052314119490126899927639670731591958145938646389445899395195326245208515490119499606738291657760 true .nil .nil)) (.node 22040046594 true (.node 68786588675 true .nil .nil) .nil)) (.node 19513662513808122746264069420917951347999755 true (.node 309522793365457063020344327 true (.node 630509065580981220768653615578875053710550154951079796717117923802901543974072261333549473845650896572233458848367646 false (.node 67111938 true .nil (.node 253879061920009378109477138910052314119490126899927639670731591958145938646389445899395195326245208515490119499606738291657760 true .nil .nil)) .nil) (.node 17603158049890682388419591756974161473714692267786216406933563927975830259823085097993256111703065 false (.node 67111938 true .nil (.node 253879061920009378109477138910052314119490126899927639670731591958145938646389445899395195326245208515490119499606738291657760 true .nil .nil)) (.node 1480208557457816580 true .nil .nil))) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 50700006089105089491556503324908622123668816026729485 true (.node 309522793365457063020344327 true (.node 842601189939026222370948814519196044319697949494527460424500669457 true (.node 309522793365457063020344327 true (.node 12555736153409275745911502085687980105413309225487695332367 true (.node 309522793365457063020344327 true (.node 187095048329372342615000315715567723760208885300237 true (.node 309522793365457063020344327 true (.node 1532682635914218230701829056208889189821317123498050574 false (.node 41415954426169310573231990332001462698773348821921703749363365735584786 false (.node 265229855912313881796049209142506529727762367889318451585051390659823878869124595868349463 false (.node 494033358105694297874888757172835884713549267887893793045038739678504128037902015956604576468794053471796972752303964160441196454738707679474055037319172634020884194347 false (.node 508460663407244521866649777577490624187506890426770991764915866957746880391651197701645186060017691357494470274143497791381806510837576826758544867267336905362245318323470570593883051713748685071583101286928781449341094996788040890063278519146448475087965250 true .nil (.node 246395106755587 true .nil .nil)) (.node 21435984898 true (.node 1025 false (.node 67111938 true .nil (.node 4413140138956527391630534111585680183011389521673229225973881172323805389797869524157846593588708200998307169510099998 true .nil .nil)) .nil) .nil)) (.node 125843475526659 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 48313488277890559767012453442219932723103334967159298323779486748773394 true .nil .nil)) .nil) (.node 9769046309139995428697849793424838520101534264778952211061856168882531422268585586900923206546848350386395547301686875914929474778958179830541155553210899522730840277631029697210768728900556986256435 true .nil .nil)) .nil) .nil) .nil) .nil) .nil) .nil) .nil)))) .nil)
def atlas44Trie_5 : WordTrie := (.node 10143371272461672851443239880712 false (.node 50700006089105089491556503324908622123668816026729485 false (.node 1025 false (.node 309522793365457269254260743 false (.node 102856590568728787604593049832585768537186290134570390012849168 false (.node 15543248507008348236129198598782792971117745874232456250634296686673519874042898138134 false (.node 38483219334776685841029611829265846296093824359189374085036612038102133174535399185351017865402002045941525251101 false (.node 75335182238940088742732751292353828282599986535326834826255 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050563148810 true (.node 309522793365457063020344327 true (.node 42312747132841149731125670025681451707031087938742173105533095273636234914850488960075651460330870528358910734920747466099744 true .nil .nil) (.node 480413823159678178892568867918541427350984267454687719266223244237352010372116 true .nil .nil)) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502864170037157705688154494012502404593003448166450265106 true .nil (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil .nil)) .nil) (.node 1366086367706862223125340483226467294865080752016843899525434347411610149853910967317 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) (.node 19513662513808122746264069420917951346932747 true (.node 309522793365457063020344327 true (.node 42312747132841149731117550950991007252454005713790940731036713220451282519946034912005630277579343009544081366104699031260192 true .nil .nil) (.node 1181327939540619019271645558154300053853558858200716777927473198677835788193552081901656097317448186858523 true .nil (.node 773040871500336132 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 42312747132841149731117550950991007252454005713790940731036713220451282519946034912005630277579343009544081366104699031260192 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 42664141769302985847765447750763529 false (.node 105957740910714579668260825319771268118852258804337460132187152 true .nil (.node 62337232045059 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 5691875995095523564100435538908225741083491192839393194195169509136766260788333589 true .nil (.node 11265 true (.node 1532682635914218230701829056208889189821317123498050574 false (.node 7008835552400419351658798454699313002717284678533159480606752381171815592776392464715479508674567313938762913768523696341593650869619094712839132995943658234964992438065046592274843564290407926834 true .nil (.node 19513662513808122746264069420917951345722379 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 345562272411423420920050807487842268428579172226448556924218184168075281467341756195855889195224763676693878890466342805243710016579732019847086825042703343197097002 true .nil (.node 403113221178480825320368487610718942823264297819917255770997596206637496198752557102853579554484046857843788037134297069145630017102230162469255424200409108602424362 true .nil .nil))) (.node 7303976839690799306826248093772481567729156966743443491380077415642215744315959017391424002088613881482871135249151566962438905136404237347 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 2863482370039915387820253825030266961986571 false (.node 7111551265059734513001069021184538138347158150328252014198361851694098 true .nil (.node 51752637182979 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 381975332059730157872012258561894183382897811283728863306820786123741171187114803520867351 true .nil (.node 11265 true (.node 187095048329372342615000315715567723760208885300237 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 5165130265239398184472433055923173759277627984489346561847395157428085593534130074516218726821026252484757466842618924063 true .nil (.node 25706687157964466279767554068718621585061043232312509313966391924628121823036983345173637264047777087856075140500509 true .nil .nil)) .nil) (.node 42279420165702715755218183385494510282640245894766590596739943661048802338549641703860164289513520106522 true .nil .nil)) (.node 42410611636261382625451382868542473 false (.node 1122581694110335241894911993926075522342324058813453 false (.node 1198128904691814288438438846435696459771012589099806826199879127566979312203182735943664654946674740823067 false (.node 67111938 true .nil (.node 253879061920009378109477138910052314119490126899927639670731591958145938646389445899395195326245208515490119499606738291657760 true .nil .nil)) (.node 36705530882 true .nil .nil)) (.node 19513662513808122746264069420917951349488651 true (.node 309522793365457063020344327 true (.node 42312747132841149731117550950991007252454005713790940731036713220451282519946034912005630277579343009544081366104699031260192 true .nil .nil) (.node 1181327939540619019271645558154300053853558858200716777927473198677835788193552081901656097317448186858523 true .nil .nil)) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 716050539963602529147637017997055319879768238452610030548419473153674195123237436231633192562864896898557163928933673770852868702150749587739255135158078188858528368259709578365364282607327561645106 true .nil (.node 2050496084286824030465089984831091667234696608548526193687673442937727948164175926518307446642201882824929314967586702080112693299789237412217248975403644032049185448328707888578909773739377966207043117455364022444210673169465 true .nil (.node 3614948821444810955539160331060118146780291542899041629205829941767489821314125004057480872422632848260148223775824583249193192919350055970662069013084589409851763315719322359812664810504638199249847896553595948750688266969815259411597248534997649991535006796818119512708113810878542464067276620656056672021693323425478261883299048535354235640395107499719835832414436843853543269927766815334433215551716040530692727569369216208389154338674528940174433144011737533229895316619210511115546153378942 true .nil (.node 10538982680292769050724069715952080779504723044234560048124345270918639592622447829696459552196701169461933958506124946066010569791743710842774271209001595619575887695484240143308288680754142904409189969297029459219917229659852590872325628145088976535435691162679106904013834956181420122902472828404429301268299146622405799971330071791552665384898225887110124441256155189146830639001454908778332229224823675738163115092777897467159156407690677114064552550815176256796993263454720703188849351329841590932358847677165127873669 true .nil .nil))))) (.node 892386527127563125095702621962678545876802627691266830254242616073705484932502351985909436321510694230512866087309861148450894349310284867771668057025583494363958154374653006586128890927 true .nil (.node 2467188684075949432822557951998353444548183652383598616038867287664134760878021688994308097697966062187646420102784423182799629941429645849113760100005206704679459822707504395155140881796779939168999884990994986038 true .nil (.node 165923231606830383345284816338051608017034517413815642544925988763259134074230827928257553142635921293587668319951911376265212917097964867724793166215936684299525882346977363748940187346424081795309873968731040498822677560 false (.node 1122581694110335241894911993926075522342324073088013 false (.node 2032636115327638919858974205499512705143562396628435192259902440582184596560854624924207146781140980609146870035774442874219603077311805430119514353693767197888451730518266609083289584730319878231380023365702504827384242262935578193176937124748607817241304898464116891611903834053189695052756948135166649573626650274355279550099242427593971400794734545547709063899630065291127304902605712058288273119944259390151276923981529034581066217422899070750081691187338618392062427413097636993285736763889894833625563680390546675218560156518244165103512823155187472754323990747642264401624841316066197366546179272982426331934480555960555068571103489706240290534976511896211004075358880699173437981908468515412083493056111663339410121545251070984166487151739081545038598239390027260049307736611646181576124315728391243293800973839649819217451052410410951072502782425775987156380704519403684632828009776431942767002706079258564631910019251882306727111266076651280678286491500568641035943122475782058156642855816519460600689010271284414944147518248139451846058273012477669040915668016995076676691790681659820548534244945548500347386067140791779955093009665763049638936542855466752656912347658050348361175664060977846195476335836284404877526703999590403056333402654588888609748585946853232163849979495827553467840833911283468955457638641479891308300955191031155706414194303986085267864216542916611312564052875294381142137697206795215655582954792997052980535884007436929268329083880863484642156028141711463800156725236365360661494892704908647191020666404841325065664087672019708978039943987564989872644841049967066288097867787829438578473044355255336308339371902269940449891917176736212717455742594422888395521499620296847862768347878071240012587703595246148017320334787026381336369208920078798491461125107625792376269 true .nil (.node 1198268888738200401201598686578231987538395191943384042498088785090948712926967793225371935041456600777755 false (.node 67111938 true .nil (.node 301645123984427077956237490889235452185053779463556329059043725260790392378129031302211360501527316627662527754412150674350065165384115006117342509474634238932988212777445035797421443276618017024072851760201269673015 false (.node 4335422400613376286020662734733283238330242098006603583402394917224897301901702369065489239385211638428760087188290905948011085092201507313956607514960384059787292777721169251454853884901883645808517941249158444176200311078975198427351575092937030711133845945609855827286308654104010071858934702230849206597500463837009385840781359870869240283047668826 true .nil (.node 19472757762 true (.node 68786588675 true .nil .nil) .nil)) .nil)) .nil)) (.node 19513662513808122746264069420917952722717707 true (.node 1025 false (.node 37783544111994295563270 true (.node 42312747132841149731129029642794668499033112605478854007962086657027182404998773866565303245459717783140855447132270093143072 true .nil .nil) (.node 56864905961820996520728376218111168314176141553777534220352369324626827087847568517624256363998432555735756767619969684235846045273446918269050686602562882068820116967342169082543751703246867598182668462120189811728324227521535011162407229403930725317206951181329453024855790275738610711811705284407604550623868732185886405891363017971101103365185429360478610189328455950630091995169468296217401274531660010166247331653411623252892133975339970257943503549519606870284090244543260864194923763409095034765545443509870124054821683568139432289325345510867957186880186544079586388775894020057934645784113671104582374099796640575666818426207092627720931832618821887808201556569613262062571582442384003830857411853545536398509176984492005720425544637679320523793601 true .nil (.node 165802665365213339617180875337327450650583553984385594322222100872899533942935117839125285734360648795908968476897783318118989815763704058886770417456147543342450224734351703663615875848332595744410443639049540579326535166821303252011284993461470814920522990285110781493932370783355245130363187362440897549962630134326420372646663016453818918951868182051642342911969451851081623553407930230863097952792267797690588462743617102508418640454686422043005151299713354751628425095286887039215422610890928278081931260685362764876347196244317258887649258809447053940213617071692168300782203186817798898591106084920762767398345346209325369684719386476385290085899988322782364654818006354062027478688895875948473052006750961505820292117414621045542668563369094639696522040133426163847885232288968 true .nil (.node 87269089027478368011330055921065659699569766622712552209617480186235684701062442331512165470511737339713635885972383634925636143748055100860664879650259292990198491346142186473916318651773112569153299747932120088913488595616441962426616266479908231261806186028070536049838629791726325898541017520313843695738563420343143202506658841976029774042973582203165437113195003142846626333010651210243976530152957701267162202339246281014192619790069595557379670605227396573179394321504687878046033554294161891705042030703446963833103426231456188962927491011118355115851789310725967978248028849757724850568377674543041221613923760067775275715625231250020170113765814809269986093107353203313275028411863765074895871887890055126196621409126740959816000541353472062916320295231944469696035578997700858910585633132436254924418749469347461543573181387062461333698561234655571154022329779327766367149081400940190804189062917682121544393944847907676324283798030092561309721236262386434497368573492590346249632681470643941126793450196036846632965901344106014393483576264735903839401139898676218514523188723209081410359694348772064034380499003891558165594621398109860264986671505184751321090542699129822196647099350671949827380 true .nil .nil)))) (.node 17774203886751536516111380604538520139141862016567836150232138532959055246024233929789516007080985 false (.node 67111938 true .nil (.node 301645123984427077956237490889235452185053779463556329059043725260790392378129031302211360501527316627662527754412150674350065165384115006117342509474634238932988212777445035797421443276618017024072851760200414428215 false (.node 7840688505887182476137374611600257234007794406351021711798085007132544097113890257005914825455771617157543410266019262520823660118899447415044544685350371081781083326402595335197811606772122352437647757509338732023003756740801084157878437426947603492977808509906293554432482222142878040729438765823041454486666007431217360053880124256291927 true .nil (.node 23080401922 true (.node 68786588675 true .nil .nil) .nil)) .nil)) .nil)) .nil)) (.node 548378805297159736723112588722835043206196126464680730052913749765446028388786125094295646426548676674945521930611403845765890301185215131174131752690908905688879116659975099145562747722330730322029431782134895333040680855644250200558208354817874359741419114922672449283117440344079956695348043194218265053741470586864334705135956164349014 true .nil (.node 604773274555118299479013469579215160414709430800568358287974062076082488908832842670505447660728394309396552138647883581018415156226290534028876593020687442258706493030541247246630915513355554886947322775245656805762257846760324992826515769033443814549325852345762772226686207279956342749557501090824063749855063514602214018691063328689968874491480387368069044383391647378257437006316625822105027142046918435988653911999235896429 false (.node 494033358105694297874888757172835884713549267887893793045038739678504128037902015956604576468794053471796972752303964160441196454738707679474055037319172634020884243499 false (.node 508460663407244521866649777577490624187506890426770991764915866957746880391651197701645186060017691357494470274143497791381806510837576826758544867267336905362245318323470570593883051713748685071583101286928781449341094996788040890063278519146448475087965250 true .nil (.node 250244001516547 true .nil .nil)) (.node 21754801154 true (.node 1025 false (.node 67111938 true .nil (.node 4413140138956527391630534111585680183011389521673229225973881172323805389797869524157846593588708200998307169510099998 true .nil .nil)) .nil) .nil)) (.node 14812316996458056721710657910672604767697251592740993603365049590035933177335609417708404924289205425096616731503238394435360580383839569729629341921261697878170387592521053698414183330023588041160883985312959167587196918688399191331965429988573109523827804639863686377932943862546624809949738287215144875467662544883763291802569549714386196157887662478247840854407701425185298820563065223780323438041864428957402347186500101739909625728192257731098591098398608116341372756168227060662290864957468299128044762281089797383301 true .nil .nil))))))) (.node 192781619940655332129456424763198076018159061181453 false (.node 7129243832904086989603362837315695128963946421564758502950935617078290 false (.node 67111938 true .nil (.node 824742774787 false (.node 716050539963602529147637017997055319879768238452610030548419473153674195123237436231633192562864896898557163928933673770852868702150749587739255135158078188858528368259709578365364282607327561645106 true .nil (.node 2050496084286824030465089984831091667234696608548526193687673442937727948164175926518307446642201882824929314967586702080112693299789237412217248975403644032049185448328707888578909773739377966207043117455364022444210673169465 true .nil .nil)) .nil)) (.node 46254139362307 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 381975332059730157872029951129738535859500105099860020297437574394977677675867377286251543 false (.node 67111938 true .nil (.node 824742774787 false (.node 716050539963602529147637017997055319879768238452610030548419473153674195123237436231633192562864896898557163928933673770852868702150749587739255135158078188858528368259709578365364282607327561645106 true .nil (.node 2050496084286824030465089984831091667234696608548526193687673442937727948164175926518307446642201882824929314967586702080112693299789237412217248975403644032049185448328707888578909773739377966207043117455364022444210673169465 true .nil .nil)) .nil)) (.node 11265 true (.node 12555736153409275745911502085687980105413309225487695332367 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 22838751016769084928657127883497244249519799308 true (.node 309522793365457063020344327 true (.node 42312747132841149731107052147153269722777177337698487380779370292719398724717460262886625686868599256498322327068337550396448 true .nil .nil) (.node 42410611636261382625451382868542473 false (.node 1122581694110335241894911993926075522342324058817549 false (.node 80405069719431926996071964917770038464054354984186818725719325188331065553456930593591302990423322434128706538525 true .nil (.node 36755868674 true .nil .nil)) (.node 19513662513808122746264069420917951349492747 true (.node 309522793365457063020344327 true (.node 42312747132841149731117550950991007252454005713790940731036713220451282519946034912005630277579343009544081366104699031260192 true .nil .nil) (.node 1181327939540619019271645558154300053853558858200716777927473198677835788193552081901656097317448186858523 true .nil .nil)) .nil)) .nil)) (.node 122011683562365876035357295827342635719255222554799932168459091282674725738831412724667023745401754166301499333047918039409407036449 true .nil .nil)) .nil) (.node 199235707718443641227392601659826658312185204281656333670544334909480604814430888028128167001608678857519338297193663518 true .nil .nil)) (.node 42664141769302985847765447752209417 false (.node 1578893377046504313770842929479051651341501754586956814 false (.node 67111938 true .nil (.node 1143369648666364372872286193365652489254611670577287583462760455748516788063166042974370059246002295199840503526242448411786318445407058791460 true .nil .nil)) (.node 180826993693699 true (.node 68786588675 true .nil .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 3816708527968446262809867866878237480185780673225081290877967 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502864170037157705688154494012502404593003448166450265106 true (.node 309522793365457063020344327 true (.node 842601189939026222370948814519196044319697949494527460424500669457 true (.node 309522793365457063020344327 true (.node 12555736153409275745911502085687980105413309225487695332367 true (.node 309522793365457063020344327 true (.node 187095048329372342615000315715567723760208885300237 true (.node 309522793365457063020344327 true (.node 1532682635914218230701829056208889189821317123498050574 false (.node 41415954426169310573231990332001462698773348821921703749363365736686610 false (.node 17799274329159068218763142113652027322612361771002239020111798208800990950980556303289202062271513 true .nil (.node 213542364285955 true .nil .nil)) (.node 48313488277890559767012453442219932723103334967159298323779486748773394 true .nil .nil)) .nil) (.node 42410611636261382625451382868542473 false (.node 1122581694110335241894911993926075522342324057332749 false (.node 80405069719431926996071964917770038464054354984186818725719325188331065553456930593591302990423322434128706538525 true .nil (.node 22107165698 true (.node 68786588675 true .nil .nil) .nil)) (.node 19513662513808122746264069420917951348007947 true (.node 309522793365457063020344327 true (.node 42312747132841149731117550950991007252454005713790940731036713220451282519946034912005630277579343009544081366104699031260192 true .nil .nil) (.node 1181327939540619019271645558154300053853558858200716777927473198677835788193552081901656097317448186858523 true .nil (.node 1484712844430971908 true .nil .nil))) .nil)) .nil)) .nil) (.node 42664141769302985847765447751334921 false (.node 105957740910714579668260825319771268118852258804337460132187152 true .nil (.node 110722908613635 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 5691875995095523564100435538908225741083491192839393194195169509136766260788333589 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) (.node 2863482370039915387820253825030266962324491 false (.node 7111551265059734513001069021184538138347158150328252014198361851694098 true .nil (.node 81581571650563 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 381975332059730157872012258561894183382897811283728863306820786123741171187114803520867351 true .nil (.node 11265 true (.node 187095048329372342615000315715567723760208885300237 true (.node 1025 false (.node 37783544111994295563270 true (.node 656138786300276133676232195671016442466336871559759656001139086392559670166992353127801897342206427340762122985409566 true .nil .nil) (.node 42279420165702715755218183385494510282640245894766590596739943661048802338549641703860164289513520106522 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) (.node 192781619940655332129456424763198076018159061357581 false (.node 478435454805199098829461490592073109475103941308076045567377936999261900114964 true .nil (.node 62612143510531 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 25633930610551271041332587394292269758554315661132212521177977728562439254185619904339742392585241 true .nil (.node 11265 true (.node 12555736153409275745911502085687980105413309225487695332367 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 22838751016769084928657127883497244249519799308 true (.node 309522793365457063020344327 true .nil .nil) (.node 122011683562365876035357295827342635719255222554799932168459091282674725738831412724667023745401754166301499333047918039409407036449 true .nil .nil)) .nil) (.node 199235707718443641227392601659826658312185204281656333670544334909480604814430888028128167001608678857519338297193663518 true .nil .nil)) (.node 17551009928896521511465217226122875575777192923526536667971967337748565036794142515907696357542937 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil (.node 2773634595927732947845668871336459310697472790378051259741074615776570022526232867708147216511373476032662493844505916093471 true .nil .nil))) .nil) (.node 1366086367706862223125340483226467294865080752016843899525434347411610149853910967317 true .nil (.node 3626514452020989584131588257847734507099972631621063319423690577125242434784365294886211260506299264056552338460 true .nil (.node 37809074743959140698114450069071930576661530789816905830194482301553213983022121241758092674545697396737690868513630898948981836743184119948180691195804039129590489225675881837817266529824347881972809384512082721016132983622400975736919206655013639515832511943802249733249975823675008430509499226376873790030823203884014327605009202558121949157036080064690025793131877352839707718160327241041035413054799398756607614128538336593817205854346747851207513366019080678910926991881354452897559511846247650104986498007152687127299209335958621810893025760825471674815308529982667838182619081329075664067907389449571090167705335821135569607318083315387367135287225768456775261106612707282609957498080857483631071425534570841976299604607681462700434652653936502806536076137714129251379070367339072423591456647547469505800167320600095591038506929185362681872808642704224293904683918477101901208762992552619417936882638371135093736868302160204251644658624606929479101413249336430473577428856621711282738834103997234757791437349358308667793585456903225132935448246169065672254775222400043292964704646536404919281328408102734275238188423368811861189085149795813476704868360962321758277342430695981376755711080620994594346303593825064493061963154468341681663284117840689971275157025982694345463041352 true .nil .nil)))) .nil) .nil)) .nil)
def atlas44Trie_6 : WordTrie := (.node 10143371272461672851443239880712 false (.node 3816708527968446262809867866878237480185780673225081290877967 false (.node 1025 false (.node 244001697253853426814299779141502845565960373567507484985280182012847337071316795270643588495387685106044027680004768798 false (.node 1122581694110335241894911993926075522342324072799245 false (.node 1025 false (.node 10458753937178861234030276339881100422713740427166899634949945500941162197062430727448962347255516712106344079329159914122584345203146297475179891641948180738378755724695834408698766286702916190852935630805872153936382455643240470829950472119518201785922335724923164076843020749317970042063536330157747000829290370586062054517188637499181356091968553590019257699444989432666824033761243289805561591965143939255112668909779871571692486677322324964656801029273725043944320040640882928873009418321742996075754514047841809979880399737346837844100385619357217437043020920502388568738973606610711232160193585432077272564397925972983989070000458302178490365770215382475684355962120962716837674705736178704826452698591611879004763109833886712828309891847676534037790951282511865386140620368944396617215703241984747330167907011757369062895447765892076340628384909626087622572962896477507113512002635060972239674265669106386467269160652474528949504094204063627819086499166126241029007710516594248791258228387320542419416446376942140530001382916451634238565703783660828737566846339472534630297156664817178152724609940225297675944415946240170598033080433244426245188843414544678486863550326691883984698792036683250087524039465292013217012444270103539602410934378888161401395569178149196184636743 true .nil (.node 90910871993693599320057444511078542493089433889794514497331457165729884103686254634910143492447803018363784276685921781281285294241391198589310489159461074748522524281867382725070648384371217104364844921488995645997064683351286412317383128703332343509457279835999600661083317687344394207945593237334523893674736817060513546588880859998677661134492068068218679222383307124978825756010144775783463491782641620892328805378193775374742082451716341825738951251702437000115865599718852702022817003530308236859009663617151918429856142646624750622584503995827913790323335452311113290747041994164902433329763888864210645159583895741340980238055526579242762942560831674361410554684293855596614809137852896354135849763744166046877481579691824911776262850176405936803877213119831595253985627931200333114162607483636097555945907648854842989387694273745823471343034925583878613618170684533126615724756190178900890315375765022431692357028042289992909034409466667741255739805510174079104946385766251596800999273749746489035843441211664347659603598350841687477491463767420493929547042942086515974996916944338265318419672469294664616761110962729828143773212628508195134464976854114600124929331270181774573869662300113053719513500904757444766856576682130408699086822888107959133111368665520698638101667689252391326216426535519815065882400353209866077732909709824540340537471120061543821716023138550271998214604052526569198446702422093097036942700 true .nil (.node 331504623691722453707577673712615302927029362141157819993456595301325416544666967558953498274367582631022372586872882341754820622288832757248911956384213339828588261342510763329263696724098908672615929866408934331066392929725040738935248582354216746288398153140776025842135090301907136206329105566046012379843213423486756820574622736221705473023585857959249214674205580640019294175301980451263432377997734629504612989337049667404178518805950899242548227446581108546782415832657424344409550271555896445239983177017871215405241302305805549263711610048487507447922312810438204066897351874869342685208394501750413091387274278173051751426001063896135556169757167217729408294676833796553327994696229744089012726382086816159854548636703096218992732968621647177358428192391497751966975975358085068817183218301084370464781045459584075786795776454624474994600392616045665397652756998220121464489151866349975396866563743862689022516545002869035327769092467817014982698933089955883352428705777387138224846713538895753373645689892539436388350602420263582283045045743788980063605740864764470165316768078115072568641369237949865566418450737713660084192058586006970545350408045890353318121089430159133065547613669931462658927871319218094366210199018942123715777137064644419655704455888143780547234236340193572567076548665554989542416013035403219313611348116971512959213924956760611328521182054679345043727684931144099742636625978996025150497077085833560152071525468542013270392655876014824212583388147128434549612237597385847241307763394274425983914822893859213069191223763912700098465271572340425888699457972540315393067981239480710863793531668078082600789475849409851141266760108845217570519994953558137355852925417957136696206078269984184 true .nil (.node 1389653275126452338202832686429049368607664438200037008391785125869413082633136996023506132604119881477125425561044145399443908802472244608496166487020476807529648536218597067936232534971161154242936558961278127734850894959845773760017190136939572394068654991449347406604448402654176274071211811374628570876622430604824374879709698190048316181941961053230819893114833625591227739319474026830813618659616673068269719799559210752632846736204466737772882439980215560502743182923497437806854275389773071165292510802084764773289070430125129000577495288693335266475030284551313 true .nil .nil)))) (.node 1198268888738200401201598686578231987538395191943384042498088785090948712926967793225371935041456600777755 false (.node 67111938 true .nil (.node 538713395868716722611149184258205079033462146389910588575380155347430807226546644464068720261551522132689935563805 false (.node 7599376873842226705214848023687860990976201796469206776954519832602519299020909756922359285228140514768880887358913239510078140531423647347623007690731148785356986933774601809469165720372257522189786413270482904717311601073410355838783780553184992320 true (.node 68786588675 true .nil .nil) (.node 14220717058 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 56546008661856279049529690060931098194633978712522211252894846607814097939 true .nil .nil) .nil)) .nil) .nil)) .nil)) .nil)) (.node 19513662513808122746264069420917952722428939 true (.node 1025 false (.node 37783544111994295563270 true (.node 42312747132841149731129029642794668499033112605478854007962086657027182404998773866565303245459717783140855447132270093143072 true .nil .nil) (.node 1963187795049151527432792510115740978158566715590489824621228508539785544055754018220697303469823406204102046853538148618231663151055558338878460822765793403783548414940572246988429161924783487843672799275702216182920552517087772139976171815154400893386503946103717534953858940325081646339231904421888554703476140571446031976702262416135953492252423874944371491713513499206775477960286838027455310464655839754896816805983190656086612784478940508743673490148067564032122588989258509096632442987439231792772383992567064851398880842982792929936737406628264355428629046269565322760468274412880231300752793267863218972349743068204484898889387285220312047350505596150275133293649406947345411839157640667685395132056715642306417776879780759994698082230845467339403765443277742907959261159471276169593797248239353043920870703465064557328718502231165101417669642279436999652075487109365763875921783650236823320130350499243022360566494728562595284377246875648230843119316027344788994025168743201621153322867727665675078487137474934932893568615151498308267808073700878608009210426464518415708021487832982608085741229583547705438157295885510312806983873922453573353830874159439196433868665149937620448129828394240925653914514198837940286013919292125408042711425796719913123448808877878351463874453641997453663396878216855469201137891986458390604604920508220091098045787622745481089133936652368690981835778919032209762408093849405850296142194067203541059957114499982429556 true .nil (.node 7466798224610440762978754365551081273683454391320085047197354779972439515942200751136057756160346511271629720453500237704743475758136174376692336614541280305761650438691535157251642581523481167052872900934715998029505005260284375555270076367760586413508825666223920918925856678976345591911309695234044206694141875697715347907484960254268247186665461181727143273178822873737025913813982262342819222645798733664617387972240757989542409811729383542272901482726918999738115895429187221231469048901826225996106959873685190077725224995232269005822060501575180279966030081596505161917698517393790243426442078871509191067473818793455597898200952864019936185711724995614874897773941493943114748927940324704697994338398536605864420602025513988633375220081135747440610778760376206320025380210567622437392237239022411070962108339547839444995061383023897079842704468382446031042726010308647410025852186527073356200174620290719433977229221329402511314789948132730086793246866172621465864642268370974322076082153447709204263003161562936119431571360345875077820519443608002226976091439170828870709685376392120737944044515750640502856666824439942422697707196284583101508648604272267774939531877741602068589622055536081597337888124025101513570965290283801966171553034596970221326330895826429267245756324280766103121115013413248282444895546773299001242806205567958769914339370874359307985871790913980289084993863639495759314560263326448872863503128829692798642188505410499095463888749592409833872934754462507875129545233271127664816567953466373829465720459027202026831064281620108951550999884415949802477122714604438356568990644363627143344894561329646467418687830810881731802158302798429883223833583978698734546691072163142958713130706458530719951968504348581347448502808385587953896030069666443871092440061173690949524892268704322021437475165107330014242650039375775470501002450073123836788351200437104745744463012993380536733119887743837536312438558190 true .nil .nil))) (.node 17774203886751536516111380604538520139141862016567836150232138532959055246024233929789516007080985 false (.node 67111938 true .nil (.node 538713395868716722611149184258205079033462146389910588575380155347430807226546644464068720261551522132689466078237 false (.node 13778672208328001422980935935517273398219105327571331576020993452572329795900301618781236329065044076882233062315493534738761593862604427725942937992304719594893935150938079574465239301414729984489455878625610381093700232539025973293616189 true .nil (.node 16754484226 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) .nil)) .nil)) (.node 755206519109536043918725406764816763170749229298073450247052413970694565787738979090939061737789602774948080687694236992885028131902542803358258202596067161114330503449769889967039524243218217440696081485206861598210490278329759834311740 true .nil (.node 814529529235068818027221219747574320640056909609146256839762334856161008565240871197648487832672732599811602062513632942238559237485550818318922112392236628550909062924878102953474510083644517438735840042357698038752860899745095895585861163896636675572738640933999848350429120530896007574988226711385138855183629558972881087571 false (.node 494033358105694297874888757172835884713549267887893793045038739678504128037902015956604576468794053471796972752303964160441196454738707679474055037319172634020883348523 false (.node 7576654306162067083517458700798312189988894617956444498373804494108958250159788097465711624324585368595934961350910332670536734325253618162252677489330424448285182093433597245721266444232295231097684819801580629487948045086682452113379217969573266496 false (.node 67111938 true .nil (.node 1309539723781047431474341953887800897278675217085453 false (.node 3264659490723815923224897182249416654160504784959511304788091917242993699421005579516639957964330694167767488322297788027004275463816093242488525889686744049175819689815279649557668584863811768600372405623048927661039801990497947143339424922165690013906846037710273063379159354848818949548062025014075096513466518399129882995349478943200089907551194900047665588899409487901915551765795334160468339068007 true .nil (.node 36420277250 true .nil .nil)) .nil)) (.node 178490246233091 true (.node 68786588675 true .nil .nil) .nil)) (.node 15563113474 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213340109133652401603143265561747538502101764802404513808815712920558050894702214419317787 false (.node 67111938 true .nil (.node 19513662513808122746264069585320366883036171 true .nil .nil)) (.node 11265 true (.node 56546008661856279049529690060931098194633978712522211252894846607814097939 true .nil .nil) .nil)) .nil)) .nil) .nil)) .nil))) (.node 12969537920655310420786409721652984264641805829819037588495 false (.node 479453345061662811548865435387116848662249417554592890903527873314063046935572 false (.node 67111938 true .nil (.node 824742774787 false (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil (.node 2773634595927732947845668871336459310697472790378051259741074615776570022526232867708147216511373476032662493844505916093471 true .nil .nil)) .nil)) (.node 52027548648451 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 25633930610551271041333605284548733471273719605927256260365123204808956099521769840654543539405849 false (.node 67111938 true .nil (.node 824742774787 false (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil (.node 2773634595927732947845668871336459310697472790378051259741074615776570022526232867708147216511373476032662493844505916093471 true .nil .nil)) .nil)) (.node 11265 true (.node 842601189939026222370948814519196044319697949494527460424500669457 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 1532682635914218239923239272647273208598336559626306574 true (.node 309522793365457063020344327 true (.node 187095048329372342615000315715567723760208885300237 true (.node 309522793365457063020344327 true .nil .nil) .nil) (.node 17551009928896521511465217226123718074110541381020120012193436701207116197557346908797730845363225 true .nil .nil)) (.node 590077933738205951236929057357002401935907557611283549974914530765559146331732684167043043841383967297343550385957630575957700445110662193953639461 true .nil .nil)) .nil) (.node 922838061240951915321598341710235437792539038315474758535580365820606650256788169253092522919821768964506470247904399396328935708953634 true .nil (.node 318078540982473368268620489905951172845948910453724519165586808002151861233062110468279800788554462992952428290402024028283394897887738071748601176369188328871297723368634476285710250126753796191035888855116849422960934100792154694715 true .nil .nil))) (.node 2863482370039915387820253825030266964452363 false (.node 105970371738966323629037574249275597011255594347838342401360912 false (.node 67111938 true .nil (.node 5149279123721159679577898473743936364165549126935221564489065502887742820768975999936828114855111546287106699141903836281850566144861635848661092360593083432 true .nil .nil)) (.node 253817900907523 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 1546626900301940231690189015090184 false (.node 137033898206828032457874999258554140910928231436 false (.node 1025 false (.node 1454523851838213996649134892528107211587279826297367291112970286896273466092382048769939924127269827243452495369303611930491525820367872442153434694534944797218046036016530563767795298693364840995082185131059685089031936777850852001347624493889417841042478459137581853537619692758064160771759962875976450051487860142534746386928715628215971457800662304380483580865937222180011365810986669756110708476062341844635290370945185884396132616828449098946011710508917703061443661385169549107338669624446 false (.node 18743729371217664977910054247811138138830969983825363576898615014451675442792944944042323658231246524455225683453314630666916149852800341924080454757333443589735580717243089900615286413373786867909801395553754731692151715033701331466689920164773762877456150658506289489243329607 false (.node 4310958249207628845648373705922283402925503533849794176797736937638329280363191553109396475276746080566521869525808059538127713735966831424857675403816982399161298009309678597685235461069060252142705059658288117830000663715627029207382607436987420138874992424333015467370443404208208663731541893627024725013158167376168184500789759105170898694178866266 false (.node 67111938 true .nil (.node 833754394640044912719144788568405019217945095963175971317810201309185896138045829211282726012741535501664620815828374085635564158397395332883425736644363683411352819410091599549208526821248535757875155871985264933257083787287611384204147616852816057479579834989515069046422028279279381121203481052019864278697419412524378462013263049093873515751960521453914647244009809848054784822535933705954099811529896475192252278780774062710676361364186230475529137901874419479133492301169247636103425508234561939332366121859796547018272099603624198401902433668862266109237124201591240834444507295862027513392510270526712044345391571755252792544254684543665922981273989090956453811592423233558408944299860118870165089973593943167929073241263245964431329683902182252062403558555644842546806394056 true .nil .nil)) (.node 2843649 true (.node 68786588675 true .nil .nil) .nil)) (.node 16620248066 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339995295670462255895955955808305834269991643494768380864776917275787433368064150735899 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 4932026576639371993675043131514745226798462176639429677422848813652403865772188609810367611263815579455887501939960180269365027608621609237425625895587257029321780246786377936137416213755609647938149586513385651689068750614404937256709415169702183825421759956323714120195867305214130451338848673114860406543231352592995545034822040460530889228552035134331181492751010502657242520923217419760731863607946434772925322184711226896973043130220487482024260162308416606221310158624405723958812039434794591058310866957656125911529491192049344519564768099799916264051294543579087165926263218493482644627579784775354121732477379853765798353184128278176828341690481489533141172378820996160318615817685742457533552352023161931865352430433458750311960873108035518272569220262623131502654281556352255153354 false (.node 158937741750834447433659216651995864064826509264415933514567214198879334674293976926620684065624404548396595884031514476352843317208431865100340406643942955832793101736430213926523131426766243180414951901104247475011820649821028854917903214995643320633225972818312520091771308559360256421199796237258856358533887844158284895761563608019333236161774000511447886544474647647 false (.node 36839067161393893778282503380620767790888707854449134545974349018788848189235836130751219984982613202659454239921665314321131122916586593311277956914966687357079781325898471611522889238569294084673875615240638492336914974799161244965674653480990085572703135577113755825005875801962015377260896619134235255322106743606964693317190535859892772048889938634353881706442542841844944446256117038266622091492205034824429476889382845959450471044420209778 true .nil (.node 3945473 true .nil .nil)) (.node 22946165762 true (.node 68786588675 true .nil .nil) .nil)) (.node 3853773297439983067272719473588525570309856892335182102516585137344680602854109529543407332765278253117266435605884988488079275965488054165423207980020576889827919305353524294972286445213059147300418066548592001355506507087926571563305545399338622432136462598095944634853780250496375755142492367030108258200663079435601751555366355879577522552657478445349075774645530530438723678357655766956478889722129348271516535641568937751259547352522493698888545608154539445505907500782013325919878031709945973349664470867970305771337797094962910986282118387119397252387481295563420546581562709902371175950177803218890902635275439435997020056269432100714826769007508622812997960240210699108557814314142893216326791208220605609861682193513248907622290253499131217923675326132261687491793034015622114691265320092849651353871354206936467788741533346995624219055827224037255981649281351592749149487042467171645201443649869422400774696874352450925557086523232605127469680905639464557164471062740051248920192487747127982673294376477558384428987347583498549854083791948537617382943275077788946 true .nil .nil))) (.node 78500461721098551938054 false (.node 265229855912313881796049209142506529727762367889318451585051390659823878869124595867317271 false (.node 494033358105694297874888757172835884713549267887893793045038739678504128037902015956604576468794053471796972752303964160441196454738707679474055037319172634020882701355 false (.node 7576654306162067083517458700798312189988894617956444498373804494108958250159788097465711624324585368595934961350910332670536734325253618162252677489330424448285182093433597245721266444232295231097684819801580629487948045086682452113379217969573266496 false (.node 67111938 true .nil (.node 1309539723781047431474341953887800897278675215981581 false (.node 48647217314300178337468164894721160146005522980682720315278946120187546304181301288554667800133387657519690518413451135560933879968763787187464921022754073875782187131274933361376353872773226627713030660495891089156863123036890434374502672585333734957975835170004860511111607474816127859772175923199580557845033979402927800943694694983960537724959774316067480875542901276080542084065010162599013 false (.node 67111938 true .nil (.node 36152444018331872392237335490094825532965862631228600660865140593509606791576535952995540634686505527795647353239639186463 true .nil .nil)) (.node 25412781058 true (.node 68786588675 true .nil .nil) .nil)) .nil)) (.node 126255842731011 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 26592098540024389153784262012767462230050180062881760251505956599161450387829934761479341837941918157579066025327053805909316139445668749902985745656370323153297213622577003896382157322677218976695106423141531699632282617543220019368008677455488017466042596666873738576978250823 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 11200390146 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213340109133652401603143265561747538502101764802404513808815712920558050894702214419317787 false (.node 67111938 true .nil (.node 19513662513808122746264069585320366881393675 true (.node 309522793365457063020344327 true .nil .nil) .nil)) (.node 11265 true (.node 56546008661856279049529690060931098194633978712522211252894846607814097939 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 102856590568728787604593049832585768537186290134570390012849168 true .nil (.node 3212859208199731694458914741927072755593542230835271445782364367202574229277982601939561449824803033679162434350962393598995763229204400943309634866663661714279465 true .nil .nil)) .nil) (.node 4552508393534421371433999618587238296416985319982509412928189085892632457294146457949723857400085415723513061842407766784129775972597482101755619576870 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 69210169730051 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213340196417737920182810797304176014651438166657572007062770768571691749029152356695551003 false (.node 2166905443809244587291682202979777858469546969966294754797449187922483293827556016507785841688 true .nil (.node 208318979308547 true .nil .nil)) (.node 11265 true (.node 17089982466867630711754478937968540380206604949032069759265691623420172024761903011485984149734425 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 1016542056878274539973766820106671353489458703658164562755408050410855470056133007162903881829444822204152800406977554725015098448836158554935041078296121446541981020175753350206904670129987145782616770348264944309285007375209844061533009862431420974451481251403210564145447822167112 true .nil .nil)) (.node 27979586363743707148495685064898185063554276439602765417530305948938460384020368393010933350876482983187013046322348183754114308194233258005811369242382975119702795277652805644338837320843378683104396140183013375463953297928225394430343230363114224459189313 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 719927076665916439399308762583433630008251580089423397776262160 false (.node 67111938 true .nil (.node 13370050970260939670373403871781921080022641869736732438190849373017391016532034206142021956500698034747517465992440995982842754590009922187679723445813530179004783915205491401376541175361797257683203735885917210468235509198926068444713463970808237720155269661859313313720964544652649409588839849733439841019766910643536697747373253965437322998423583966807697710270106583925166317176945316211846654332502902912480620015623912783633230517092289835907489681734984627234736119410659927796434941137983529837330139358989404928265146282800742411028465939217948109245853603068306212614846512831175685116390073531114083770476865895961799926397125760345786907759342159492708092619535195639228017102733100042694411483876724381351498348953695758145749457906324594395892687955896519788993790096929571754075405255316284605246519224760601676931746641383218621046705507903183982146552843906764082268911370468687941982180298346089455581249931000425856114597449192433053825870204729290498266122516633115063431343128452011595064044758511589594402410333850726212128161869203865693728726401686786671701171059682591066496910368558711581537546620143277182242 true .nil .nil)) .nil)) .nil)) .nil)
def atlas44Trie_7 : WordTrie := (.node 274936629251 false (.node 9224498074217351173 false (.node 17245466210413397198284927883789795937904328792125463108392908205699486450707 false (.node 11419375508384542399950108720167148216112908300 false (.node 38083839493294090241072573957340568954164340592917230072109388076720727978302575190916786035751879566218764532589943466089334573559637232986305090004143039340130231037046895689904699137451470513576130035628660247162251190297827822419694941658937874298316711893935912194672523889409461063452896331 false (.node 10016681119647381686123903148293305526799089340278480133924719621118816764731114617895684167236968693001912308640109653130397592479976975389085542602969938943970229646676513258866569252771010748585011 true (.node 68786588675 true .nil .nil) (.node 136977826157571 true (.node 68786588675 true .nil .nil) .nil)) (.node 15469616539918738098202960050829638532160952575315052741396325612156139408367838096597275471389378303923909819301217145987989057749259011868885260724256215225841076326474541853487143423403952818146701908129829836663400847633764759202649430661112397471551765464136787392094481854935160775015193030959554682621781668251339733014451715185487389054656848144281834212822200868953184854829800019542175727811157852639776690255829689447154015801560602303989311293198640510185885337749728982115936792092111999 false (.node 84385036900917112769279584933675254654078376405969062399865075722524836880711528892334351168302379018990174418716998955455614590300054807465956923216572736648600655453601104546057900886463353749509629839734545755297165141897275391317536632207182351234147237077314668740520283173373854037296203 true .nil (.node 188799745025027 true .nil .nil)) .nil)) (.node 21719407022401154910269779450313800099780069332215253283298697404270098929324375943218346338410775557286747663160222478928721855564797104086426151508147880538531771497768012368175067523099660130950959790559226502170041884582948584828827414464841197474441027035220979208460404154399112944249751877197917603685204521716392267263945447424030310414936017999105996349750096335442129278367003798988648398600734834479855581448497675272446341432243330591465011951685848619803723458637561860146300 false (.node 279303332734371199874729726430939706248506456372519784821549281693274906915321125746403987083304621643650914482076684097452702371072774260104901414473853164758318375307963638016809320649114055453386923604514520342531080768037332469906693613854176596091410844484367000645 false (.node 4311445296793258741297776269008439861765124617887356313187775713561210415970561209060863062022734113353892051299226850810298871408342142190375558663334016483339963105289161064626855375625834925350755142812747922575053393958288722915384510508817667228426120799153576219786488068977946253408973515553395013970481931450403482979507258180556211460606266458 true .nil (.node 227150783912963 true .nil .nil)) (.node 19959360514 true (.node 1025 false (.node 67111938 true .nil (.node 65760912581630459303118796705397107228775007325388764685638417194545347471589901193900847742206891749044915228 true .nil .nil)) .nil) .nil)) (.node 73611460360085572060177621607155993290911834836240565673298334154686156817482397066657778052397265516856344486794599510440685567054315294273238013513375227863029938912477803139693915873793199280731466431448258930156295561787548453875408462593501239061651690435092339657336326092531442298469151056257392084833074627249702013695035032020578208062894786467753690264060225695917226809824488189453642728972315030444629993928112167566574580068588286003095607651318754240598758833461733961253057626829478865823262967910772103508779650694964211283257590753694780724459351734730025018239796395705104478104013847870939254001030411127914562592447250541379837645698325664202319603980857665529654419558836083050535706576036712865316360439036587517861076639381082323527808473560614029128491585965256 false (.node 4721944058114157333454182261518053176760803362654568406223713766592216935802603542898617895678458809189357951606845369130603308267851211043762954194503350719275724208777428505662646294228987667860038874346442314113408100763635739145999419970465877249133359185292039630222702144215781971296490047127222298764454311422055306752412535225925972438763126123187498478425002002484204387242750762698617353041180239893430653907510322147743062365165464872291275331183307262454000582631882874255614409527373039076962559203905540071096620322380957415468090521282733648845100855312404704141617716715596996493828606776231741951618619856927800936022685502629408724684138460179257367458021236665478979982177544925617586399904694419398217906714676242328637773129707837879205180090616653529853675626274396443604785564877 true .nil (.node 27392769026 true .nil .nil)) .nil))) (.node 1699215313087201445835585029319432571680818681905554436455684634931467994365727749563088469808276415261764685686986248292383 false (.node 14695646893524377516087974640889823915916230532773661786228825227814759805098712715538943293711205994330799256338759766208539817365696343982553223644161522593028751517246780330785378656338281461034909318240525897589815 false (.node 149260179991236056180654513065417193275676508848048450558255905227643501233028093247051301110341678455500488111974442796862089521884575119451963046237378402709517324666328925771513123106114609 false (.node 279303332734371199874729726430939706248506456372519784821549281693274906915321125746403987083304621643650914482076684097452702371072774260104901414473853164758318375307963638016809320649114055453386923604514520342531080768037332469906693613854176596091410844484366978117 false (.node 4311445296793258741297776269008439861765124617887356313187775713561210415970561209060863062022734113353892051299226850810298871408342142190375558663334016483339963105289161064626855375625834925350755142812747922575053393958288722915384510508817667228426120799153576219786488068977946253408973515553395013970481931450403482979507258180556211460606266458 true .nil (.node 226051121259523 true .nil .nil)) (.node 19724456962 true (.node 1025 false (.node 67111938 true .nil (.node 65760912581630459303118796705397107228775007325388764685638417194545347471589901193900847742206891749044915228 true .nil .nil)) .nil) .nil)) (.node 116083749340163 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 5188446137194643638284311745555846028759349939115845884303857883381624784976249626523660814293348859901302012347782831313177536413070490724737671932177457998876453652226066751513999488267390138528383361748684532582262924799316755853688268803309147708894988622501082879124523914761371165764240025308045871644683783302717618965930282380499376045173706474941839576991513261537040756271116266267467143761921541610893393945707 false (.node 1257435037209348570842736734951663831682181006758944129941837127842379165898435248320316540722584411784860110561802967719072320912779194227843834805735539446005234948599354990512995435095777418457115141149379994799154477445740631093346128347623085248979139880497972201414708542426485833 false (.node 4721944058114157333454182261518053176760803362654568406223713766592216935802603542898617895678458809189357951606845369130603308267851211043762954194503350719275724208777428505662646294228987667860038874346442314113408100763635739145999419970465877249133359185292039630222702144215781971296490047127222298764454311422055306752412535225925972438763126123187498433509493149355276368520129555213474498909867352285459789298419446231955605319468761128648875261711174291798841169071974432028440072951288747528328134159413964181164472790136987873164289540478663295394844019931262378802006921875941973050803386303800106081535143758456282958515260615774820465997801685173064461921132092185678759531981122399437071742836456940816588550739218372168699589132803388154441548045770122663551162484157106354945777470669 true .nil (.node 27157865474 true .nil .nil)) (.node 159108467694595 true (.node 68786588675 true .nil .nil) .nil)) (.node 241491923045102547138981230104061060022639245555305387900490636009947869724118213378930325689946206563598721284755904242870552319186596831269799044906584081808331738686528505116899347312838434566438888253141575844618893180867079216117505474654338512669826236935453851650412620702122468696165925981446774907946773365011940528817266886682328147041298891246539202819908793824670306465143349685299307247901788770412449021205021211607350486069556336596664301066347315499479669879394624495032638278761512629876615928143210689798376089494666620439963370780202022632017387071430841953966748297233234029914686100299206353517726878 true .nil (.node 95657539647198324939054454340082164581790637850566541399955209230184212490961998748202216178925373491876620789571243196577299627065021288263161274940798476951927766237161421981432233064935679577283015829896749183326748078562469791452008713551923112951840027591059211695008057470834521278258979410349601769528913090638577698163912959792824369979766904524189536434927059797436837973635260048114085735299578351468638896527618525282564767832144075476125442889426235390766228056910198537613383538929520920833799589871073531718334594146235977679752832628026971253322923152 true (.node 309522793365457063020344327 true .nil .nil) .nil)))) .nil)) (.node 20554054252058604028082182 false (.node 41718066592771 false (.node 78500461721098551772166 false (.node 17799274329159068218763142113652027322612361771002239020111798208800990950980556303094009971137561 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213340109133652401603143265561747538502101764802404513808815712920558050894702214419317787 false (.node 67111938 true .nil (.node 19513662513808122746264069585320366880144395 true (.node 309522793365457063020344327 true .nil (.node 1574798582887300100 true .nil .nil)) .nil)) (.node 11265 true (.node 56546008661856279049529690060931098194633978712522211252894846607814097939 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 102856590568728787604593049832585768537186290134570390012849168 true (.node 309522793365457063020344327 true (.node 12555736153409275745911502085687980105413309225487695332367 true .nil .nil) .nil) (.node 3212859208199731694458914741927072755593542230835271445782364367202574229277982601939561449824803033679162434350962393598995763229204400943309634866663661714279465 true .nil (.node 716050539963602529147637017997055319879768238452610030548419473153674195123237436231633192562864896898557163928933673770852868702150749587739255135158078188858528368259709578365364282607327561645106 true .nil (.node 2050496084286824030465089984831091667234696608548526193687673442937727948164175926518307446642201882824929314967586702080112693299789237412217248975403644032049185448328707888578909773739377966207043117455364022444210673169465 true .nil .nil)))) .nil) (.node 4552508393534421371433999618587238296416985319982509412928189085892632457294146457949723857400085415723513061842407766784129775972597482101755619576870 true .nil (.node 892386527127563125095702621962678545876802627691266830254242616073705484932502351985909436321510694230512866087309861148450894349310284867771668057025583494363958154374653006586128890927 true .nil (.node 2467188684075949432822557951998353444548183652383598616038867287664134760878021688994308097697966062187646420102784423182799629941429645849113760100005206704679459822707504395155140881796779939168999884990994986038 true .nil .nil)))) (.node 357161384631723800450683643760956339383262683776681494644030787772198828829637996867582702678584625356688888472693013441289391137 true .nil .nil)) .nil) .nil)) .nil)) .nil) (.node 53264717378563 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213340196417737920182810797304176014651438166657572007062770768571691749029152356694670363 false (.node 32289407310027548481400045796927479780756637006495814841947692452706147638373911626774 false (.node 67111938 true .nil (.node 87881723225819877856360933672950701674553347455012349496335 true .nil .nil)) (.node 137665121600515 true (.node 1025 false (.node 67111938 true .nil (.node 4413140138956527391630534111585680183011389521673229225973881172323805389797869524157846593588708200998307169510099998 true .nil .nil)) .nil) .nil)) (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 46941468369923 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050561254410 true (.node 309522793365457063020344327 true .nil (.node 814706315885892612 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502864170037157705688154494012502404593003448166450265106 true (.node 309522793365457063020344327 true (.node 842601189939026222370948814519196044319697949494527460424500669457 true (.node 309522793365457063020344327 true (.node 12555736153409275745911502085687980105413309225487695332367 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil) .nil) (.node 357161384631723800450683643760956339383262682611839014344619020638849599542879589955045789418805654606090431851904701804572576801 true .nil .nil)) (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil (.node 2773634595927732947845668871336459310697472790378051259741074615776570022526232867708147216511373476032662493844505916093471 true .nil .nil))) .nil) (.node 1366086367706862223125340483226467294865080752016843899525434347411610149853910967317 true .nil (.node 3626514452020989584131588257847734507099972631621063319423690577125242434784365294886211260506299264056552338460 true .nil .nil))) (.node 12969537920655310420786409721652984264641805829819039304719 false (.node 479453345061662811548865435387116848662249417554592890903527873314063046935572 false (.node 67111938 true .nil (.node 824742774787 false (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil (.node 2773634595927732947845668871336459310697472790378051259741074615776570022526232867708147216511373476032662493844505916093471 true .nil .nil)) .nil)) (.node 192648522337283 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 188476408764743258847662048263 false (.node 67111938 true .nil (.node 824742774787 false (.node 2104535231963609470219858895041544 true .nil (.node 5800679592924981307572109420537311524439054374712318455985167 true .nil (.node 100232921971582937875424042556146108254701750386467041878739859128729383870141780761999055657465560783642871970280186332148981933627297227205668 true .nil (.node 284492768905887376854861967395878327097859387993783931988315821660925775737436362336388622394569485292543760554043901139990975087460741037333922673800559789561390374597675 true .nil (.node 74476252199171812527338531744062972212125657008419497072574678670863387825296375035545487407478071563022478042146498185833456604417925558236901922890406134576169911288331639618564460454554376540907688226443400675308404657886445951941890967927870 true .nil (.node 16892439458270040629452947230294318982759021805922544964225221144008797762271964969521524411661342782879527669334726285901861191867709791097901475846662214206830182695057375520479218556846425491760490294566182144988026319265244218 true .nil (.node 215566710017885183322627986682414749973897164631308056889686589643532644268661353910770576427110432866788771224993503704620616259369679828134957412434311148299709420045334917156210828684173527451198987819713128569772510232302452688139888287338619284252029275473347556160581 true .nil (.node 49390503886361318383398404315305476344549959549541457257293878562453573495344648483935218832575083737589139718480338483435390579213041604761821330492316982373391423246192344260286853623763306711644676044185610895980496315592023895604482702827417044869198913 true .nil (.node 849315283571990326387031855613322339474229087270526834213900383646854243415657136641593760122923531043953585001446377861015011855725197860012590688902581883507929787507513040705742238190788759153120242374080874402723313241369685361381961029895741002911256231280448466921291067111380579210287901007229343092932509460664543208822717849037910 true .nil (.node 7197856123579740341257446942039760558809025203042559470421224685597624172166259788045449123955475861545415977532190833217315068456845345875306272643458096617253436521280533551799023855932964226971608426852037002625818276770230459914568359630630107374213479174308880012273373794129600528752626138456075080136984536466226935688397096715380817421602470311659346288035928165039766934482193958257803880779899659978520215027715442693897326 true .nil (.node 2488533862066630626961994446094400159146137554885501195707340238633814690536781499674152870559342722842619682611580198508370998119178999601744313494104559547378528074596504431794127072521690385870626957183139420850592067220922746286777195702752346407383827529033184302374042793859905568528846218402990883170772948195881738885723456303527188906355181829456045795193949 true .nil .nil))))))))))) (.node 4332903483518917907849414663 false (.node 368211193510884356 true .nil (.node 947885469667974129443399395537831003559048203 true .nil (.node 1293989119934463014220397716227326610879982749154836456974345030581813525232850121749 false (.node 32289407310027548481400045796927479780756637006495814841947692452706147638373911626774 false (.node 67111938 true .nil (.node 159855923313116141537395258042944445468588076044 false (.node 10016681119647381686123903148293305526799089340278480133924719621118816764731114617895684167236968693001912308640109653130397592479976975389085542602969938943970229646676513258866569252723862307910707 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339995295670462255895955955808305834269991643494768380864776917275787433368064150735899 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) (.node 98351724807171 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 119760165075853349704545957654125809149115574025695083647210913642874956541729763334605619464724306538200608652304371673830874656741819261595024519388071760392825617273469165771082043451695659504468782253363500512721693094997130153826797094519688049572869388405721473658793428574413619780914251 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) (.node 65086363497475 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213340109133652401603143265561747538502101764802404513808815712920558050894702214419317787 false (.node 67111938 true .nil (.node 19513662513808122746264069585320366880539659 true (.node 309522793365457063020344327 true .nil .nil) .nil)) (.node 11265 true (.node 56546008661856279049529690060931098194633978712522211252894846607814097939 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 102856590568728787604593049832585768537186290134570390012849168 true (.node 309522793365457063020344327 true .nil .nil) (.node 3212859208199731694458914741927072755593542230835271445782364367202574229277982601939561449824803033679162434350962393598995763229204400943309634866663661714279465 true .nil (.node 716050539963602529147637017997055319879768238452610030548419473153674195123237436231633192562864896898557163928933673770852868702150749587739255135158078188858528368259709578365364282607327561645106 true .nil .nil))) .nil) (.node 4552508393534421371433999618587238296416985319982509412928189085892632457294146457949723857400085415723513061842407766784129775972597482101755619576870 true .nil (.node 892386527127563125095702621962678545876802627691266830254242616073705484932502351985909436321510694230512866087309861148450894349310284867771668057025583494363958154374653006586128890927 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 15189997302711037736455863943141977309279262160674948788443664073265721290048394187878477979059655791713168627100359736211139616 true .nil (.node 40122575702190081890496680409099880778527296980617432593226219274403657562853423372116394158845415082910547770318142223336200269922088435782116561448350759 true .nil (.node 815907066716608349379626512119517745698622802310907315387712285558001984589468373869815155843972438039296379125929878955452575603221762940254807128425196451006163463448565195486243367983 false (.node 479453345061662811548865435387116848662249417554592890903527873314063046935572 false (.node 67111938 true .nil (.node 6881405762344284290516537861905358535962989960676243507949619313665218544098270728346217097130025593512987 true .nil (.node 6006855088151705642348058338520265231482769628446959104026910431942260024020982757184738277483464997789745262044010045252459841721076235914161654818194199592 false (.node 84385036900917112769279584933675254654078376405969062399865075722524836880711528892334351168302379018990174418716998955455614590300054807465956923216572736648600655453601104546057900886463353749509629839734545755297165141897275391317536632207182351234147237077314668740520283173308835831123019 true (.node 68786588675 true .nil .nil) (.node 133541348936707 true (.node 68786588675 true .nil .nil) .nil)) .nil))) (.node 84468142054403 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 25633930610551271041333605284548733471273719605927256260365123204808956099521769840654543539405849 false (.node 67111938 true .nil (.node 6881405762344284290516537861905358535962989960676243507949619313665218544098270728346217097130025593512987 true .nil (.node 733258677752893755169440715151399564389986526910029187503284964836701663088498871726652621763118285863006013433106694977106914272592313954365436382155815 true (.node 309522793365457063020344327 true .nil .nil) .nil))) (.node 11265 true (.node 842601189939026222370948814519196044319697949494527460424500669457 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 9926801913278404026231040362340836694543097805840399303662338787170486100105788414216587962397533158134931909601941709896379201621113914051826381931009444702349973193210392684236892378455150281588757901745770700430859429674023994 true .nil (.node 27334237436580836979634043217386739875540233031202909359639212830149580578365247826006293389716998279265609838211439182016952447088176492857898841053754800871045457366674447746459594549954496017411569200771746370607407162438657847200929040571133469615207489 true .nil (.node 8278992972060805737827970755828049753072857108328681969875444383499345723890594419455797012409586341921524844927806308436114833537996784864644816998733367355817660673997447675640418362834378535269016665466167606726108212919717654152886864666035007637878881364093880756310579219527 false (.node 7129243832904086989603362837315695128963946421564758502950935617078290 false (.node 67111938 true .nil (.node 3363455525177943334415641388898487011929170284191779514176845406002508616094905352198185952258352750670719156291425952228659586487877801226244587031523481008264377055326239604061254354337619271538046896239640081330857341257192418296144551190595829983902686274 false (.node 10662501545446105552327794891791985888477305622962480102128782163750509356298696342884608573752439745260918876229323330723306990591499194974007791890179836095110894003524840472032526655487621196476221221449143953964650940550495458675098954959800645950702353720600341846784503516377956264469190885521691934773924993338458193696564949676938031310108776042695328787596304456545123425 true .nil (.node 185363267804163 true .nil .nil)) .nil)) (.node 113746934752259 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 25633930610551271041332587394292269758554315661132212521177977728562439254185619904339742392585241 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 104766338766388386612028602223389264450342576633746735508590306802527907689411377948915626218383700861734180989728068697764888173864044280900937023403060554536161633188341069680562610754210691534171334123747834041777724442709660355031087243615254029191535423431209031800009340085508807924717918682354154171450360761340685394 true .nil .nil)))))))))) .nil))) .nil)) .nil)) .nil)
def atlas44Trie_8 : WordTrie := (.node 5576377330834613169734694985282496237667339 false (.node 11419375508384542399950108720167148216112908300 false (.node 297071044792090390332708871554924172393104554103454919083073696932023454301117254790060913197625468203892448368616202014021004920962027211459523794588483676950736544613926159695854971147244354604334645091038291906385722328789689375601050115760950522100444822202364922190666660950320949215448071055952878785425466127855374001912422761799314701622981721 true .nil (.node 1340093011998639584343075025436149456220380783774693990180941371529673640372769119519811908435570057894998491366322113530517413784289701002500907646708216709630896864518458765477829306994255487919966712402910640375322793243925435806188883206494063115908833785964073034491733257408390313409170032664862668489507826367427112899383909838169097270954859473667524942236765 false (.node 7111551265059734513001069021184538138347158150328252014198361851694098 true .nil (.node 156771653106691 true (.node 68786588675 true .nil .nil) .nil)) (.node 17252589698603515324917896896228151799755489714854579153912783787627343149588223209637812188960059742851185170768466127437235256106108875577155940381526218070099622936146494802822513838363394244408648780525215071609773004375771388005132562211728987191490528247960432955485269989123926494090610367420479579979230106281826137274196297599547644138917175529864436409281702727330774474530125458233495971170227831912 true .nil (.node 49895034231968615087651245645570613883213157193194328850882304096099262682846762213791190509584365235728489562206458840449959619318762260900176931930549835315847328500752145001382969645959213602408009014012549350198346584661759320454426778407114899391935093690397706839944555158302970841573591944066959325814975414723471124929998522511408957662288631768789650448847566065229663737435718804948612419882042669359819071819561268104688317551 true .nil (.node 3352482294626083417459964852659870997017257404805755210503737652035033421470442652491446804887612360597464842879115837146121514096021550677290813903994075842667767225133711618785138822232348724651890372182763666921415153939548204933019766963283071545815770361430348584371706874879496800511151244705591999034458468532670519494510684930730220931823436360684827604000100811025955374333867543560307114671268719799062490874298077571620949667110048881 false (.node 105957740910714579668260825319771268118852258804337460132187152 true .nil (.node 217666136960003 true .nil .nil)) (.node 43618970200259347163945471997955958615010655513568632888414210348449396315081405958726206192930030587699522819476407152417958617962439472367028668380131877156168498117489192425525092563354801080192404666374744337195987107581523980973998226155511573348199530019653866040335678377006170866560719312972390206059771689231884661935973084472085323823291347251007533737001686892777848775526240504138020299769507442900741171979608060447072019566021959078203903889712694596783507327817589967010940 true .nil (.node 7031117511315891696985506918628958935266511705651775572738280609028495979635501177816075531340815326942302640142795785913150960551355885132675137980181508612732529524040600786687721012790277028393176144125443992061897107297698772283105696954479675089984 true .nil (.node 127722322493768799406861229502051082400938335683573911601819983734080104501351447667340397086504990078282024253496896275844213532173292151071355359793599954313606318700687416442165254816493858771733384997853164986066482170672524648519276070058591912502802255473871321087112210883135938391903760522497450780106370779402968683560888126850248444843307310589607618015932448966038603482152597658026102371244286954410054331828058667932417450214675726486110514067486850917421293697187026184953033658949829072783059951039619 true .nil (.node 20811715377182044272257403937018298433340202567470316464566705490662417888097169480496126925892044216541338975230073763855075783538285847548323887719875575939897360610750664869514298993108087978556942899288463828338082296811737803844671154275866399424895836208698820117287260927047 true .nil (.node 3050737398213737119957796555878291884035327279752133736367556936950152405412360844272385498266540131286549501453254872847189006073557885829637466248680947718410764789739966437622315573980652418337989842008286128082807002429751765419795707295304671935119590206130637284892886309566526512474313757826482561654003283879489354364623588923615192160460958018451074725614626993017500334142831154321164690704948471708735062768441307582522995492752618497385215818868 true .nil (.node 8987172880574468014922697558397476114887027352308525520823576414023911341490569604007441556622734855240444827978360050458898532882247117450365519996416922269264067813708924200839672907701323161075009194210858313620107305944336573638379947664359453496041665555771591804943390678687226240513738714532759779034951535103197935076345462430615846743387447369423969652501434439822095904260458325755046051749457711664229317817048884592864926973337422271101182142975795052396915018188487406715 true .nil .nil))))))))))) (.node 368211193510884356 true .nil (.node 947885469667974129443399395537831003559048203 true .nil (.node 160882714251214677649486001661175463820265011101027707796297696238546777669642307990616567380574211821296187011876940051239254117529344203648149307887785766856902708298795 false (.node 67111938 true .nil (.node 159855923313116141537395258042944445468587906060 false (.node 10016681119647381686123903148293305526799089340278480133924719621118816764731114617895684167236968693001912308640109653130397592479976975389085542602969938943970229646676513258866569252706680123087923 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 25633930610551271041333605284548733471273719605927256260365123204808956099521769840654543539405849 false (.node 67111938 true .nil (.node 733258677752893755169440715151399564389986526910029187503284964836701663088498871726652621763118285863006013433106694977106914272592313954365436382983207 true .nil .nil)) (.node 11265 true (.node 842601189939026222370948814519196044319697949494527460424500669457 true .nil .nil) .nil)) .nil)) .nil) (.node 85705243653123 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 119760165075853349704545957654125809149115574025695083647210913642874956541729763334605619464724306538200608652304371673830874656741819261595024519388071760392825617273469165771082043451695659504468782175701503914969411056012638283219254704432455541059049832902866842023006375097201696538889291 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) (.node 15189997302711037736455863943141977309279262160674948788443664073265721290048394187878477979059655791713168627100359736211139616 true .nil (.node 40122575702190081890496680409099880778527296980617432593226219274403657562853423372116394158845415082910547770318142223336200269922088435782116561448350759 true .nil (.node 815907066716608349379626512119517745698622802310907315387712285558001984589468373869815155843972438039296379125929878955452575603221762940254807128425196451006163463448565195486243236911 false (.node 1025 false (.node 15213356762178676065438605431091773024691339050270532983174461949834430945338020759249291659500922769273505482580448637798437867697650150171827163234706776617779899436925760679161922392953037785460380108429017339447504148179348749941848069889157479000013985649525277683408860651568205458875097484653041763399496938865822763866042443318838596232005240399570813109204945911328145639666426323870974517553383777384 true .nil (.node 43446706714285745899316385167117167167194729192744590355601238090992613435019100001821258939335041192174905519356941878662000364424902433756172405694384274623525655308461096356447144412460229265858828601916780906574418739192090211846981824989504653846133436794745918172398604055355216081648935223106285815798317830600747709903478649131487113692959795027942891820434153667050554503399738164797706838531795052500275864955431308738200351855 true .nil .nil)) (.node 479453345061662811548865435387116848662249417554592890903527873314063046935572 false (.node 67111938 true .nil (.node 824742774787 false (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil (.node 2773634595927732947845668871336459310697472790378051259741074615776570022526232867708147216511373476032662493844505916093471 true .nil .nil)) (.node 6006855088151705642348058338520265231482769628446959104026910431942260024020982757184738277483464997789745262044010045252459841721076235914161654818193945640 false (.node 84385036900917112769279584933675254654078376405969062399865075722524836880711528892334351168302379018990174418716998955455614590300054807465956923216572736648600655453601104546057900886463353749509629839734545755297165141897275391317536632207182351234147237077314668740520283173283818552075339 true (.node 1025 false (.node 67111938 true .nil (.node 979913958633399893389922330336088663947978459355820303731266409649387506080574599224038243048720698394 true .nil .nil)) .nil) (.node 114984036350979 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil))) .nil)) (.node 9926801913278404026231040362340836694543097805840399303662338787170486100105788414216587962397533158134931909601941709896379201621113914051826381931009444702349973193210392684236892378455150281588757901745770700430859429674023994 true .nil (.node 27334237436580836979634043217386739875540233031202909359639212830149580578365247826006293389716998279265609838211439182016952447088176492857898841053754800871045457366674447746459594549954496017411569200771746370607407162438657847200929040571133469615207489 true .nil (.node 8278992972060805737827970755828049753072857108328681969875444383499345723890594419455797012409586341921524844927806308436114833537996784864644816998733367355817660673997447675640418362834378535269016665466167606726108212919717654152886864666035007637878881364093880756310579024967 false (.node 1025 false (.node 53492404687991884654095209602284776472183422179169702656978700933004741231830616041313874456061595087320542893337467761193071280085855571702130249774812472499688490228015692119640190211445051630315322789163898200030667623180596034758815944245971986680351231312900557492453031779304219694490368025433450122780961554090577130335299801209820526600879486534895357806994630709891294038115103126400811493373179615568214600984395458941822851943508506310812855251571148771068362058724262704652463691202949617432854794272307158555300622399812926003148687095844762649078052787942200431036088986131267719118431169923439205299355271531892612219440814581720774527232117158472958710818443789366438616547763216068316495028 true .nil (.node 154406150689214089277415841511091734987353892865100621018219364626065202116102953138784336072674549879032808355878073254548621471523273245072590757907790547264105963533624504381085716147507584203869843730215211366075584864491135179426258312631938046346693933308676741129148948641089662114846463691677406647704975622793174594862331552627675231199622822456502681119001331588533282496406089969991556631045551048881242438854390792161889956209911391142547919631079206537954234994719044495793344606738009349843220653831494639389455410243991516295657044510950857874688069774148547585993120051973948927050792722445741114412488067677736462464078992785165415117355359408857671730116267982895516124972964915775109076004690191348822885543694054587 true .nil .nil)) (.node 7129243832904086989603362837315695128963946421564758502950935617078290 false (.node 67111938 true .nil (.node 3363455525177943334415641388898487011929170284191779514176845406002508616094905352198185952258352750670719156291425952228659586487877801226244587031523481008264377055326239604061254354337619271538046896239640081330857341257192418296144551190595829983902315586 false (.node 10662501545446105552327794891791985888477305622962480102128782163750509356298696342884608573752439745260918876229323330723306990591499194974007791890179836095110894003524840472032526655487621196476221221449143953964650940550495458675098954959800645950702353720600341846784503516377956264469190885521691934773924993338458193696564949676938031310108776042695328787596270366701089889 true .nil (.node 158008754705411 true (.node 68786588675 true .nil .nil) .nil)) .nil)) .nil)) (.node 104766338766388386612028602223389264450342576633746735508590306802527907689411377948915626218383700861734180989728068697764888173864044280900937023403060554536161633188341069680562610754210691534171334123747834041777724442709660355031087243615254029191535423431209031800009340085508807924717918682354154171450360761340685394 true .nil (.node 297071044792090390332708871554924172393104554103454919083073696932023454301117254790060913197625468203892448368616202014021004920962027211459523794588483676950736544613926159695854971147244354604334645091038291906385722328789689375601050115760950522100444822202364922190666660950320949215448071055952878785425466127855374001912422761799314701622981721 true .nil (.node 1340093011998639584343075025436149456220380783774693990180941371529673640372769119519811908435570057894998491366322113530517413784289701002500907646708216709630896864518458765477829306994255487919966712402910640375322793243925435806188883206494063115908833785964073034491733257408390313409170032664862668489507826367427112899383909838169097270954859473667524941954141 false (.node 1025 false (.node 637190885454854507093418304140898036260481371961540821575167594384820467300600611668172319208006272038906247192780913387413561049533198194078979921526548258480351713805210349586248363857613353946535645215798271973673356191042234367761171095801198238342293165212110931354707473517453271248402458249360303480777682566643703806486664601679646448920007006585875160451469937945440811523935124971533668739936121502909170710072500255183004137707351139801868487073080679219783082014909559916669277611740761771687758968225736485709575509359242882319780678179823082443622876514600521579451572844769092214849884338012975296375365892944458405412160977907827513538236596294576834890593697939006831638437573243698011491640092969650035386511601219896946194003494240883495073405703508784812502221928755137164204789502805615694380713126290187025597295256140616259200960864334673380916883506438138864878048736657907080203154079160507664133470410593668502660938609352028223972517273519738135820276986 true .nil (.node 1855904172955822907459426814145391894949217499525434302004313334826129543032456156901652682802084064311809871877546728480415161550676448333855999661319042918641303697083548214664445751500372541367646549807918711065146320822086034628107965971901225408861225793173012738279263237878589835688569938265504265722300249983902220860198493218751920664843569234485105801165493678188533822993070044644330568951085302738872603426925218077371942537055787863508495638233664899349051460337459009497999546335955000227314670830467265275294756349743418392574648927489621198052550233802978329424221122308553586959261674313280796478620765613498648592957737810617924822583365263621509763730596023558997135725398070099931957494096911966534402343598526868966598795411771985346349256377273549353286794465451284956281313563066165478615292794459881695470729276650888901051189888385938635308832826495302088761637998023924355848600639057704438439193797977173333607335125008313397686044248105532080587410496871047798222466400802224223489 true .nil .nil)) (.node 105970371738966323629037574249275597011255594347838342401360912 false (.node 67111938 true .nil (.node 15428161183879544324158898335875066805795272803786313150794435909996836629963520975990874144293049358440892380961709229588798379377139977038441657031299053045502981580239797733891591304118670364772742291856476628267379146069830605651684835480534002269991160000415158438354449666203727682227020884065717058980741030576845255298818140336055465890045006618886924551261 true .nil .nil)) .nil)) (.node 17252589698603515324917896896228151799755489714854579153912783787627343149588223209637812188960059742851185170768466127437235256106108875577155940381526218070099622936146494802822513838363394244408648780525215071609773004375771388005132562211728987191490528247960432955485269989123926494090610367420479579979230106281826137274196297599547644138917175529864436409281702727330774474530125458233495971170227831912 true .nil (.node 49895034231968615087651245645570613883213157193194328850882304096099262682846762213791190509584365235728489562206458840449959619318762260900176931930549835315847328500752145001382969645959213602408009014012549350198346584661759320454426778407114899391935093690397706839944555158302970841573591944066959325814975414723471124929998522511408957662288631768789650448847566065229663737435718804948612419882042669359819071819561268104688317551 true .nil (.node 3352482294626083417459964852659870997017257404805755210503737652035033421470442652491446804887612360597464842879115837146121514096021550677290813903994075842667767225133711618785138822232348724651890372182763666921415153939548204933019766963283071545815770361430348584371706874879496800511151244705591999034458468532670519494510684930730220931823436360684827604000100811025955374333867543560307114671268719799062490874298077571620949667109635185 false (.node 1025 false (.node 25308754003864003955525258357056592701868352887742902410501610256210554668477910561222699562634171848187953746063279691612425122740970459763594994479720614012319184846094883369995895730910606421828262036433202487423481511794060936121275956877614615263067832785678000095083307175642081120893557552033879075252402508014269847775453460041746003149121625842940956856650244349565133150063059116634477472737028924551345969954799499040537180778743561814429774567236891378801449587437756775870112631035166319329815764473961986436478972796536585419855025251930734899108955298898659320052189270036879675441252394561740321068125963206571365879434289739443858879830179928424524608592760020646059884663697130104038335653685711351811251237212108888156184962953407364982267207084818402594352476627763926296299302963027552704347622669762516166626003004507042007360253380857065621567283602764184398737179518791043384949834997316885147850297017876495383895262663414052887688243563395567251823250166439622353642829336036628060879542527790680056748393188018742378173617606495976795603650116586145135408032346998080489902769490537802339669200796981528176528504705483701281503318224866587160420314396137047800913835757838674892150593141436584147593395514 true .nil (.node 74379841079248108917580732159088555893365842785780533864779514467170472731209378599177985960983905031936647033849428713659166075269269354320389065978403540680148705675223088316310568742494212396058638727957447955652620548134758345622755054411094092605934124811837478247078242495459415603394212114642255068555823752991398898996894460550274409473210438071183960525386801959735218635981118535136572537940645691035453140669874066376535419396252824595527818157172511260786142579009894111789083698255494749820330211641439988937180109406223202740950650914639269180136224100653289567655659590370687596559880087824447326772058748338626922594571669899141912901169679991960620097608582801795208076889876318073159578757751709735517719446742585857556047131276578508114515795989810856610750606610982799942587767478623749979019976529859184275813513482242391966062387176236116352290271764530483165252057307033197207811565192103784782287418774196152378128390565842703427049727085842753954665818088447629068282884404119757417687709715760845253445459527901046571258568068179995180085772368030021056665027374939130063759205766482484201562094474642043067391343633201973588993790695930492004763122568118053000950476484536935887861085755134489545680334896441782074611422394792817985 true .nil .nil)) (.node 105957740910714579668260825319771268118852258804337460132187152 true .nil .nil)) (.node 43618970200259347163945471997955958615010655513568632888414210348449396315081405958726206192930030587699522819476407152417958617962439472367028668380131877156168498117489192425525092563354801080192404666374744337195987107581523980973998226155511573348199530019653866040335678377006170866560719312972390206059771689231884661935973084472085323823291347251007533737001686892777848775526240504138020299769507442900741171979608060447072019566021959078203903889712694596783507327817589967010940 true .nil (.node 7031117511315891696985506918628958935266511705651775572738280609028495979635501177816075531340815326942302640142795785913150960551355885132675137980181508612732529524040600786687721012790277028393176144125443992061897107297698772283105696954479675089984 true .nil (.node 127722322493768799406861229502051082400938335683573911601819983734080104501351447667340397086504990078282024253496896275844213532173292151071355359793599954313606318700687416442165254816493858771733384997853164986066482170672524648519276070058591912502802255473871321087112210883135938391903760522497450780106370779402968683560888126850248444843307310589607618015932448966038603482152597658026102371244286954410054331828058667932417450214675726486110514067486850917421293697187026184953033658949829072783059951039619 true .nil (.node 20811715377182044272257403937018298433340202567470316464566705490662417888097169480496126925892044216541338975230073763855075783538285847548323887719875575939897360610750664869514298993108087978556942899288463828338082296811737803844671154275866399424895836208698820117287260927047 true .nil (.node 3050737398213737119957796555878291884035327279752133736367556936950152405412360844272385498266540131286549501453254872847189006073557885829637466248680947718410764789739966437622315573980652418337989842008286128082807002429751765419795707295304671935119590206130637284892886309566526512474313757826482561654003283879489354364623588923615192160460958018451074725614626993017500334142831154321164690704948471708735062768441307582522995492752618497385215818868 true .nil (.node 8987172880574468014922697558397476114887027352308525520823576414023911341490569604007441556622734855240444827978360050458898532882247117450365519996416922269264067813708924200839672907701323161075009194210858313620107305944336573638379947664359453496041665555771591804943390678687226240513738714532759779034951535103197935076345462430615846743387447369423969652501434439822095904260458325755046051749457711664229317817048884592864926973337422271101182142975795052396915018188487406715 true .nil .nil)))))))))))))))))))))) .nil)
def atlas44Trie_9 : WordTrie := (.node 1660701720019515133859590141656301675225393957113199715022007048289642400336994927100302281299440825701975765396634748785163132688782796189291044348439046114567044321388843530047018301278671606936256423426461345658802191287541606665498459867314075560155151492532148504987868645696556172460453469135993347775038098416726759274884764153675364899289882636038931959098090307320194083481702283743715858987698138981173736598286596296148592579394937707275925579458727123871927280428843607102044537653694797180306625102503936606203053497856559850301592792840693124073429808674888287610949723003602635772331526514968859494901027444580223243446167711753524547434450154218442770437554828967287724080719415703528016966128294207952822010667229854206578249251559956746777695772037904254344045539398841358325613438488095463876539538310144576587287906467424814564303343858664201178276046576353469913804513593525126324229038574041501627435815297787771871570310665326268340052557376672487696931061472402196187340288094828490981414389602377709584538488256448515924710934859152306091679707879037790618161310769044500501195523527444473553460843101671003745750297714981793891134099838448075294216189014277936789795121949061853875761248084709888004619160979449977809149690127516911655732399166199099045114836907751303607435741405407752618324701284912700697964896761495683391523137476688348013412096283228263818871507111091478784298209677798677977789987748598415619063995357325285296348018039 true .nil (.node 6145 false (.node 9217 false (.node 2535610723249824260056460299272 true .nil (.node 15361 true (.node 309522793365457063020344327 true .nil (.node 11824354698558468 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 17409 false (.node 2535610723249824260056460299272 true .nil (.node 23553 true (.node 309522793365457063020344327 true .nil (.node 20833340978508804 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 19457 false (.node 2535610723249824260056460299272 true .nil (.node 29697 true (.node 309522793365457063020344327 true .nil (.node 28716152423369732 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 25601 false (.node 2535610723249824260056460299272 true .nil (.node 39937 true (.node 309522793365457063020344327 true .nil (.node 35472651493506052 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 27649 false (.node 2535610723249824260056460299272 true .nil (.node 46081 true (.node 309522793365457063020344327 true .nil (.node 42229288086498308 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 33793 false (.node 2535610723249824260056460299272 true .nil (.node 54273 true (.node 309522793365457063020344327 true .nil (.node 47859749810838532 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 41985 false (.node 2535610723249824260056460299272 true .nil (.node 66561 true (.node 309522793365457063020344327 true .nil (.node 56867911238925316 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 44033 false (.node 2535610723249824260056460299272 true .nil (.node 72705 true (.node 309522793365457063020344327 true .nil (.node 62498372980044804 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 50177 false (.node 2535610723249824260056460299272 true .nil (.node 78849 true (.node 309522793365457063020344327 true .nil (.node 67002659902858244 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 58369 false (.node 2535610723249824260056460299272 true .nil (.node 91137 true (.node 309522793365457063020344327 true .nil (.node 74884921440881668 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 70657 false (.node 2535610723249824260056460299272 true .nil (.node 107521 true (.node 309522793365457063020344327 true .nil (.node 83893220274367492 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 74753 false (.node 2535610723249824260056460299272 true .nil (.node 115713 true (.node 309522793365457063020344327 true .nil (.node 90649444449815556 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 82945 false (.node 2535610723249824260056460299272 true .nil (.node 125953 true (.node 309522793365457063020344327 true .nil (.node 96279768735204356 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 95233 false (.node 2535610723249824260056460299272 true .nil (.node 140289 true (.node 309522793365457063020344327 true .nil (.node 104162030239675396 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 111617 false (.node 2535610723249824260056460299272 true .nil (.node 156673 true (.node 309522793365457063020344327 true .nil (.node 113169779317351428 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 117761 false (.node 2535610723249824260056460299272 true .nil (.node 166913 true (.node 309522793365457063020344327 true .nil (.node 119926003442465796 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 130049 false (.node 2535610723249824260056460299272 true .nil (.node 179201 true (.node 309522793365457063020344327 true .nil (.node 126682365090432004 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 160769 false (.node 2535610723249824260056460299272 true .nil (.node 209921 true (.node 309522793365457063020344327 true .nil (.node 139068501217637380 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 168961 false (.node 2535610723249824260056460299272 true .nil (.node 220161 true (.node 309522793365457063020344327 true .nil (.node 145824313009112068 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 222209 false (.node 2535610723249824260056460299272 true .nil (.node 267265 true (.node 309522793365457063020344327 true .nil (.node 167219435315579908 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 269313 false (.node 2535610723249824260056460299272 true .nil (.node 306177 true (.node 309522793365457063020344327 true .nil (.node 191992669659438084 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) .nil))))))))))))))))))))) (.node 137033898206828032457874999258554140910928182284 false (.node 78500461721098551843846 false (.node 265229855912313881796049209142506529727762367889318451585051390659823878869124595867155479 false (.node 494033358105694297874888757172835884713549267887893793045038739678504128037902015956604576468794053471796972752303964160441196454738707679474055037319172634020882451499 false (.node 7576654306162067083517458700798312189988894617956444498373804494108958250159788097465711624324585368595934961350910332670536734325253618162252677489330424448285182093433597245721266444232295231097684819801580629487948045086682452113379217969573266496 false (.node 67111938 true .nil (.node 1309539723781047431474341953887800897278675215541261 false (.node 48647217314300178337468164894721160146005522980682720315278946120187546304181301288554667800133387657519690518413451135560933879968763787187464921022754073875782187131274933361376353872773226627713030660495891089156863123036890434374502672585333734957975835170004860511111607474816127859772175923199580557845033979402927800943694694983960537724959774316067480875542901276080542084065010162599013 false (.node 67111938 true .nil (.node 36152444018331872392237335490094825532965862631228600660865140593509606791576535952995540634686505527795647353233548121119 true .nil .nil)) (.node 21251406850 true (.node 68786588675 true .nil .nil) .nil)) .nil)) (.node 105774485433347 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 26592098540024389153784262012767462230050180062881760251505956599161450387829934761479341837941918157579066025327053805909316139445668749902985745656370323153297213622577003896382157322677218976695106423141531699632282617543220019368008677455488017466042596666873738576978250823 true .nil (.node 11265 true (.node 42312747132841149731129029642794668499033112605478854007962086657027182404998773866565303245459717783140855447132270093143072 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 9505641474 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213340109133652401603143265561747538502101764802404513808815712920558050894702214419317787 false (.node 67111938 true .nil (.node 19513662513808122746264069585320366880769035 true (.node 309522793365457063020344327 true (.node 42312747132841149731125670025681451707031087938742173105533095273636234914850488960075651460330870528358910734920747466099744 true .nil .nil) (.node 480413823159678178892568867918541427350984267454687719266223244237352010208276 true .nil .nil)) .nil)) (.node 11265 true (.node 56546008661856279049529690060931098194633978712522211252894846607814097939 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 102856590568728787604593049832585768537186290134570390012849168 true (.node 309522793365457063020344327 true .nil .nil) (.node 3212859208199731694458914741927072755593542230835271445782364367202574229277982601939561449824803033679162434350962393598995763229204400943309634866663661714279465 true .nil (.node 716050539963602529147637017997055319879768238452610030548419473153674195123237436231633192562864896898557163928933673770852868702150749587739255135158078188858528368259709578365364282607327561645106 true .nil .nil))) .nil) (.node 4552508393534421371433999618587238296416985319982509412928189085892632457294146457949723857400085415723513061842407766784129775972597482101755619576870 true .nil (.node 892386527127563125095702621962678545876802627691266830254242616073705484932502351985909436321510694230512866087309861148450894349310284867771668057025583494363958154374653006586128890927 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 60000434240515 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213340196417737920182810797304176014651438166657572007062770768571691749029152356695110683 false (.node 2166905443809244587291682202979777858469546969966294754797449187922483293827556016507785841688 true .nil (.node 174229001053187 true (.node 68786588675 true .nil .nil) .nil)) (.node 11265 true (.node 17089982466867630711754478937968540380206604949032069759265691623420172024761903011485984149734425 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 1016542056878274539973766820106671353489458703658164562755408050410855470056133007162903881829444822204152800406977554725015098448836158554935041078296121446541981020175753350206904670129987145782616770348264944309285007375209844061533009862431420974451481251403210564145447822167112 true .nil .nil)) (.node 27979586363743707148495685064898185063554276439602765417530305948938460384020368393010933350876482983187013046322348183754114308194233258005811369242382975119702795277652805644338837320843378683104396140183013375463953297928225394430343230363114224459189313 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 50240590556163 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050561549322 true (.node 309522793365457063020344327 true (.node 42312747132841149731125670025681451707031087938742173105533095273636234914850488960075651460330870528358910734920747466099744 true .nil .nil) (.node 480413823159678178892568867918541427350984267454687719266223244237352007607316 true (.node 309522793365457063020344327 true (.node 42312747132841149731129029642794668499033112605478854007962086657027182404998773866565303245459717783140855447132270093143072 true .nil .nil) (.node 1192806631344280265850752449842213330778932294776616662980212153237508756073926855498430178345019248741403 true .nil (.node 1688531930809603076 true .nil .nil))) (.node 1021901452600075268 true (.node 68786588675 true .nil .nil) .nil))) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502864170037157705688154494012502404593003448166450265106 true (.node 309522793365457063020344327 true (.node 842601189939026222370948814519196044319697949494527460424500669457 true (.node 309522793365457063020344327 true (.node 12555736153409275745911502085687980105413309225487695332367 true .nil .nil) .nil) .nil) (.node 357161384631723800450683643760956339383262684357205597203672482793053656454634857641583183879712255730765643726701520543627086881 true .nil .nil)) (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil (.node 2773634595927732947845668871336459310697472790378051259741074615776570022526232867708147216511373476032662493844505916093471 true .nil .nil))) .nil) (.node 1366086367706862223125340483226467294865080752016843899525434347411610149853910967317 true .nil (.node 3626514452020989584131588257847734507099972631621063319423690577125242434784365294886211260506299264056552338460 true .nil (.node 2720709839233597271080863592444125164664809000956877380128534197729627409531666192118986306346033633924978744318662542476791183593519116260238739732676468330652713 true (.node 309522793365457063020344327 true (.node 42312747132841149731129029642794668499033112605478854007962086657027182404998773866565303245459717783140855447132270093143072 true .nil .nil) (.node 1192806631344280265850752449842213330778932294776616662980212153237508756073926855498430178345019248741403 true .nil .nil)) (.node 755206519109536043918725406764816763170749229298073450247052413970694565787738979090939061737789602774948080687694236992885028131902542803358258202596067161114330503449769889967039524243218217440696081485206861598210490278329759834311740 true .nil .nil))))) (.node 12969537920655310420786409721652984264641805829819039929359 false (.node 479453345061662811548865435387116848662249417554592890903527873314063046935572 false (.node 67111938 true .nil (.node 824742774787 false (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil (.node 2773634595927732947845668871336459310697472790378051259741074615776570022526232867708147216511373476032662493844505916093471 true .nil .nil)) .nil)) (.node 244883043355651 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 4332903483518917907849414663 false (.node 3386372962046605501117992135232189434662843596669154905273621427966652594387438649212692362095295134067425987171357 false (.node 9506555123468511651804519637324114622667987019169717256297434040583636096722606542254812876612841128230120476 false (.node 365031702761767193777323474311893508716819750740565265541513292843742134118367700903733299559282888101551126534311765354383219745 false (.node 205767573717466539021796679508037247229895439238692487800801961743900665760286487430629747629281413144497785049295925388439801661757437863006720359323201817600295979611260632529030577150524419577966901819116708125162936590947734587 false (.node 34460753421396170103273548680061133568662251619801319560163152509563259040428093128557113377713985214031663894577397118000561833459827532668822765431452011498671806360971463362242435900624550501740930471213908894772095045199694541280435882011027292128017713406673988 false (.node 67111938 true .nil (.node 162816133409492137566907544919393617502665963667661590518439902750367323541784799076708947609873676497154480444888714515196917539507442723 true .nil .nil)) (.node 3607553 true (.node 68786588675 true .nil .nil) .nil)) (.node 21117164546 true (.node 1025 false (.node 67111938 true .nil (.node 48313488277890559767012453129971719337888791190082318626872048064924690 true .nil .nil)) .nil) .nil)) (.node 1848321 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050563580938 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 32371227798531 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 63466538134129104897557981023219338808936978911534181030066816570207541937593395146016031364169888849192933516065151768837152 false (.node 146221794018437751820327046649246265165557529774743170532291916239933415288503679465559345483380470810 false (.node 2975770964870300850159392777915250368054831425563390237945857723437109798764288750999765543494478601428664623966551278176862310810658 true .nil (.node 20882244610 true (.node 68786588675 true .nil .nil) .nil)) (.node 14992587778 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050564217866 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 11265 true (.node 41543446089725120676767245178889225 true (.node 1025 false (.node 37783544111994295563270 true (.node 41543446089725120676769444588073993 true (.node 309522793365457063020344327 true (.node 41543446089725120676772606120268809 true (.node 309522793365457063020344327 true (.node 102856590568728786910461425710996392212012517004258129152576528 true .nil .nil) (.node 1138133879542788 true (.node 309522793365457063020344327 true (.node 102856590568728786910469931731710043966633575663344657513843728 true .nil .nil) (.node 2826389015794026330908000313179724312480779 true .nil (.node 1050052936537740292 true (.node 68786588675 true .nil .nil) .nil))) .nil)) .nil) (.node 9294315896255433733 false (.node 23156566583251042732993536765790812027213581324 true .nil (.node 93265678117891 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162244579246716788480437831636538389830022728721 true .nil (.node 11265 true (.node 41543446089725120676776179952256009 false (.node 309522793365457063053888519 true .nil (.node 2234822938845219349524903746998050691638435316002465215679503 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) (.node 16224016333567732457332607362073725463648733557654940542417271274809059605426195473084951096927969575356547982836902820015012671618233435976924239384903890988747138244989838140588753115350952119337598660956688790634849252789979157135225196854309153836537218510481843689283706524090228357714222194327243841168718256326983469068782798669807398300550847998798939 true .nil .nil)) (.node 9268416624515222533 false (.node 23078505126759262985627703420447138211392654348 true .nil (.node 70447304883203 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162166517790225008733071998291194716014201801745 true .nil (.node 11265 true (.node 41543446089725120676772606120268809 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 12555736153409275775851801161985650591525402159387693288463 true .nil (.node 12722672461380426256407522441104985738977559009848987165688349387030450408467 true .nil .nil)) .nil) (.node 15839425234019542254140539816031935205935199519551639367683410960 true .nil .nil)) (.node 1138133883257860 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 2940268301980764635790393488008367456449062444184676673948165743080976899091 false (.node 78500461721098551909382 false (.node 265229855912313881796049209142506529727762367889318451585051390659823878869124595867251735 false (.node 33154017440578336261661398620240867881561256775988231803903650655816137251934153234157606424021900378447550880046072417502390872699279614940545260886342009617067781368132842541 false (.node 508402290308614034668408145246792520030476426918464655438487388823513979277347858629153409430666932511766958554707801136009097568773349966789970088518612967923189268043835164057631621036079269272374072778956635795847353338759147961943572588594127217161667650 false (.node 67111938 true .nil (.node 1309539723781047431474341953887800897278673571642381 false (.node 216679236331842734124578897816004501150499857698753997841161855631435898484196132934998593369009784983900755654149874658057384333831448542551623887599878167627099985309168615234246295538742868637535186027492330737187171809101737877189757429706366946727154894089912159038516992423545070692193354349503643460411357239686571970140108108523021757383010360518329933434004273889071043362081454777429432779744020005993 false (.node 67111938 true .nil (.node 36152444018331872392237335490094825532965862631228600660865140593509606791576535952995540634686505527795678857681047251999 true .nil .nil)) (.node 23667680258 true (.node 68786588675 true .nil .nil) .nil)) .nil)) (.node 1758209 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050563390474 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 10562747394 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213340109133652401603143265561747538502101764802404513808815712920558050894702214419317787 false (.node 67111938 true .nil (.node 19513662513808122746264069585320366881125387 true (.node 309522793365457063020344327 true .nil .nil) .nil)) (.node 11265 true (.node 56546008661856279049529690060931098194633978712522211252894846607814097939 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 102856590568728787604593049832585768537186290134570390012849168 true .nil (.node 3212859208199731694458914741927072755593542230835271445782364367202574229277982601939561449824803033679162434350962393598995763229204400943309634866663661714279465 true .nil .nil)) .nil) (.node 4552508393534421371433999618587238296416985319982509412928189085892632457294146457949723857400085415723513061842407766784129775972597482101755619576870 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 66185975804931 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213340196417737920182810797304176014651438166657572007062770768571691749029152356695376923 false (.node 2166905443809244587291682202979777858469546969966294754797449187922483293827556016507785841688 true .nil (.node 194023130006531 true .nil .nil)) (.node 11265 true (.node 18057088548901149374944586708467951014417180483532546031338850715560794660320104887397838056304181277870780551350960908585415389697889656937155761890945703391643957867418324059579895878719778314983984754948615838401094636093113804338749324736569478248008960803614405098975958372228545817366087455323584318389137087776148655164888772759614275209723868263740883035229278 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 53814540309507 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050561731594 true (.node 309522793365457063020344327 true .nil (.node 32240025922142893191069074767779359539505053800044074735277206562297117424204737422358 false (.node 80414463889763022328983522840157195812163857714382455407774460538593704806790923567941606538113945383494909692957 true .nil (.node 28097518594 true .nil .nil)) (.node 1133383412857723908 true (.node 68786588675 true .nil .nil) .nil))) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502864170037157705688154494012502404593003448166450265106 true (.node 309522793365457063020344327 true (.node 842601189939026222370948814519196044319697949494527460424500669457 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil) (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil (.node 2773634595927732947845668871336459310697472790378051259741074615776570022526232867708147216511373476032662493844505916093471 true .nil .nil))) .nil) (.node 1366086367706862223125340483226467294865080752016843899525434347411610149853910967317 true .nil (.node 3626514452020989584131588257847734507099972631621063319423690577125242434784365294886211260506299264056552338460 true .nil (.node 56204421205366473773923739719663367685963265374124220616811519860342093373257320221740088511085369425736216370338260805372122435295337250464340853913453781875640815581342145064285948445499350099347553847228151913561945244586129304459219083424595196751314394007421266471245564096810056 true .nil .nil)))) (.node 24028318276404416612767640515911793195329712782893530574438943772123519554943856482542899321102481055369329730784706510465100735865422883 false (.node 67111938 true .nil (.node 6881405762344284290516537861905358535962989960676243507949619313665218544098270728346217097130025593512987 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 3513033093056882192749908064951766018031286116360099486914711872880222635684404435591851454625669457366727483727598934783540616688549239072369350950802440979758543914 false (.node 146221794018437751820327046649246265165557529774743170532291916239933415288503679465559345483379862554 false (.node 44342442823503924163570892481733119011742344879558536975769068649964180570308696493502937905408123156855473279454578133187616 false (.node 2278281162111098594504000932791756236336179097844195009278060750578830439476336772313926318066100255348936057963806523155688487521375135174442689492020470570516778502845595244588513098506318958559402443077036290380019316342516645562867553497237089060805755803663651921980486 true .nil (.node 20613770242 true (.node 68786588675 true .nil .nil) .nil)) (.node 14808007682 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 41543446089725120676771368985111561 true .nil .nil) .nil)) .nil) .nil)) (.node 10864784386 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050562933770 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502864170037157705688154494012502404593003448166450265106 true .nil (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil .nil)) .nil) (.node 1366086367706862223125340483226467294865080752016843899525434347411610149853910967317 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 2152941596120985290234008908150460059395408510164065822898661283419488577759154818158351520991746420247899158148258586985142331945500427887773016945670514988187682882908896898093 false (.node 9506555123468511651804519637324114622667987019169717256297434040583636096722606542254812876612841128230726684 false (.node 365031702761767193777323474311893508716819750740565265541513292843742134118367700903733299559282888101551126534311765354384092193 false (.node 205767573717466539021796679508037247229895439238692487800801961743900665760286487430629747629281413144497785049295925388439801661757437863006720359323201817600295979611260632529030577150524419577966901819116708125162936590949002299 false (.node 2312622014694010269581450533167602124345189705887026461383528819575539450340859403543673837897588464626461823994904880665891656005246215353327584005443214362190802433712768842657710365883730474682463866226150126927650837383380153812331157466598077047707411318599456856738886 true .nil (.node 5155841 true .nil .nil)) (.node 29624480770 true .nil .nil)) (.node 2581505 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050565129226 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 38419112236035 true (.node 1025 false (.node 67111938 true .nil (.node 91166644686407485518177949918939839256818609831874778339028034420782160472681198091578621568805572779382732398569517857491440232460703299853961307090213110220676816587312826706868416373801642500993719188507132142648246076517073646684005437 true .nil .nil)) .nil) .nil)) .nil)))) .nil))))
def atlas44Trie_10 : WordTrie := (.node 4332903483518917907849414663 false (.node 79429525258575136764451306107302941063624068809140419135009626078642278024713641779189027310646955650485305162844381426017331397716485773559358124096673892368409404690648076310375414666631307081778 false (.node 4259167276194083859011952480601807450298873702345015386098133904123004383664251642152249990637811543675605085090658085234127953320994 true (.node 68786588675 true .nil .nil) (.node 11265 true (.node 41543446089725120676767245178889225 true (.node 309522793365457063020344327 true (.node 41543446089725120676769444588073993 true (.node 309522793365457063020344327 true (.node 41543446089725120676772606120268809 true (.node 309522793365457063020344327 true (.node 102856590568728786910461425710996392212012517004258129152576528 true .nil .nil) (.node 1138133880175620 true (.node 309522793365457063020344327 true (.node 102856590568728786910469931731710043966633575663344657513843728 true .nil .nil) (.node 2826389015794026330908000313179724312480779 true .nil (.node 1467822283942001668 true .nil .nil))) .nil)) .nil) (.node 9294315896255869957 false (.node 23156566583251042732993536765790812027213581324 true .nil (.node 128730113033219 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162244579246716788480437831636538389830022728721 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) (.node 9268416624515507205 false (.node 23078505126759262985627703420447138211392654348 true .nil (.node 93815501048835 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162166517790225008733071998291194716014201801745 true .nil (.node 11265 true (.node 41543446089725120676772606120268809 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 1767825106640897562898909393833828342069757699901552144169380661623920559328201273161620728336748066209380428941794064749017152826811184163 false (.node 78500461721098552153094 false (.node 265229855912313881796049209142506529727762367889318451585051390659823878869124595867636759 false (.node 33154017440578336261661398620240867881561256775988231803903650655816137251934153234157606424021900378447550880046072417502390872699279614940545260886342009617067781368133422125 false (.node 508402290308614034668408145246792520030476426918464655438487388823513979277347858629153409430666932511766958554707801136009097568773349966789970088518612967923189268043835164057631621036079269272374072778956635795847353338759147961943572588594127217161667650 false (.node 67111938 true .nil (.node 1309539723781047431474341953887800897278673572627469 false (.node 14541097402617492913754524310804143091096738482325035010578824571557665836093724434460741442592179475153838000691574974044619509454825279165095140452091510367856255628514994552823362789813301902366214094333683084484913655481642489363976133543154139362007882894414318852862207606240716546952789678744648476489235157053541560970344576000168707985257438194615573009951645791840419735324027105580662074012983393388484103275 true .nil (.node 33500593154 true .nil .nil)) .nil)) (.node 2464769 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050564854794 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 14472418306 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213340109133652401603143265561747538502101764802404513808815712920558050894702214419317787 false (.node 67111938 true .nil (.node 19513662513808122746264069585320366882589707 true .nil .nil)) (.node 11265 true (.node 56546008661856279049529690060931098194633978712522211252894846607814097939 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 87079851326467 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 14353365326583219957985960665927990853836348684152171012034827489606781320237738384750397535781869576807700368070400074948117994772133369139084209129481214695142893868278557941054175771396933530160179 true .nil (.node 11265 true (.node 18057088548901149374944586708467951014417180483532546031338850715560794660320104887397838056304181277870780551350960908585415389697889656937155761890945703391643957867418324059579895878719778314983984754948615838401094636093113804338749324736569478248008960803614405098975958372228545817366087455323584318389137087776148655164888772759614275209723868263740883035229278 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 66735798735875 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050562438154 true (.node 309522793365457063020344327 true .nil (.node 9924388290282757118292911388932735450916610358323937727917032093035958039911412191682468505216793745397018878919030003327220831394313999600464078688307652595167426512754772218135355977401512507739187 true .nil (.node 1596194392539575300 true .nil .nil))) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502864170037157705688154494012502404593003448166450265106 true (.node 309522793365457063020344327 true .nil .nil) (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil (.node 2773634595927732947845668871336459310697472790378051259741074615776570022526232867708147216511373476032662493844505916093471 true .nil .nil))) .nil) (.node 1366086367706862223125340483226467294865080752016843899525434347411610149853910967317 true .nil (.node 3626514452020989584131588257847734507099972631621063319423690577125242434784365294886211260506299264056552338460 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 2061172706225528451372341349733621668672626445047199666611339042585549050057889417704622019835751739020177995774865500366797182770819242531735721633329942850093284612786464314798136395369323464711631889734240680138435785567732794 false (.node 146221794018437751820327046649246265165557529774743170532291916239933415288503679465559345483380446234 false (.node 2975770964870300850159392777915250368054831425563390237945857723437109798764288750999765543494478601428664623966551278174800441248802 true .nil (.node 20664110082 true (.node 68786588675 true .nil .nil) .nil)) (.node 14858345474 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050564170762 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 1237340533802568822006778282731691201104572270511336629618181585935871119807608800406582244983148268207324336950906295189441658717562267921856929181402333183345893904532738488369622233318662552929826207822265936407896118370417045685934832701 false (.node 77877699571454047451582624868959146988896149661038323763588579660461146904351592794151427085212394522473263479837 true (.node 68786588675 true .nil .nil) (.node 42405294920707 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 4259167276194083859011952480601807450298873702345015386098133904123004383664251642152249990637811543675605085090658085291860703640610 true .nil (.node 11265 true (.node 41543446089725120676767245178889225 true (.node 309522793365457063020344327 true (.node 41543446089725120676769444588073993 true (.node 309522793365457063020344327 true (.node 41543446089725120676772606120268809 true (.node 309522793365457063020344327 true (.node 102856590568728786910461425710996392212012517004258129152576528 true .nil .nil) (.node 1138133881076740 true (.node 309522793365457063020344327 true (.node 102856590568728786910469931731710043966633575663344657513843728 true .nil .nil) (.node 2826389015794026330908000313179724312480779 true .nil .nil)) .nil)) .nil) (.node 9294315896256502789 false (.node 23156566583251042732993536765790812027213581324 true .nil (.node 179727347823619 true (.node 68786588675 true .nil .nil) .nil)) .nil)) .nil) (.node 9268416624515943429 false (.node 23078505126759262985627703420447138211392654348 true .nil (.node 129279935964163 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162166517790225008733071998291194716014201801745 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 13718846725241545440258453389497865376618264591850314144075946588720702668966402392580185922090614756378 false (.node 146221794018437751820327046649246265165557529774743170532291916239933415288503679465559345483379465242 false (.node 44342442823503924163570892481733119011742344879558536975769068649964180570308696493502937905408123156855473279454578132603936 false (.node 278110493421764965149414176366181181193381237529808961093513275217142387631388766151602333748303253826774421138159975971153379824386613180473961119631405098940036438335643950755433727845009638496020806039677281540529701701967363960310980651518199348242890112751909618757 false (.node 2352757983339109792358678730619772455042354439905054263376999297704697255570137488552606530754678806939346920264483692044748397575734760660689899963014934594447677809261287794117288365919912212358694659292558170758000185003040998618801413109626886167305101942583515714939009666195130678352650503259182820295931971021175832507762306569307466403216274160812602397789 true .nil (.node 2952193 true (.node 68786588675 true .nil .nil) .nil)) (.node 14757667842 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 14353365326583219957985960665927990853836348684152171012034827489606781320237738384750397535781869582856815653798417428290819466644304957693943416443521859185164727220804821351828213436425563734543411 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 10814446594 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 41543446089725120676771368985111561 true (.node 309522793365457063020344327 true (.node 41543446089725120676774667956251657 true .nil .nil) .nil) .nil) .nil)) .nil) .nil)) (.node 8230364162 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050562079754 true (.node 309522793365457063020344327 true .nil (.node 32240025922142893191069074767779359539505053800044074735277206562297117424204738044950 false (.node 80414463889763022328983522840157195812163857714382455407774460538593704806790923567941606538113945383494909692957 true .nil (.node 34222124034 true .nil .nil)) (.node 1379988620345066500 true .nil .nil))) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502864170037157705688154494012502404593003448166450265106 true (.node 309522793365457063020344327 true (.node 842601189939026222370948814519196044319697949494527460424500669457 true .nil .nil) .nil) (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil (.node 2773634595927732947845668871336459310697472790378051259741074615776570022526232867708147216511373476032662493844505916093471 true .nil .nil))) .nil) (.node 1366086367706862223125340483226467294865080752016843899525434347411610149853910967317 true .nil (.node 3626514452020989584131588257847734507099972631621063319423690577125242434784365294886211260506299264056552338460 true .nil (.node 56204421205366473773923739719663367685963265374124220616811519860342093373257320221740088511085369425736216370338260805372122435295337250464340853913453781875640815581342145064285948445499350099347553847228151913561945244586129304459219083424595196751314394007421266471245564096810056 true .nil .nil)))) (.node 1612513143359938403465564250983214365541507130306263562739631374168011951011902326000368402678804192215698253948295484284363823731729803893541925 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 976040519987109229419218013972849149599033052802891142384561607329409797034637955314311607909326348988045942039894005508529181862181709674403617824930970482150931249417310798791118378653532515845876787 false (.node 78500461721098552538118 false (.node 265229855912313881796049209142506529727762367889318451585051390659823878869124595868216343 false (.node 33154017440578336261661398620240867881561256775988231803903650655816137251934153234157606424021900378447550880046072417502390872699279614940545260886342009617067781368134263853 false (.node 34118300157609297281053487315859245662942518389277183650628310542272319637422355725435082588618944603229347221341522386175480031505541389745712619234463559132993671035413280063161288618209782774819130607249102933521051799970733589333948388522091234615200815974976580 true .nil (.node 3449857 true (.node 68786588675 true .nil .nil) .nil)) (.node 20261399554 true (.node 1025 false (.node 67111938 true .nil (.node 4413140138956527391630534111585680183011389521673229225973881172323805389797869524157846593588708200998307169510099998 true .nil .nil)) .nil) .nil)) (.node 119107876144131 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 87629674257411 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050563423242 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 1120816995990923312321593857107851611198551895234229741170827310103575183631445913501096964275211693898735681000556138777928987009681769824938748802570153417897464861787885859780319498390926557228465988980827152823811168082844278301636795129556472048588605677083120863806889885916251100834890 false (.node 9812778488619352579376080209105923311503337749829190066180385815245082935651714188753814799973249965862431772 true .nil (.node 20714447874 true (.node 68786588675 true .nil .nil) .nil)) (.node 22636102827792255237181642125897503710342831837350925 false (.node 9506555123468511651804519637324114622667987019169717256297434040583636096722606542254812876612841128229708828 false (.node 365031702761767193777323474311893508716819750740565265541513292843742134118367700903733299559282888101551126534311765354382613537 false (.node 205767573717466539021796679508037247229895439238692487800801961743900665760286487430629747629281413144497785049295925388439801661757437863006720359323201817600295979611260632529030577150524419577966901819116708125162936590946862139 false (.node 34460753421396170103273548680061133568662251619801319560163152509563259040428093128557113377713985214031663894577397118000561833459827532668822765431452011498671806360971463362242435900624550501740930471213908894772095045199694541280435882011027292128017713406673988 false (.node 67111938 true .nil (.node 162816133409492137566907544919393617502665963667661590518439902750367323541784799076708947609873676497154480444888714515196917539505894435 true (.node 68786588675 true .nil .nil) .nil)) (.node 2569217 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 15110048770 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162094032541170731028384889612740734378498329617 true .nil (.node 11265 true (.node 41543446089725120676769444588073993 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 1342465 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050562542602 true (.node 309522793365457063020344327 true .nil (.node 9924388290282757118292911388932735450916610358323937727917032093035958039911412252203950022878713815457624472739620807929700350829240081569042747609736293614882925645067739721365780256382105619008563 true .nil (.node 1666010771174095876 true .nil .nil))) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502864170037157705688154494012502404593003448166450265106 true (.node 309522793365457063020344327 true .nil .nil) (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil (.node 2773634595927732947845668871336459310697472790378051259741074615776570022526232867708147216511373476032662493844505916093471 true .nil .nil))) .nil) (.node 1366086367706862223125340483226467294865080752016843899525434347411610149853910967317 true .nil (.node 3626514452020989584131588257847734507099972631621063319423690577125242434784365294886211260506299264056552338460 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 25360985443331 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 63466538134129104897557981023219338808936978911534181030066816570207541937593395146016031364169888849192933516065151768431648 false (.node 146221794018437751820327046649246265165557529774743170532291916239933415288503679465559345483379876890 false (.node 44342442823503924163570892481733119011742344879558536975769068649964180570308696493502937905408123156855473279454578133212192 false (.node 2278281162111098594504000932791756236336179097844195009278060750578830439476336772313926318066100255348936057963806523155688487521375135174442689492020470570516778502845595244588513098506318958559402443077036290380019316342516645562867553497237089060805755803663652207240262 true .nil (.node 20831904770 true (.node 68786588675 true .nil .nil) .nil)) (.node 14942249986 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 41543446089725120676771368985111561 true .nil .nil) .nil)) .nil) .nil)) (.node 10948684802 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050562964490 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502864170037157705688154494012502404593003448166450265106 true .nil (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil .nil)) .nil) (.node 1366086367706862223125340483226467294865080752016843899525434347411610149853910967317 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 11265 true (.node 41543446089725120676767245178889225 true (.node 1025 false (.node 37783544111994295563270 true (.node 41543446089725120676769444588073993 true (.node 309522793365457063020344327 true (.node 41543446089725120676772606120268809 true (.node 309522793365457063020344327 true (.node 102856590568728786910461425710996392212012517004258129152576528 true .nil .nil) (.node 1138133879106564 true (.node 309522793365457063020344327 true (.node 102856590568728786910469931731710043966633575663344657513843728 true .nil .nil) (.node 2826389015794026330908000313179724312480779 true .nil (.node 759528285710472196 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 102856590568728786910469931731710043966633575663344657513843728 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil) (.node 9294315896255149061 false (.node 23156566583251042732993536765790812027213581324 true .nil (.node 69897481952259 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162244579246716788480437831636538389830022728721 true .nil (.node 11265 true (.node 41543446089725120676776179952256009 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 186520876920946104499626281052382771026558523483172735076310536473591492625109019003926 true .nil (.node 217584607805276751466543833120889886475707965414684802834586319267434530472990682909718 true .nil .nil))) (.node 2234822938845219349524903746998050691638435316002465215679503 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) (.node 241756682598110026975461950333024940843116247022970624900121558827296787581238083140327797784328007330843031150652510225996563905749223172320786705388186737727331194951978894182872073581083895554208735539863836625737685751765655832517522526596622971244710959650305564541871942938718622292790147577632126825581763033970944122504931668487301443524551769 false (.node 2278281162111098594504000932791756236336179097844195009278060750578830439476336772313926318066100255348936057963806523155688487521375135174442689492020470570516778502845595244588513098506318958559402443077036290380019316342516645562867553497237089060805755803663652425374790 true .nil (.node 20999701506 true (.node 68786588675 true .nil .nil) .nil)) .nil)) (.node 9268416624515062789 false (.node 23078505126759262985627703420447138211392654348 true .nil (.node 55326687620099 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162166517790225008733071998291194716014201801745 true .nil (.node 11265 true (.node 41543446089725120676772606120268809 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 12555736153409275775851801161985650591525402159387693288463 true .nil (.node 12722672461380426256407522441104985738977559009848987165688349387030450408467 true .nil .nil)) .nil) (.node 15839425234019542254140539816031935205935199519551639367683410960 true .nil .nil)) (.node 1138133881654276 true (.node 309522793365457063020344327 true (.node 102856590568728786910469931731710043966633575663344657513843728 true .nil .nil) (.node 2826389015794026330908000313179724312480779 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 495998698453268127270675593321084062449754249923313080430635365859967515697298742120121203966609350744551360984022787411972093967792840022760760675955499419371637738684318960939565802797985054085156770827559200626215956220454490188173539725175008928404074139159619 false (.node 78500461721098553117702 false (.node 265229855912313881796049209142506529727762367889318451585051390659823878869124595869058071 false (.node 33154017440578336261661398620240867881561256775988231803903650655816137251934153234157606424021900378447550880046072417502390872699279614940545260886342009617067781368135463981 false (.node 34118300157609297281053487315859245662942518389277183650628310542272319637422355725435082588618944603229347221341522386175480031505541389745712619234463559132993671035413280063161288618209782774819130607249102933521051799970733589333948388522091234615200815974976580 true .nil (.node 4914177 true .nil .nil)) (.node 28332440578 true .nil .nil)) (.node 166531211512835 true (.node 68786588675 true .nil .nil) .nil)) (.node 119657699075075 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050564887562 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 23779472761859 false (.node 2535610723249824260056460299272 true .nil (.node 502785 true (.node 309522793365457063020344327 true .nil (.node 302343506289607684 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 11292275633250903951365134764611126528774562008341335833385408364434231667258524799572076337410500210475244679070609720989339180494354906618037895144613668491448675747687552698575713516731331969078365545875089259746402450997010314018506403423419226974130569496458468240964501722225909028478099783399924958759542936459825997446825423797128461379922256404963568494255876025876035670374609368952719743223847898805057022440892037152246758919522762694881426515414345148494975874001156559823996 true (.node 309522793365457063020344327 true (.node 42312747132841149731125670025681451707031087938742173105533095273636234914850488960075651460330870528358910734920747466099744 true .nil .nil) (.node 43085001768580561259934159648850953 false (.node 345562272400737820712437473134159468382854862188370197254869141522249903723544078978338504803827200164790635957256690584711747579968608076345560328876754831335754794 true .nil (.node 19513662513808122746264069420917952726002699 true (.node 309522793365457063020344327 true .nil .nil) .nil)) (.node 1502729854666503172 true .nil .nil))) (.node 6119849762903082262492099610191873897792638118272170526266362520061599084383206251177625559091728044733311633947934806885469580659837986374406174281732987860414706347974152617276871726892384422695132116627912510153360784109141845878000284098217832441826410259948122365568374844853729149730046533377503553271088975695077060763990014748341327021021457180018325428717275029720289992450096226357448610760145607784 true (.node 309522793365457063020344327 true (.node 42312747132841149731125670025681451707031087938742173105533095273636234914850488960075651460330870528358910734920747466099744 true .nil .nil) (.node 43085001768580561259934159648850953 false (.node 1122581694110335241894911993926075522342324075041805 false (.node 80414463889763022328983522840157195812163857714382455407774460538593704806790923567941606538113945383494909692957 true .nil (.node 31268881410 true .nil .nil)) (.node 19513662513808122746264069420917952724671499 true (.node 309522793365457063020344327 true (.node 42312747132841149731129029642794668499033112605478854007962086657027182404998773866565303245459717783140855447132270093143072 true .nil .nil) (.node 1192806631344280265850752449842213330778932294776616662980212153237508756073926855498430178345019248741403 true .nil .nil)) .nil)) (.node 1077078657990730756 true (.node 68786588675 true .nil .nil) .nil))) (.node 53373162672126219938833604173469944801863439766653062554638062394587172272171798059746191185051291445102946033268721349195413402738315448441396983645137315138737620185656609103880861090136833391220798077535999150131310286462580562945187204528216604807074799856319763301857711427373605098815300832947864790687919163841901650 true (.node 309522793365457063020344327 true (.node 1532682635914218230702503446341208368455799900278359054 false (.node 22768661733507025340274996671607611457970615701121259141881341756036697991450524693 true .nil (.node 48313488277890559767012453442219936129250074166006222639785078717156370 true .nil .nil)) .nil) (.node 43085001768580561259934159648850953 false (.node 1122581694110335241894911993926075522342324074132493 false (.node 80414463889763022328983522840157195812163857714382455407774460538593704806790923567941606538113945383494909692957 true .nil (.node 22274962434 true (.node 68786588675 true .nil .nil) .nil)) (.node 19513662513808122746264069420917952723762187 true (.node 309522793365457063020344327 true (.node 42312747132841149731129029642794668499033112605478854007962086657027182404998773866565303245459717783140855447132270093143072 true .nil .nil) (.node 1192806631344280265850752449842213330778932294776616662980212153237508756073926855498430178345019248741403 true .nil (.node 1495973493018539012 true .nil .nil))) .nil)) (.node 788805257103885316 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil))) (.node 6823312273513475951549385922136388209903383415601558450932204958872741564616952001031645862145892964385489664489147681850385647652548355811857722380817872824860508176878052435334784759002012855159692167695951478822288231414795322 true (.node 309522793365457063020344327 true (.node 156294531131259660546703060849653177228231683545923091830362086386561643359406541228696567292397288907329627238644333435734870975636933831078164023915120548722431699257338700648879459177795383131081554127372419745600151392848317769917656489010727754827227274153649043845594200973002835570019192418376339900339633857939606075604313485926756999249758449797020004588233215425201372673506727107689966428519653039886663059781995899256439395031238286577561113895674879972490036696859548525336218724705106274430686365983803294885668806944133675574598379010813751868572327939809546790747500363044899766238963766063367096199418484522853292682831203492 true .nil .nil) .nil) .nil)))))))))))))) .nil)
def atlas44Trie_11 : WordTrie := (.node 4332903483518917907849414663 false (.node 6823312273513475951549385922136388209903383415601558450932204958872741564616952001031645862145892964385489664489147681850385647652548355811857722380817872824860508176878052435334784759002012855159692167695951478822288231414795322 false (.node 1897369202515667509293115063327977657607146713163557421554381779254165457963320341 false (.node 41415954426169310573231990332001462698773349440891723392053503185787922 false (.node 17799274329159068218763142113652027322612361771002239020111798208800990950980556303245490098756633 true .nil (.node 177940339403779 true (.node 68786588675 true .nil .nil) .nil)) (.node 48313488277890559767012453442219936129250074166006222639785078717156370 true .nil .nil)) (.node 43085001768580561259934159648850953 false (.node 1122581694110335241894911993926075522342324073491469 false (.node 80414463889763022328983522840157195812163857714382455407774460538593704806790923567941606538113945383494909692957 true .nil (.node 15932265474 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050564504586 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 19513662513808122746264069420917952723121163 true (.node 309522793365457063020344327 true (.node 42312747132841149731129029642794668499033112605478854007962086657027182404998773866565303245459717783140855447132270093143072 true .nil .nil) (.node 1192806631344280265850752449842213330778932294776616662980212153237508756073926855498430178345019248741403 true .nil (.node 1070322296342766596 true (.node 68786588675 true .nil .nil) .nil))) .nil)) (.node 595121194334256132 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 42312747132841149731125670025681451707031087938742173105533095273636234914850488960075651460330870528358910734920747466099744 true .nil .nil) .nil)) .nil) .nil))) (.node 5615276213239822614998421573498233608949246579099272157306143723033252432634365198798561560788372513446390455692822129215434450466737573593181192824188367736527149447437590535129632247727901458323973027806904713227781720424277734216534713962398406935816144195947995365885769963514192825811634081443323214528169851011102166868458749426815494214200067973711826358494157918 true .nil (.node 13455210751146370447431960833868629844873637656472695742696449924600463077228682859166739103167764232510835674722834849863562272 true (.node 309522793365457063020344327 true (.node 1532682635914218230702503446341208368455799900278359054 false (.node 41415954426169310573231990332001462698773349440891723392053503185163282 false (.node 265229855912313881796049209142506529727762367889318451585051390659823878869124595868369943 false (.node 494033358105694297874888757172835884713549267887893793045038739678504128037902015956604576468794053471796972752303964160441196454738707679474055037319172634020884220971 false (.node 508460663407244521866649777577490624187506890426770991764915866957746880391651197701645186060017691357494470274143497791381806510837576826758544867267336905362245318323470570593883051713748685071583101286928781449341094996788040890063278519146448475087965250 true .nil (.node 248731904558083 true .nil .nil)) (.node 21654115330 true (.node 1025 false (.node 67111938 true .nil (.node 4413140138956527391630534111585680183011389521673229225973881172323805389797869524157846593588708200998307169510099998 true .nil .nil)) .nil) .nil)) (.node 127218032860163 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 48313488277890559767012453442219936129250074166006222639785078717156370 true .nil .nil)) .nil) (.node 43085001768580561259934159648850953 false (.node 1122581694110335241894911993926075522342324073055245 false (.node 80414463889763022328983522840157195812163857714382455407774460538593704806790923567941606538113945383494909692957 true .nil (.node 11636657154 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050563173386 true (.node 309522793365457063020344327 true (.node 42312747132841149731125670025681451707031087938742173105533095273636234914850488960075651460330870528358910734920747466099744 true .nil .nil) (.node 480413823159678178892568867918541427350984267454687719266223244237352010429460 true .nil .nil)) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502864170037157705688154494012502404593003448166450265106 true .nil (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil .nil)) .nil) (.node 1366086367706862223125340483226467294865080752016843899525434347411610149853910967317 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19513662513808122746264069420917952722684939 true (.node 309522793365457063020344327 true (.node 42312747132841149731129029642794668499033112605478854007962086657027182404998773866565303245459717783140855447132270093143072 true .nil .nil) (.node 1192806631344280265850752449842213330778932294776616662980212153237508756073926855498430178345019248741403 true .nil (.node 782048895455921156 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 42312747132841149731129029642794668499033112605478854007962086657027182404998773866565303245459717783140855447132270093143072 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 470126922896167940 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 42312747132841149731125670025681451707031087938742173105533095273636234914850488960075651460330870528358910734920747466099744 true .nil .nil) .nil)) .nil) .nil))) (.node 359203856834010116 true (.node 309522793365457063020344327 true (.node 1532682635914218230702503446341208368455799900278359054 false (.node 41415954426169310573231990332001462698773349440891723392053503184735250 false (.node 265229855912313881796049209142506529727762367889318451585051390659823878869124595867745303 false (.node 494033358105694297874888757172835884713549267887893793045038739678504128037902015956604576468794053471796972752303964160441196454738707679474055037319172634020883325995 false (.node 7576654306162067083517458700798312189988894617956444498373804494108958250159788097465711624324585368595934961350910332670536734325253618162252677489330424448285182093433597245721266444232295231097684819801580629487948045086682452113379217969573266496 false (.node 67111938 true .nil (.node 1309539723781047431474341953887800897278675217050637 false (.node 3264659490723815923224897182249416654160504784959511304788091917242993699421005579516639957964330694167767488322297788027004275463816093242488525889686744049175819689815279649557668584863811768600372405623048927661039801990497947143339424922165690013906846037710273063379159354848818949548062025014075096513466518399129882995349478943200089907551194900047665588899409487901915551765795334160468339068007 true .nil (.node 36034352130 true .nil .nil)) .nil)) (.node 176978149274627 true (.node 68786588675 true .nil .nil) .nil)) (.node 15462427650 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213340109133652401603143265561747538502101764802404513808815712920558050894702214419317787 false (.node 67111938 true .nil (.node 19513662513808122746264069585320366882987019 true .nil .nil)) (.node 11265 true (.node 56546008661856279049529690060931098194633978712522211252894846607814097939 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 92303420871683 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 14353365326583219957985960665927990853836348684152171012034827489606781320237738384750397535781869578960775300278677438002299874591041900658610367664987206801760834553076041527939850194542717162228787 true .nil (.node 11265 true (.node 17089982466867630711754478937968540380206604949032069759265691623420172024761903011485984149734425 false (.node 309522793365457063053888519 true .nil (.node 27979586363743707148495685064898185063554276439602765417530305948938460384020368393010933350876482983187013046322348183754114308194233258005811369242382975119702795277652805644338837320843378683104396140183013375463953297928225394430343230363114224459189313 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 48313488277890559767012453442219936129250074166006222639785078717156370 true .nil .nil)) .nil) (.node 43085001768580561259934159648850953 false (.node 1122581694110335241894911993926075522342324072766477 false (.node 80414463889763022328983522840157195812163857714382455407774460538593704806790923567941606538113945383494909692957 true .nil (.node 8750539778 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050562264074 true (.node 309522793365457063020344327 true (.node 42312747132841149731125670025681451707031087938742173105533095273636234914850488960075651460330870528358910734920747466099744 true .nil .nil) (.node 480413823159678178892568867918541427350984267454687719266223244237352008803348 true (.node 309522793365457063020344327 true (.node 42312747132841149731129029642794668499033112605478854007962086657027182404998773866565303245459717783140855447132270093143072 true .nil .nil) (.node 1192806631344280265850752449842213330778932294776616662980212153237508756073926855498430178345019248741403 true .nil .nil)) (.node 1488091231480505348 true .nil .nil))) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502864170037157705688154494012502404593003448166450265106 true (.node 309522793365457063020344327 true (.node 842601189939026222370948814519196044319697949494527460424500669457 true .nil .nil) .nil) (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil (.node 2773634595927732947845668871336459310697472790378051259741074615776570022526232867708147216511373476032662493844505916093471 true .nil (.node 151580405040558289851481991786440086146298199493622428945203656560057636895727486244726699683056989788925335084467677949896297934695006746018360385564158569167733047342049019218243812522390924977702667124579860169411065602446010092603 true .nil .nil)))) .nil) (.node 1366086367706862223125340483226467294865080752016843899525434347411610149853910967317 true .nil (.node 3626514452020989584131588257847734507099972631621063319423690577125242434784365294886211260506299264056552338460 true .nil (.node 2720709839233597271080863592444125164664809000956877380128534197729627409531666192118986306346033633924978744318662542476791183593519116260238739732676468330652713 true (.node 309522793365457063020344327 true .nil .nil) (.node 755206519109536043918725406764816763170749229298073450247052413970694565787738979090939061737789602774948080687694236992885028131902542803358258202596067161114330503449769889967039524243218217440696081485206861598210490278329759834311740 true .nil (.node 617917318505480903780793757738950940890563125225927107386617711018373930595930670599380692553723111612349445844001144088714057048173423052455577741613917033652318904434650087515748974474257690156476247621130134262305214221129915939109212996087901962292521077826 true .nil .nil)))))) (.node 1612513143359938403465564250983214365541507130306263604753498386066787480298594649443792974365339811575633423318692252218478131350549368926112805 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19513662513808122746264069420917952722396171 true (.node 309522793365457063020344327 true (.node 42312747132841149731129029642794668499033112605478854007962086657027182404998773866565303245459717783140855447132270093143072 true .nil .nil) (.node 1192806631344280265850752449842213330778932294776616662980212153237508756073926855498430178345019248741403 true .nil (.node 588364832686291972 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 42312747132841149731129029642794668499033112605478854007962086657027182404998773866565303245459717783140855447132270093143072 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 402561519189912580 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 1532682635914218230702503446341208368455799900278359054 false (.node 22768661733507025340274996671607611457970615701121259141881341756073857911845192725 true .nil (.node 48313488277890559767012453442219936129250074166006222639785078717156370 true .nil .nil)) .nil) .nil)) .nil) .nil))) (.node 1293989119934463014220397716227326610879982749154836456974345030581813525232850045973 false (.node 2949438853253105482913658747713569528008116404866660496498740408331699212721618007975227718583789252564457365871806720642951857355810 false (.node 149260179991236056180654513065417193275676508848048450558255905227643501233028093247051301110341678455500488111974442796862089521884575119451963046237378402709517324666328925771513123105557553 false (.node 3057713525324045100221172270755590540088820923149831027820729565966657616364098091831872448241751438191787082590194723872263468907757437198094383528826569497284661080025278671215315429578952494184437410075057599593335227449 false (.node 9196189238151866301603119054242410679028318806739295246 false (.node 4310958249207628845648373705922283402925503533849794176797736937638329280363191553109396475276746080566521869525808059538127713735966831424857675403816982399161298009309678597685235461069060252142705059658288117830000663715627029207382607436987420138874992424333015467370443404208208663731541893627024725013158167376168184500789759105170898694178866266 false (.node 67111938 true .nil (.node 833754394640044912719144788568405019217945095963175971317810201309185896138045829211282726012741535501664620815828374085635564158397395332883425736644363683064351608957806049045739444824972992237878889365749531076231966736283781246414322989907293704439702632036697153228027018343244453957963359931219562436548095416378275511152368043366586667111142882687497400767598576840380647679202522509481353734735129859019504697905811153005636714146884508092447005792824277485898609245503360177674823941036046507516075383496061728499302273927437358896325654195745550372687908477835309056500335360107289256743799554561152968569827880018015882757804639280138672032986097240289983769432523647625182636096197782199624117204614553165055188937553386937799966902039231911392730536394470548465824828616 true .nil .nil)) (.node 2829313 true (.node 68786588675 true .nil .nil) .nil)) (.node 159855923313116141537395256696159868704505766924 false (.node 64245541345972698052194360926873085823135444788446371453818316959756767987766283885551438659768314858583987523603839439307136407618852588390939811815828330566584514160292760500712027782586737354856061083268343248591622620199452682068713165951038408703001153456472996172107578351765070161357127361795231908119945696747354909472275647231283954776 false (.node 67111938 true .nil (.node 185130665162357413482206955583554423942592736188212037288860534480591434589157502179919740029121818625604727518625030954354651981574296855744471587500311341276064193627823731897500799367289398920554061656146615513588813114920648244564926501266208367443096096617143119250332282169040077949813380987596494942078240007013428065423133732160017409523192554383511478343936653393625654535131735877423280411418354088152579068605108840691787828525901292513393544351907972489991376896645717091575173513056263281622917200687439396508173899851963735629957428145216684549034531194189167572466150127516053602471597682320979901611147420672469207162983911328430257182035126513580825198434064429222532726339686562384783494081223500131893534544787495532013866732864468914157281374899396 true .nil .nil)) (.node 190036880184323 true .nil .nil)) .nil)) (.node 14103262210 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 25633930610551271041333605284548733471273719605927256260365123204808956099521769840654543539405849 false (.node 67111938 true .nil (.node 733258677752893755169440715151399564389986526910029187503284964836701663088498871726652621763118285863006013433106694977106914272592313954365436382958631 true .nil .nil)) (.node 11265 true (.node 842601189939026222370948814519196044319697949494527460424500669457 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 85292859673603 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 119760165075853349704545957654125809149115574025695083647210913642874956541729763334605619464724306538200608652304371673830874656741819261595024519388071760392825617273469165771082043451695659504468782174682985926802168012878415439014565623906721344226081707584796617345815725215533343447190603 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 57938447221763 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 19181584157976286486223062017354293458708596382674659027698383167692693851771432800121082115754661207396188533239071042248806313985910419846200601638 true (.node 309522793365457063020344327 true (.node 42312747132841149731125670025681451707031087938742173105533095273636234914850488960075651460330870528358910734920747466099744 true .nil .nil) (.node 480413823159678178892568867918541427350984267454687719266223244237352009757716 true .nil (.node 1557908297309780996 true .nil .nil))) (.node 11265 true (.node 56546008661856279049529690060931098194633978712522211252894846607814097939 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 102856590568728787604593049832585768537186290134570390012849168 true (.node 309522793365457063020344327 true (.node 12555736153409275745911502085687980105413309225487695332367 true .nil .nil) .nil) (.node 716050539963602529147637017997055319879768238452610030548419473153674195123237436231633192562864896898557163928933673770852868702150749587739255135158078188858528368259709578365364282607327561645106 true .nil (.node 2050496084286824030465089984831091667234696608548526193687673442937727948164175926518307446642201882824929314967586702080112693299789237412217248975403644032049185448328707888578909773739377966207043117455364022444210673169465 true .nil .nil))) .nil) (.node 892386527127563125095702621962678545876802627691266830254242616073705484932502351985909436321510694230512866087309861148450894349310284867771668057025583494363958154374653006586128890927 true .nil (.node 2467188684075949432822557951998353444548183652383598616038867287664134760878021688994308097697966062187646420102784423182799629941429645849113760100005206704679459822707504395155140881796779939168999884990994986038 true .nil .nil))) (.node 357161384631723800450683643760956339383262683715973091761976754305965644241403031035007488958205265317569750668352254528626625569 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 815907066716608349379626512119517745698622802310907315387712285558001984589468373869815155843972438039296379125929878955452575603221762940254807128425196451006163463448565195486243234863 false (.node 1645675100660548344587647565659743908798579798468105296636425909961761674448192002395270733543233148585545367565357316772838057190743246067649688631385829500726619178430335308833734209232501296810537509412130898515426460370057664273468 false (.node 1257435037209348570842736734951663831682181006758944129941837127842379165898435248320316540722584411784860110561802967719072320912779194227843834805735539446005234948599354990512995435095777418457115141149379994799154477445740631093346128347623085248979139880497972201414708542425680969 false (.node 25927928909507891354362202275182800625048511149415775104743307240392293904494720794498510016133781890868887270530847241523398656406003887907974555690101901715300646001768058761737682358755507168389479154432779444934921315263196360428279820668258796990073574832145009068961512922710993292055880674269086082190230422609 false (.node 9196189238151866301603119054242410679028318810313749518 false (.node 36839067161393893778282503380620767790888707854449134545974349018788848189235836130751219984982613202659454239921665314321131122916586593311277956914966687357079781325898471611522889238569294084673875615240638492336914974799161244965674653480990085572703135577113755825005875801962015377260896619134235255322106743606964693317190535859892772048889938634353881706442542841844944446256117038266622091492205034824429476889382845959450471044420209778 true .nil (.node 3931137 true .nil .nil)) (.node 318714938689425029017840599278985100381941974732796898456186590446442037132938499453027500141601952160187722291738678171866463035383468786342250951428918056791192312800691693719458873266017236565491520840482609937677331442132020438508792607226843733734143308500725450669050993299990345433130353322215590025209657820262893145987497535416939363233820164651411544541021648379111045806283992378455951427431499442122884666706828423182173937889327760384014287658107607708286145949221131390076 true .nil .nil)) (.node 19355302914 true (.node 1025 false (.node 67111938 true .nil (.node 979913958633399893389922330336088663947978459355820303731266409649387506080574599224038243048720698394 true .nil .nil)) .nil) .nil)) (.node 114571652371459 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 73196536996867 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 10740463066117112861662757609855720398191684765860564593076042584188969908391972381125890425328619453974084067127072175993782882616729122980047039648864326975023682313873219536725291416275246422846705617639747768231123678431375331299337049864532034624 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 842601189939026222370948814519196044319697949494527460424500669457 true (.node 309522793365457063020344327 true (.node 12555736153409275745911502085687980105413309225487695332367 true .nil .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 8278992972060805737827970755828049753072857108328681969875444383499345723890594419455797012409586341921524844927806308436114833537996784864644816998733367355817660673997447675640418362834378535269016665466167606726108212919717654152886864666035007637878881364093880756310579022919 false (.node 13701867021357966678088059927960030422616609897511239757085482406822132849181774423616956504445323570434863668820403950717451332008547641453588514268537203871833104501949952000160695279836221965280370192427564725851155416300422120668282995095318471110930884624016915822350541032236790786918858104030133574837449368310496150559828 false (.node 10662501545446105552327794891791985888477305622962480102128782163750509356298696342884608573752439745260918876229323330723306990591499194974007791890179836095110894003524840472032526655487621196476221221449143953964650940550495458675098954959800645950702353720600341846784503516377956264469190885521691934773924993338458193696564949676938031310108776042695328787596269816861379681 true .nil (.node 157596370725891 true (.node 68786588675 true .nil .nil) .nil)) (.node 96839611065347 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 89615194800833990591097990986527157022452497578286694558551972849651659140257866804190929233439527902058132429551780046291692320592217069025093051176057354482489189180217574497015328538690182591031549331091091502224281636802691779728343971275041927800972219625562293063237084928484018118844273313908428097315440871398572438241329172141329265752 true .nil (.node 11265 true (.node 12555736153409275745911502085687980105413309225487695332367 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 38083839493294090241072573957340568954164340592917230072109388076720727978302575190916786035751879566218764532589943466089334573559637232986305090004143039340130231037046895689904699137451470513576130035628660247162251190297827822419694941658937874298316711893935912194672523889409461063452625995 false (.node 149260179991236056180654513065417193275676508848048450558255905227643501233028093247051301110341678455500488111974442796862089521884575119451963046237378402709517324666328925771513123106133041 false (.node 153548631009015111499039164398068843633303306107497378421953454198388125227359804981594715408230371528337208798849553454423377099594140401042067085372075569887113877235655392465840426298358062021917093032376358762022106849568627848362003615103454847132315008455692570691249688343624 true .nil (.node 19858686978 true (.node 68786588675 true .nil .nil) .nil)) (.node 117183411979267 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 1340093011998639584343075025436149456220380783774693990180941371529673640372769119519811908435570057894998491366322113530517413784289701002500907646708216709630896864518458765477829306994255487919966712402910640375322793243925435806188883206494063115908833785964073034491733257408390313409170032664862668489507826367427112899383909838169097270954859473667524941952093 false (.node 934220118411751820532514237840347444788048994976692187985776662312322525436106512244629154998904661689944528796799657622303765440173094707971581881227322984759169892273822523293981801125384221834010695992954654567749613014744139089141297990324924895979987456467811934334849312752617489174857873151343119939435356326923313103620799565834298723745756709809225685372102507683571384346126311332834891584835527410135951871935126637 true .nil (.node 132029235194883 true (.node 68786588675 true .nil .nil) .nil)) (.node 4939981482146373683748659824278092980544714760015730393052446338213388260547099007140335761860512965542602129701448574480630547786210925696502708688499260347629086798405780793920492002001828974655505801268626531580644337599804186084535059460636361936019870908778712649505990110003343976931813666429833674415739267861950946477586243439104628166256509671373522785428941774036614529237665441775650744203191949143264533792842505229970464439680001957374846712869709698981765385123582153609912713863061594400454974212772485669154008473194529757446379644130160982467162283501433703520575600680931413660340287437905646952175060831767268171865278951940523923347438662567750523033603968918824177545532858843793053706741018782715631942869255542665871507976270164443666651330501474605558901241702740939978 true .nil .nil)))))))))) .nil)
def atlas44Trie_12 : WordTrie := (.node 4332903483518917907849414663 false (.node 8504511631438292304559481572954597780880990146455696437863982576483558246983251630477847940137006527632018066733055643521647438315382121498897668452750555944924758645202940958375744583677626668936591363286837205825834035292889424144984875679039667983419894149059809628102518849153527261336610300300595566154779110706153684669752526347875188455702978468112482220923552844146778970436671837459687122385141842045622803634164529858734440722274561620185131819245008412532368948024448027014568627511950169581844356226 true (.node 68786588675 true .nil .nil) (.node 1843046632427272297799483447229901381602308364960582638296979059360549938109764534156064889179646469669308226646474368248096496164405192175381849036656209858816217808037114960611505983015410622162838801037086474793537931290773132953961698512491779210202483115953849209824816350119142745488899926952986980374049625525512318562848491942405929510532647016381260124490044385799622981109683057252783931037340280622689419489972312336100233795673339151485276699764 true .nil (.node 796108000613945394460682438339124427711034086469536990754516174642661684097900304753159746493614901879249277407062004998766213163195548962463781722554662632638495985041829677215414005976714264142036459720705834928247458824799233637089332851383106971123670154122769514929007897597456949617559954898742759251092415480982940462900730873375749899181873633017693259869180911969712120655821606895844716380895295358583712943638395312773425216697138408682632633837898903184492770099649403640067861220785862464698185568073479401329770304938238330434309171473216628214343987379679388801714475896757442611474321910384948156145037629371648387382288890880741440807248837225661771896596673291379461452816177368242 true .nil (.node 4677216828249919302100514768281775768913746197721627177476774612505612326725690847499898422880614175689437897812749289408050634872138705466265278247390104373438399714134642379560658552391002126724687293931254344293845851504154709898204619326144537724141963118272293297323280780924947582057407169631222861 false (.node 17799274329159068218763142113652027322612361771002239020111798208800990950980556303268720637848601 true .nil (.node 196497433881603 true .nil .nil)) (.node 8578864858157396254748377173220608443392510601140216483627768709569533629868742698803239059586109697050274837313690398975958782363346171376321218915745177219831457265761615732964195717434713846449814892594464789594136715405872737362272488283723657234443999308629598796047054380175741356915036136611299656897784719196732671443102446215706704665736833099828632086482329434834183911021708828446904026975597944642997886210929456007928687805835147515127278196172378112236289536323259632574570815107338343420036516560455933625477 false (.node 75335182238940088742732751292353828282599986711686919969807 true .nil (.node 19513662513808122746264069420917951349560331 true (.node 309522793365457063020344327 true .nil .nil) .nil)) (.node 2040086675968772298530814081237150513208113039706181160639241828661000666553061439551272323296196846461442989725369465773601980579621086556899505453682335369113869783692294561088498747617210686871625772837814579817837916600971449956904828692967854669793271018893719785368999253828512208856389836549921123667451950830232869668888709580692998142167682277056884996367429361921398657612553345474564465887715963622944203882 true .nil (.node 293333736065355735064008285854089527305386602494843642707172200567621900108860743095799325113828557018921862295427611552366165586570112635957915385272451941213811830071678546407296063347903513800713855920599930201730095899117230343598039026364515860865704674028056902785105861293629495845983972521338425095795062936733729897377610015192898985790809666431603474695139658240995181334611427448466612001889818497558785154841502899686853557255325309805748443759383094459390167939337954364183393497532939969695553025155297347282364974483908926703989279927285907859018847270084124515142762246021657574272333724303771472572377151713977659294401193800868 true .nil .nil))))))) (.node 3386372962046605501117992135232189434662843596669154905273621427966652594387438649212692362095295134067425987120157 false (.node 9506555123468511651804519637324114622667987019169717256297434040583636096722606542254812876612841128229897244 false (.node 365031702761767193777323474311893508716819750740565265541513292843742134118367700903733299559282888101551126534311765354382896161 false (.node 205767573717466539021796679508037247229895439238692487800801961743900665760286487430629747629281413144497785049295925388439801661757437863006720359323201817600295979611260632529030577150524419577966901819116708125162936590947271739 false (.node 34460753421396170103273548680061133568662251619801319560163152509563259040428093128557113377713985214031663894577397118000561833459827532668822765431452011498671806360971463362242435900624550501740930471213908894772095045199694541280435882011027292128017713406673988 false (.node 67111938 true .nil (.node 162816133409492137566907544919393617502665963667661590518439902750367323541784799076708947609873676497154480444888714515196917539506586659 true .nil .nil)) (.node 3032065 true (.node 68786588675 true .nil .nil) .nil)) (.node 17761258498 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162094032541170731028384889612740734378498329617 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 1565697 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050563005450 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502864170037157705688154494012502404593003448166450265106 true .nil (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil .nil)) .nil) (.node 1366086367706862223125340483226467294865080752016843899525434347411610149853910967317 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 28797395538947 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 63466538134129104897557981023219338808936978911534181030066816570207541937593395146016031364169888849192933516065151768620064 false (.node 146221794018437751820327046649246265165557529774743170532291916239933415288503679465559345483380153370 false (.node 44342442823503924163570892481733119011742344879558536975769068649964180570308696493502937905408123156855473279454578133619744 false (.node 2278281162111098594504000932791756236336179097844195009278060750578830439476336772313926318066100255348936057963806523155688487521375135174442689492020470570516778502845595244588513098506318958559402443077036290380019316342516645562867553497237089060805755803663657794896966 true .nil (.node 24540240898 true (.node 68786588675 true .nil .nil) .nil)) (.node 17543126018 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 12727346178 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050563535882 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 11265 true (.node 41543446089725120676767245178889225 true (.node 1025 false (.node 37783544111994295563270 true (.node 41543446089725120676769444588073993 true (.node 309522793365457063020344327 true (.node 41543446089725120676772606120268809 true (.node 309522793365457063020344327 true (.node 102856590568728786910461425710996392212012517004258129152576528 true .nil .nil) (.node 1138133879301124 true (.node 309522793365457063020344327 true (.node 102856590568728786910469931731710043966633575663344657513843728 true .nil .nil) (.node 2826389015794026330908000313179724312480779 true .nil (.node 892403719007151108 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil))) .nil)) .nil) (.node 9294315896255280133 false (.node 23156566583251042732993536765790812027213581324 true .nil (.node 80206997539843 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162244579246716788480437831636538389830022728721 true .nil (.node 11265 true (.node 41543446089725120676776179952256009 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 186520876920946104499626281052382771026558523483172735076310536473591492625109019003926 true .nil (.node 217584607805276751466543833120889886475707965414684802834586319267434530472990682909718 true .nil .nil))) (.node 2234822938845219349524903746998050691638435316002465215679503 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) (.node 241756682598110026975461950333024940843116247022970624900121558827296787581238083140327797784328007330843031150652510225996563905749223172320786705388186737727331194951978894182872073581083895554208735539863836625737685751765655832517522526596622971244710959650305564541871942938718622292790147577632126825581763033970944122504931668487301443524961369 false (.node 2278281162111098594504000932791756236336179097844195009278060750578830439476336772313926318066100255348936057963806523155688487521375135174442689492020470570516778502845595244588513098506318958559402443077036290380019316342516645562867553497237089060805755803663658029808710 true .nil (.node 24724814850 true (.node 68786588675 true .nil .nil) .nil)) .nil)) (.node 9268416624515128325 false (.node 23078505126759262985627703420447138211392654348 true .nil (.node 61649953375235 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162166517790225008733071998291194716014201801745 true .nil (.node 11265 true (.node 41543446089725120676772606120268809 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 12555736153409275775851801161985650591525402159387693288463 true .nil (.node 12722672461380426256407522441104985738977559009848987165688349387030450408467 true .nil .nil)) .nil) (.node 15839425234019542254140539816031935205935199519551639367683410960 true .nil .nil)) (.node 1138133882369028 true (.node 309522793365457063020344327 true .nil .nil) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 2940268301980764635790393488008367456449062444184676673948165743080976856083 false (.node 78500461721098551831558 false (.node 265229855912313881796049209142506529727762367889318451585051390659823878869124595867122711 false (.node 33154017440578336261661398620240867881561256775988231803903650655816137251934153234157606424021900378447550880046072417502390872699279614940545260886342009617067781368132639789 false (.node 508402290308614034668408145246792520030476426918464655438487388823513979277347858629153409430666932511766958554707801136009097568773349966789970088518612967923189268043835164057631621036079269272374072778956635795847353338759147961943572588594127217161667650 false (.node 67111938 true .nil (.node 1309539723781047431474341953887800897278673571240973 false (.node 216679236331842734124578897816004501150499857698753997841161855631435898484196132934998593369009784983900755654149874658057384333831448542551623887599878167627099985309168615234246295538742868637535186027492330737187171809101737877189757429706366946727154894089912159038516992423545070692193354349503643460411357239686571970140108108523021757383010360518329933434004273889071043362081454777429432779744020005993 false (.node 67111938 true .nil (.node 36152444018331872392237335490094825532965862631228600660865140593509606791576535952995540634686505527795678857675677733919 true .nil .nil)) (.node 20060034050 true (.node 68786588675 true .nil .nil) .nil)) .nil)) (.node 1483777 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050562845706 true (.node 309522793365457063020344327 true (.node 42312747132841149731125670025681451707031087938742173105533095273636234914850488960075651460330870528358910734920747466099744 true .nil .nil) (.node 480413823159678178892568867918541427350984267454687719266223244237352009821204 true .nil .nil)) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502864170037157705688154494012502404593003448166450265106 true .nil (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil .nil)) .nil) (.node 1366086367706862223125340483226467294865080752016843899525434347411610149853910967317 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 9069372418 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213340109133652401603143265561747538502101764802404513808815712920558050894702214419317787 false (.node 67111938 true .nil (.node 19513662513808122746264069585320366880580619 true (.node 309522793365457063020344327 true .nil .nil) .nil)) (.node 11265 true (.node 56546008661856279049529690060931098194633978712522211252894846607814097939 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 102856590568728787604593049832585768537186290134570390012849168 true (.node 309522793365457063020344327 true .nil .nil) (.node 3212859208199731694458914741927072755593542230835271445782364367202574229277982601939561449824803033679162434350962393598995763229204400943309634866663661714279465 true .nil (.node 716050539963602529147637017997055319879768238452610030548419473153674195123237436231633192562864896898557163928933673770852868702150749587739255135158078188858528368259709578365364282607327561645106 true .nil .nil))) .nil) (.node 4552508393534421371433999618587238296416985319982509412928189085892632457294146457949723857400085415723513061842407766784129775972597482101755619576870 true .nil (.node 892386527127563125095702621962678545876802627691266830254242616073705484932502351985909436321510694230512866087309861148450894349310284867771668057025583494363958154374653006586128890927 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 58488337263619 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213340196417737920182810797304176014651438166657572007062770768571691749029152356694975515 false (.node 2166905443809244587291682202979777858469546969966294754797449187922483293827556016507785841688 true .nil (.node 164469291615235 true (.node 68786588675 true .nil .nil) .nil)) (.node 11265 true (.node 18057088548901149374944586708467951014417180483532546031338850715560794660320104887397838056304181277870780551350960908585415389697889656937155761890945703391643957867418324059579895878719778314983984754948615838401094636093113804338749324736569478248008960803614405098975958372228545817366087455323584318389137087776148655164888772759614275209723868263740883035229278 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 49828173009923 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050561457162 true (.node 309522793365457063020344327 true (.node 23261678737852224724252665091377832345024242681881303658830171971804687534630750611329431796361378287993650948127259702754967100655789091 true .nil .nil) (.node 32240025922142893191069074767779359539505053800044074735277206562297117424204736982038 false (.node 80414463889763022328983522840157195812163857714382455407774460538593704806790923567941606538113945383494909692957 true .nil (.node 23634123778 true (.node 68786588675 true .nil .nil) .nil)) (.node 965597385095646212 true (.node 68786588675 true .nil .nil) .nil))) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502864170037157705688154494012502404593003448166450265106 true (.node 309522793365457063020344327 true (.node 842601189939026222370948814519196044319697949494527460424500669457 true (.node 309522793365457063020344327 true (.node 12555736153409275745911502085687980105413309225487695332367 true .nil .nil) .nil) .nil) (.node 357161384631723800450683643760956339383262683818418521625442935780234143234049535877478162111345435383583295713177285193745042465 true .nil .nil)) (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil (.node 2773634595927732947845668871336459310697472790378051259741074615776570022526232867708147216511373476032662493844505916093471 true .nil .nil))) .nil) (.node 1366086367706862223125340483226467294865080752016843899525434347411610149853910967317 true .nil (.node 3626514452020989584131588257847734507099972631621063319423690577125242434784365294886211260506299264056552338460 true .nil (.node 56204421205366473773923739719663367685963265374124220616811519860342093373257320221740088511085369425736216370338260805372122435295337250464340853913453781875640815581342145064285948445499350099347553847228151913561945244586129304459219083424595196751314394007421266471245564096810056 true .nil .nil)))) (.node 12969537920655310420786409721652984264641805829819039740943 false (.node 479453345061662811548865435387116848662249417554592890903527873314063046935572 false (.node 67111938 true .nil (.node 824742774787 false (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil (.node 2773634595927732947845668871336459310697472790378051259741074615776570022526232867708147216511373476032662493844505916093471 true .nil .nil)) .nil)) (.node 228937742009347 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 3513033093056882192749908064951766018031286116360099486914711872880222635684404435591851454625669457366727483727598934783540616688549239072369350950802440979758406698 false (.node 146221794018437751820327046649246265165557529774743170532291916239933415288503679465559345483379649562 false (.node 44342442823503924163570892481733119011742344879558536975769068649964180570308696493502937905408123156855473279454578132878368 false (.node 278110493421764965149414176366181181193381237529808961093513275217142387631388766151602333748303253826774421138159975971153379824386613180473961119631405098940036438335643950755433727845009638496020806039677281540529701701967363960310980651518199348242890112751910067269 false (.node 2352757983339109792358678730619772455042354439905054263376999297704697255570137488552606530754678806939346920264483692044748397575734760660689899963014934594447677809261287794117288365919912212358694659292558170758000185003040998618801413109626886167305101942583515714939009666195130678352650503259182820295931971021175832507762306569307466403216274160818089374813 true .nil (.node 3519489 true (.node 68786588675 true .nil .nil) .nil)) (.node 17291432962 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 12559551490 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 41543446089725120676771368985111561 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil) .nil)) (.node 9354621954 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050562485258 true (.node 309522793365457063020344327 true .nil (.node 9924388290282757118292911388932735450916610358323937727917032093035958039911412220051912966620818778237927751022431942984633106129435600523235329745227328073159066731026475735274617358173665528646707 true .nil (.node 1626598776020689924 true .nil .nil))) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502864170037157705688154494012502404593003448166450265106 true (.node 309522793365457063020344327 true .nil .nil) (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil (.node 2773634595927732947845668871336459310697472790378051259741074615776570022526232867708147216511373476032662493844505916093471 true .nil .nil))) .nil) (.node 1366086367706862223125340483226467294865080752016843899525434347411610149853910967317 true .nil (.node 3626514452020989584131588257847734507099972631621063319423690577125242434784365294886211260506299264056552338460 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 2152941596120985290234008908150460059395408510164065822898661283419488577759154818158351520991746420247899158148258586985142331945500427887773016945670514988187682882908896846893 false (.node 9506555123468511651804519637324114622667987019169717256297434040583636096722606542254812876612841128230403100 false (.node 365031702761767193777323474311893508716819750740565265541513292843742134118367700903733299559282888101551126534311765354383629345 false (.node 205767573717466539021796679508037247229895439238692487800801961743900665760286487430629747629281413144497785049295925388439801661757437863006720359323201817600295979611260632529030577150524419577966901819116708125162936590948310075 false (.node 2312622014694010269581450533167602124345189705887026461383528819575539450340859403543673837897588464626461823994904880665891656005246215353327584005443214362190802433712768842657710365883730474682463866226150126927650837383380153812331157466598077047707411318599456856738886 true .nil (.node 4299777 true .nil .nil)) (.node 24909390850 true (.node 68786588675 true .nil .nil) .nil)) (.node 2171905 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050564273162 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 35807520433155 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 63466538134129104897557981023219338808936978911534181030066816570207541937593395146016031364169888849192933516065151769113632 false (.node 146221794018437751820327046649246265165557529774743170532291916239933415288503679465559345483380878362 false (.node 2975770964870300850159392777915250368054831425563390237945857723437109798764288750999765543494478601428664623966551278215213366486050 true .nil (.node 24590580738 true (.node 68786588675 true .nil .nil) .nil)) (.node 17593463810 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050565061642 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 11265 true (.node 41543446089725120676767245178889225 true (.node 1025 false (.node 37783544111994295563270 true (.node 41543446089725120676769444588073993 true (.node 309522793365457063020344327 true (.node 41543446089725120676772606120268809 true (.node 309522793365457063020344327 true (.node 102856590568728786910461425710996392212012517004258129152576528 true .nil .nil) (.node 1138133879829508 true (.node 309522793365457063020344327 true (.node 102856590568728786910469931731710043966633575663344657513843728 true .nil .nil) (.node 2826389015794026330908000313179724312480779 true .nil (.node 1240357787456312324 true (.node 68786588675 true .nil .nil) .nil))) .nil)) .nil) (.node 9294315896255628293 false (.node 23156566583251042732993536765790812027213581324 true .nil (.node 109485823783939 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162244579246716788480437831636538389830022728721 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) (.node 16224016333567732457332607362073725463648733557654940542417271274809059605426195473084951096927969575356547982836902820015012671618233435976924239384903890988747138244989838140588753115350952119337598660956688790634849252789979157135225196854309153836537218510481843689283706524090228357714222194327243841168718256326983469068782798669807398300589199071251547 true .nil .nil)) (.node 9268416624515353605 false (.node 23078505126759262985627703420447138211392654348 true .nil (.node 80756820470787 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162166517790225008733071998291194716014201801745 true .nil (.node 11265 true (.node 41543446089725120676772606120268809 true (.node 1025 false (.node 37783544111994295563270 true (.node 475891029410645207950691462475856617152057497672411243323518685418682968968212 true .nil .nil) (.node 15839425234019542254140539816031935205935199519551639367683410960 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 68912043125808946328865898661650400159534125824589628419764700210673202582562243869746050110830672965401345335343942374767879369918265624985660466023372839468794418823263615818913108834463350800520949981588004485051823313286535871779452099004260528850223447865406398783266156102571662910911840347587182459004871371167847986673606619144093033825130216245671432946966327315963362882385234963460679381963266581823481976295945593965 false (.node 508402290308614034668408145246792520030476426918464655438487388823513979277347858629153409430666932511766958554707801136009097568773349966789970088518612967923189268043835164057631621036079269272374072778956635795847353338759147961943572588594127217161667650 false (.node 67111938 true .nil (.node 1309539723781047431474341953887800897278673572082701 false (.node 14541097402617492913754524310804143091096738482325035010578824571557665836093724434460741442592179475153838000691574974044619509454825279165095140452091510367856255628514994552823362789813301902366214094333683084484913655481642489363976133543154139362007882894414318852862207606240716546952789678744648476489235157053541560970344576000168707985257438194615573009951645791840419735324027105580662074012983393388484103275 true .nil (.node 28131075074 true .nil .nil)) .nil)) (.node 2063361 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050564045834 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true .nil .nil) .nil)) .nil)) .nil) .nil)) .nil))))))
def atlas44Trie_13 : WordTrie := (.node 1767825106640897562898909393833828342069757699901552144169380661623920559328201273161620728336748066209380428941794064749017152826811106339 false (.node 78500461721098552024070 false (.node 17799274329159068218763142113652027322612361771002239020111798208800990950980556303122601485200409 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213340109133652401603143265561747538502101764802404513808815712920558050894702214419317787 false (.node 67111938 true .nil (.node 19513662513808122746264069585320366881780747 true (.node 309522793365457063020344327 true .nil .nil) .nil)) (.node 11265 true (.node 56546008661856279049529690060931098194633978712522211252894846607814097939 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil)) .nil) (.node 74846123248643 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213340196417737920182810797304176014651438166657572007062770768571691749029152356695817243 false (.node 2166905443809244587291682202979777858469546969966294754797449187922483293827556016507785841688 true .nil (.node 230587261148163 true .nil .nil)) (.node 11265 true (.node 18057088548901149374944586708467951014417180483532546031338850715560794660320104887397838056304181277870780551350960908585415389697889656937155761890945703391643957867418324059579895878719778314983984754948615838401094636093113804338749324736569478248008960803614405098975958372228545817366087455323584318389137087776148655164888772759614275209723868263740883035229278 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 59038160194563 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050562036746 true (.node 309522793365457063020344327 true .nil (.node 32240025922142893191069074767779359539505053800044074735277206562297117424204737967126 false (.node 80414463889763022328983522840157195812163857714382455407774460538593704806790923567941606538113945383494909692957 true .nil (.node 33467036674 true .nil .nil)) (.node 1354089348437269508 true .nil .nil))) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502864170037157705688154494012502404593003448166450265106 true (.node 309522793365457063020344327 true (.node 842601189939026222370948814519196044319697949494527460424500669457 true .nil .nil) .nil) (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil (.node 2773634595927732947845668871336459310697472790378051259741074615776570022526232867708147216511373476032662493844505916093471 true .nil .nil))) .nil) (.node 1366086367706862223125340483226467294865080752016843899525434347411610149853910967317 true .nil (.node 3626514452020989584131588257847734507099972631621063319423690577125242434784365294886211260506299264056552338460 true .nil (.node 56204421205366473773923739719663367685963265374124220616811519860342093373257320221740088511085369425736216370338260805372122435295337250464340853913453781875640815581342145064285948445499350099347553847228151913561945244586129304459219083424595196751314394007421266471245564096810056 true .nil .nil)))) (.node 1612513143359938403465564250983214365541507130306263551281304007286527715751895328697616246764294477844806844120005456665969012562960831611931685 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 2061172706225528451372341349733621668672626445047199666611339042585549050057889417704622019835751739020177995774865500366797182770819242531735721633329942850093284612786464314798136395369323464711631889734240680138435785567519802 false (.node 146221794018437751820327046649246265165557529774743170532291916239933415288503679465559345483380136986 false (.node 44342442823503924163570892481733119011742344879558536975769068649964180570308696493502937905408123156855473279454578133593120 false (.node 2278281162111098594504000932791756236336179097844195009278060750578830439476336772313926318066100255348936057963806523155688487521375135174442689492020470570516778502845595244588513098506318958559402443077036290380019316342516645562867553497237089060805755803663657408957510 true .nil (.node 24288547842 true (.node 68786588675 true .nil .nil) .nil)) (.node 17341772802 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 12609889282 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050563501066 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 1237340533802568822006778282731691201104572270511336629618181585935871119807608800406582244983148268207324336950906295189441658717562267921856929181402333183345893904532738488369622233318662552929826207822265936407896118370417045685934801981 false (.node 9506555123468511651804519637324114622667987019169717256297434040583636096722606542254812876612841128231136284 false (.node 24496862896327859006864047321604355058959871164962493688349301923642864129619297941941315092395175275134212739637919594767312500170867747 true .nil (.node 3044353 true (.node 68786588675 true .nil .nil) .nil)) (.node 40480931445763 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 63466538134129104897557981023219338808936978911534181030066816570207541937593395146016031364169888849192933516065151769838624 false (.node 9812778488619352579376080209105923311503337749829190066180385815245082935651714188753814799973290378787669020 true .nil (.node 24640918530 true (.node 68786588675 true .nil .nil) .nil)) (.node 11265 true (.node 41543446089725120676767245178889225 true (.node 309522793365457063020344327 true (.node 41543446089725120676769444588073993 true (.node 309522793365457063020344327 true (.node 41543446089725120676772606120268809 true (.node 309522793365457063020344327 true (.node 102856590568728786910461425710996392212012517004258129152576528 true .nil .nil) (.node 1138133880589316 true (.node 309522793365457063020344327 true (.node 102856590568728786910469931731710043966633575663344657513843728 true .nil .nil) (.node 2826389015794026330908000313179724312480779 true .nil (.node 1735826050045283332 true .nil .nil))) .nil)) .nil) (.node 9294315896256156677 false (.node 23156566583251042732993536765790812027213581324 true .nil (.node 151960685655043 true (.node 1025 false (.node 67111938 true .nil (.node 48313488277890559767012453280518424883946243243024342424527499589323794 true .nil .nil)) .nil) .nil)) .nil)) .nil) (.node 9268416624515701765 false (.node 23078505126759262985627703420447138211392654348 true .nil (.node 110035646714883 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162166517790225008733071998291194716014201801745 true .nil (.node 11265 true (.node 41543446089725120676772606120268809 true .nil .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 13718846725241545440258453389497865376618264591850314144075946588720702668966402392580185922090614674458 false (.node 146221794018437751820327046649246265165557529774743170532291916239933415288503679465559345483379328026 false (.node 44342442823503924163570892481733119011742344879558536975769068649964180570308696493502937905408123156855473279454578132390944 false (.node 278110493421764965149414176366181181193381237529808961093513275217142387631388766151602333748303253826774421138159975971153379824386613180473961119631405098940036438335643950755433727845009638496020806039677281540529701701967363960310980651518199348242890112751909213253 false (.node 287201902263074925825034024733858942265912407214972444259887609583092926705339048895581851898764502800213247102598106939056200875944184650963122554078971508111288795075840795180333052480458033735192219151923604828857444458379028151709156873733750752844861076975526820671265828392960287884845032136130715368155758181295877991670203438636165332423861591895501916 false (.node 547459722496176811452416114899732514841008014421650259494557604544768861605786269592177541289161849940794133376357362028103064030070075846318139099002708175690868003361985043574114141749201909468191507044045905198449348175654035762426594961961660618779766589043661908137318398148451031868172321740715287577803546353677391609584902385710889850873757771439042585078394308846267655252162646152226000563978424647189964647616315626187132270063411885467785054980474087702157744566393608677670566334665151141892130781463201127605185671 true .nil (.node 3496961 true (.node 68786588675 true .nil .nil) .nil)) (.node 2503681 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050564932618 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 12509211650 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 14353365326583219957985960665927990853836348684152171012034827489606781320237738384750397535781869577269073567829316652745442683304756625893268385958518213003703881157878018709672534576356744308460595 true .nil (.node 11265 true (.node 18057088548901149374944586708467951014417180483532546031338850715560794660320104887397838056304181277870780551350960908585415389697889656937155761890945703391643957867418324059579895878719778314983984754948615838401094636093113804338749324736569478248008960803614405098975958372228545817366087455323584318389137087776148655164888772759614275209723868263740883035229278 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 9304284162 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 5797278087422117190874373362952842834470043030977921585630446056095035256696256715576979508161444390049136178828136764247137869166261331967920614921404306677135257560142892 true .nil (.node 11265 true (.node 41543446089725120676771368985111561 true (.node 309522793365457063020344327 true (.node 41543446089725120676774667956251657 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 7273925634 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050561770506 true (.node 309522793365457063020344327 true .nil (.node 32240025922142893191069074767779359539505053800044074735277206562297117424204737477654 false (.node 80414463889763022328983522840157195812163857714382455407774460538593704806790923567941606538113945383494909692957 true .nil (.node 28735147010 true .nil .nil)) (.node 1157030335011458052 true (.node 68786588675 true .nil .nil) .nil))) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502864170037157705688154494012502404593003448166450265106 true (.node 309522793365457063020344327 true (.node 842601189939026222370948814519196044319697949494527460424500669457 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil) (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil (.node 2773634595927732947845668871336459310697472790378051259741074615776570022526232867708147216511373476032662493844505916093471 true .nil .nil))) .nil) (.node 1366086367706862223125340483226467294865080752016843899525434347411610149853910967317 true .nil (.node 3626514452020989584131588257847734507099972631621063319423690577125242434784365294886211260506299264056552338460 true .nil (.node 56204421205366473773923739719663367685963265374124220616811519860342093373257320221740088511085369425736216370338260805372122435295337250464340853913453781875640815581342145064285948445499350099347553847228151913561945244586129304459219083424595196751314394007421266471245564096810056 true .nil .nil)))) (.node 24028318276404416612767640515911793195329712782893530718621400617001849037247669879600943173468613641270309823692658795774403153439491107 false (.node 67111938 true .nil (.node 6881405762344284290516537861905358535962989960676243507949619313665218544098270728346217097130025593512987 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 976040519987109229419218013972849149599033052802891142384561607329409797034637955314311607909326348988045942039894005508529181862181709674403617824930970482150931249417310798791118378653532515845747763 false (.node 78500461721098552335366 false (.node 265229855912313881796049209142506529727762367889318451585051390659823878869124595867911191 false (.node 33154017440578336261661398620240867881561256775988231803903650655816137251934153234157606424021900378447550880046072417502390872699279614940545260886342009617067781368133823533 false (.node 508402290308614034668408145246792520030476426918464655438487388823513979277347858629153409430666932511766958554707801136009097568773349966789970088518612967923189268043835164057631621036079269272374072778956635795847353338759147961943572588594127217161667650 false (.node 67111938 true .nil (.node 70768932644998956197977113983056466211193873825208641645084912479799947037789611528140749551099631945580924340008556233038059517485794242408959919963180608199727336490396794885627157287057824227638687638210856265495670942930936931684014121104142529358489848811178651475069083125076245288856786460582807940879201545151818352894144348749108926945181972656284402758306228180229147637692536701476601913667087703852527462360906285707698111878438200701018836175613082850036856 true .nil .nil)) (.node 2905089 true (.node 68786588675 true .nil .nil) .nil)) (.node 16972624898 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 115444960345719855281620369595436842458723381099199163672311048284551390181935679448773041597649227964834595736605 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 100688556172291 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 14353365326583219957985960665927990853836348684152171012034827489606781320237738384750397535781869582275827180027929885879373562566186782522007786362512305759569409893161055939493983830179876087794739 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 75395946179587 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050562878474 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502864170037157705688154494012502404593003448166450265106 true .nil (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil .nil)) .nil) (.node 1366086367706862223125340483226467294865080752016843899525434347411610149853910967317 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 1120816995990923312321593857107851611198551895234229741170827310103575183631445913501096964275211693898735681000556138777928987009681769824938748802570153417897464861787885859780319498390926557228465988980827152823811168082844278301636795129556472048588605677083120863806889885916251100525642 false (.node 146221794018437751820327046649246265165557529774743170532291916239933415288503679465559345483380851738 false (.node 2975770964870300850159392777915250368054831425563390237945857723437109798764288750999765543494478601428664623966551278212876518337570 true .nil (.node 24338887682 true (.node 68786588675 true .nil .nil) .nil)) (.node 17392110594 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050564998154 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 22636102827792255237181642125897503710342831837307917 false (.node 9506555123468511651804519637324114622667987019169717256297434040583636096722606542254812876612841128229565468 false (.node 365031702761767193777323474311893508716819750740565265541513292843742134118367700903733299559282888101551126534311765354382390305 false (.node 205767573717466539021796679508037247229895439238692487800801961743900665760286487430629747629281413144497785049295925388439801661757437863006720359323201817600295979611260632529030577150524419577966901819116708125162936590946538555 false (.node 34460753421396170103273548680061133568662251619801319560163152509563259040428093128557113377713985214031663894577397118000561833459827532668822765431452011498671806360971463362242435900624550501740930471213908894772095045199694541280435882011027292128017713406673988 false (.node 67111938 true .nil (.node 162816133409492137566907544919393617502665963667661590518439902750367323541784799076708947609873676497154480444888714515196917539505318947 true (.node 68786588675 true .nil .nil) .nil)) (.node 2159617 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 41543446089725120676771368985111561 true .nil .nil) .nil)) .nil) .nil)) (.node 12794469378 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162094032541170731028384889612740734378498329617 true .nil (.node 11265 true (.node 41543446089725120676769444588073993 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 1154049 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050562133002 true (.node 309522793365457063020344327 true .nil (.node 32240025922142893191069074767779359539505053800044074735277206562297117424204738126870 false (.node 80414463889763022328983522840157195812163857714382455407774460538593704806790923567941606538113945383494909692957 true .nil (.node 35111457794 true .nil .nil)) (.node 1411518766210182148 true .nil .nil))) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502864170037157705688154494012502404593003448166450265106 true (.node 309522793365457063020344327 true (.node 842601189939026222370948814519196044319697949494527460424500669457 true .nil .nil) .nil) (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil (.node 2773634595927732947845668871336459310697472790378051259741074615776570022526232867708147216511373476032662493844505916093471 true .nil .nil))) .nil) (.node 1366086367706862223125340483226467294865080752016843899525434347411610149853910967317 true .nil (.node 3626514452020989584131588257847734507099972631621063319423690577125242434784365294886211260506299264056552338460 true .nil (.node 56204421205366473773923739719663367685963265374124220616811519860342093373257320221740088511085369425736216370338260805372122435295337250464340853913453781875640815581342145064285948445499350099347553847228151913561945244586129304459219083424595196751314394007421266471245564096810056 true .nil .nil)))) (.node 1612513143359938403465564250983214365541507130306263576234994717383982272540355011712498719644782300252525914412725961257139934663835482358549541 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 22062031076355 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 63466538134129104897557981023219338808936978911534181030066816570207541937593395146016031364169888849192933516065151768290336 false (.node 146221794018437751820327046649246265165557529774743170532291916239933415288503679465559345483379659802 false (.node 44342442823503924163570892481733119011742344879558536975769068649964180570308696493502937905408123156855473279454578132894752 false (.node 278110493421764965149414176366181181193381237529808961093513275217142387631388766151602333748303253826774421138159975971153379824386613180473961119631405098940036438335643950755433727845009638496020806039677281540529701701967363960310980651518199348242890112751910097989 false (.node 2352757983339109792358678730619772455042354439905054263376999297704697255570137488552606530754678806939346920264483692044748397575734760660689899963014934594447677809261287794117288365919912212358694659292558170758000185003040998618801413109626886167305101942583515714939009666195130678352650503259182820295931971021175832507762306569307466403216274160818475314269 true .nil (.node 3554305 true (.node 68786588675 true .nil .nil) .nil)) (.node 17492786178 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 12677008386 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 41543446089725120676771368985111561 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil) .nil)) (.node 9404963842 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050562511882 true (.node 309522793365457063020344327 true .nil (.node 9924388290282757118292911388932735450916610358323937727917032093035958039911412234551851246893987128356614507875281823253977157660719974328207302507652939984132571731476457532923573175012765961554995 true .nil (.node 1643489611471477764 true .nil .nil))) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502864170037157705688154494012502404593003448166450265106 true (.node 309522793365457063020344327 true .nil .nil) (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil (.node 2773634595927732947845668871336459310697472790378051259741074615776570022526232867708147216511373476032662493844505916093471 true .nil .nil))) .nil) (.node 1366086367706862223125340483226467294865080752016843899525434347411610149853910967317 true .nil (.node 3626514452020989584131588257847734507099972631621063319423690577125242434784365294886211260506299264056552338460 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 11265 true (.node 41543446089725120676767245178889225 true (.node 1025 false (.node 37783544111994295563270 true (.node 41543446089725120676769444588073993 true (.node 309522793365457063020344327 true (.node 41543446089725120676772606120268809 true (.node 309522793365457063020344327 true (.node 102856590568728786910461425710996392212012517004258129152576528 true .nil .nil) (.node 1138133878952964 true (.node 309522793365457063020344327 true (.node 102856590568728786910469931731710043966633575663344657513843728 true .nil .nil) (.node 2826389015794026330908000313179724312480779 true .nil (.node 652551574414756868 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 102856590568728786910469931731710043966633575663344657513843728 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil) (.node 9294315896255054853 false (.node 23156566583251042732993536765790812027213581324 true .nil (.node 61100130444291 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162244579246716788480437831636538389830022728721 true .nil (.node 11265 true (.node 41543446089725120676776179952256009 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 186520876920946104499626281052382771026558523483172735076310536473591492625109019003926 true .nil (.node 217584607805276751466543833120889886475707965414684802834586319267434530472990682909718 true .nil .nil))) (.node 2234822938845219349524903746998050691638435316002465215679503 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) (.node 241756682598110026975461950333024940843116247022970624900121558827296787581238083140327797784328007330843031150652510225996563905749223172320786705388186737727331194951978894182872073581083895554208735539863836625737685751765655832517522526596622971244710959650305564541871942938718622292790147577632126825581763033970944122504931668487301443524232281 false (.node 278110493421764965149414176366181181193381237529808961093513275217142387631388766151602333748303253826774421138159975971153379824386613180473961119631405098940036438335643950755433727845009638496020806039677281540529701701967363960310980651518199348242890112751910124613 false (.node 2352757983339109792358678730619772455042354439905054263376999297704697255570137488552606530754678806939346920264483692044748397575734760660689899963014934594447677809261287794117288365919912212358694659292558170758000185003040998618801413109626886167305101942583515714939009666195130678352650503259182820295931971021175832507762306569307466403216274160818777351261 true .nil (.node 3582977 true (.node 68786588675 true .nil .nil) .nil)) (.node 17643803650 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 9268416624515011589 false (.node 23078505126759262985627703420447138211392654348 true .nil (.node 50927869225987 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162166517790225008733071998291194716014201801745 true .nil (.node 11265 true (.node 41543446089725120676772606120268809 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 12555736153409275775851801161985650591525402159387693288463 true .nil (.node 12722672461380426256407522441104985738977559009848987165688349387030450408467 true .nil .nil)) .nil) (.node 15839425234019542254140539816031935205935199519551639367683410960 true .nil .nil)) (.node 1138133881064452 true (.node 309522793365457063020344327 true (.node 1532682635914218230701534922893495022753381366481552398 false (.node 67111938 true .nil (.node 186520876918231854670009208236988247968397157381636795827601126808186510231691254041622 true .nil .nil)) .nil) (.node 42116478320867215557515625852044297 false (.node 67111938 true .nil (.node 186520876918231854670009208236988247968397157381636795827601126808186510231691254041622 true .nil .nil)) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 495998698453268127270675593321084062449754249923313080430635365859967515697298742120121203966609350744551360984022787411972093967792840022760760675955499419371637738684318960939565802797985054085156770827559200626215956220454490188173539725175008928404074138956867 false (.node 78500461721098552812550 false (.node 265229855912313881796049209142506529727762367889318451585051390659823878869124595868617751 false (.node 33154017440578336261661398620240867881561256775988231803903650655816137251934153234157606424021900378447550880046072417502390872699279614940545260886342009617067781368134808621 false (.node 34118300157609297281053487315859245662942518389277183650628310542272319637422355725435082588618944603229347221341522386175480031505541389745712619234463559132993671035413280063161288618209782774819130607249102933521051799970733589333948388522091234615200815974976580 true .nil (.node 4105217 true .nil .nil)) (.node 23869045762 true (.node 68786588675 true .nil .nil) .nil)) (.node 139589568986115 true (.node 68786588675 true .nil .nil) .nil)) (.node 101238379103235 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050564078602 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 23779472710659 false (.node 2535610723249824260056460299272 true .nil (.node 449537 true (.node 309522793365457063020344327 true .nil (.node 275319296933583876 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 11292275633250903951365134764611126528774562008341335833385408364434231667258524799572076337410500210475244679070609720989339180494354906618037895144613668491448675747687552698575713516731331969078365545875089259746402450997010314018506403423419226974130569496458468240964501722225909028478099783399924958759542936459825997446825423797128461379922256404963568494255876025876035670374609368952719743223847898805057022440892037152246758919522762694881426515414345148494975874001156559465596 true .nil .nil))))))))))
def atlas44Trie_14 : WordTrie := (.node 11292275633250903951365134764611126528774562008341335833385408364434231667258524799572076337410500210475244679070609720989339180494354906618037895144613668491448675747687552698575713516731331969078365545875089259746402450997010314018506403423419226974130569496458468240964501722225909028478099783399924958759542936459825997446825423797128461379922256404963568494255876025876035670374609368952719743223847898805057022440892037152246758919522762694881426515414345148494975874001156559465596 false (.node 309522793365457063020344327 true (.node 42312747132841149731125670025681451707031087938742173105533095273636234914850488960075651460330870528358910734920747466099744 true .nil .nil) (.node 43085001768580561259934159648850953 false (.node 1122581694110335241894911993926075522342324075645965 false (.node 80414463889763022328983522840157195812163857714382455407774460538593704806790923567941606538113945383494909692957 true .nil (.node 37225692162 true .nil .nil)) (.node 19513662513808122746264069420917952725275659 true (.node 309522793365457063020344327 true (.node 42312747132841149731129029642794668499033112605478854007962086657027182404998773866565303245459717783140855447132270093143072 true .nil .nil) (.node 1192806631344280265850752449842213330778932294776616662980212153237508756073926855498430178345019248741403 true .nil .nil)) .nil)) (.node 1274139045839657988 true (.node 68786588675 true .nil .nil) .nil))) (.node 6119849762903082262492099610191873897792638118272170526266362520061599084383206251177625559091728044733311633947934806885469580659837986374406174281732987860414706347974152617276871726892384422695132116627912510153360784109141845878000284098217832441826410259948122365568374844853729149730046533377503553271088975695077060763990014748341327021021457180018325428717275029720289992450096226357448610760145366120 true (.node 309522793365457063020344327 true (.node 42312747132841149731125670025681451707031087938742173105533095273636234914850488960075651460330870528358910734920747466099744 true .nil .nil) (.node 43085001768580561259934159648850953 false (.node 1122581694110335241894911993926075522342324074548237 false (.node 80414463889763022328983522840157195812163857714382455407774460538593704806790923567941606538113945383494909692957 true .nil (.node 26318875650 true (.node 68786588675 true .nil .nil) .nil)) (.node 19513662513808122746264069420917952724177931 true (.node 309522793365457063020344327 true (.node 42312747132841149731129029642794668499033112605478854007962086657027182404998773866565303245459717783140855447132270093143072 true .nil .nil) (.node 1192806631344280265850752449842213330778932294776616662980212153237508756073926855498430178345019248741403 true .nil (.node 1767355921015696388 true .nil .nil))) .nil)) (.node 921680415623322628 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil))) (.node 53373162672126219938833604173469944801863439766653062554638062394587172272171798059746191185051291445102946033268721349195413402738315448441396983645137315138737620185656609103880861090136833391220798077535999150131310286462580562945187204528216604807074799856319763301857711427373605098815300832947864790687919163841743954 true (.node 309522793365457063020344327 true (.node 1532682635914218230702503446341208368455799900278359054 false (.node 41415954426169310573231990332001462698773349440891723392053503186205714 false (.node 17799274329159068218763142113652027322612361771002239020111798208800990950980556303285215728561177 true .nil (.node 209968464882691 true .nil .nil)) (.node 48313488277890559767012453442219936129250074166006222639785078717156370 true .nil .nil)) .nil) (.node 43085001768580561259934159648850953 false (.node 1122581694110335241894911993926075522342324073774093 false (.node 80414463889763022328983522840157195812163857714382455407774460538593704806790923567941606538113945383494909692957 true .nil (.node 18868694018 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050565403658 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 19513662513808122746264069420917952723403787 true (.node 309522793365457063020344327 true (.node 42312747132841149731129029642794668499033112605478854007962086657027182404998773866565303245459717783140855447132270093143072 true .nil .nil) (.node 1192806631344280265850752449842213330778932294776616662980212153237508756073926855498430178345019248741403 true .nil (.node 1267382684191693828 true (.node 68786588675 true .nil .nil) .nil))) .nil)) (.node 681828545841712132 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil))) (.node 168378812432864084198049776647 false (.node 2535610723249824260056460299272 true .nil (.node 619521 true (.node 309522793365457063020344327 true .nil (.node 356392062558082052 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 6823312273513475951549385922136388209903383415601558450932204958872741564616952001031645862145892964385489664489147681850385647652548355811857722380817872824860508176878052435334784759002012855159692167695951478822288231414699066 true (.node 309522793365457063020344327 true (.node 1532682635914218230702503446341208368455799900278359054 false (.node 41415954426169310573231990332001462698773349440891723392053503185450002 false (.node 265229855912313881796049209142506529727762367889318451585051390659823878869124595868787735 false (.node 949494719992166118604914557022621138751175757917576135795739733959081402039882404589861862340062318393143424409582782961701733437998690155051691118798959668247483326240002514514071749698500811572769142183179839130430488125859599130597346363490001059671672237030897771556451449929260693387148047033792056296758399123832793726810800058977017037464880496108780075242395207086352026667933826197446891696247595611729215341107088493 true .nil (.node 25563798530 true (.node 68786588675 true .nil .nil) .nil)) (.node 149898883212291 true (.node 68786588675 true .nil .nil) .nil)) (.node 48313488277890559767012453442219936129250074166006222639785078717156370 true .nil .nil)) .nil) (.node 43085001768580561259934159648850953 false (.node 1122581694110335241894911993926075522342324073249805 false (.node 80414463889763022328983522840157195812163857714382455407774460538593704806790923567941606538113945383494909692957 true .nil (.node 13616651266 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050563777546 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19513662513808122746264069420917952722879499 true (.node 309522793365457063020344327 true (.node 42312747132841149731129029642794668499033112605478854007962086657027182404998773866565303245459717783140855447132270093143072 true .nil .nil) (.node 1192806631344280265850752449842213330778932294776616662980212153237508756073926855498430178345019248741403 true .nil (.node 914924053975358468 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil))) .nil)) (.node 523053015902833668 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 42312747132841149731125670025681451707031087938742173105533095273636234914850488960075651460330870528358910734920747466099744 true .nil .nil) .nil)) .nil) .nil))) (.node 5615276213239822614998421573498233608949246579099272157306143723033252432634365198798561560788372513446390455692822129215434450466737573593181192824188367736527149447437590535129632247727901458323973027806904713227781720424277734216534713962398406935816144195947995365885769963514192825811634081443323214528169851011102166868458749426815494214200067973711826353762290782 true (.node 68786588675 true .nil .nil) (.node 13455210751146370447431960833868629844873637656472695742696449924600463077228682859166739103167764232510835674722834849863513120 true (.node 309522793365457063020344327 true (.node 1532682635914218230702503446341208368455799900278359054 false (.node 41415954426169310573231990332001462698773349440891723392053503184929810 false (.node 265229855912313881796049209142506529727762367889318451585051390659823878869124595868032023 false (.node 494033358105694297874888757172835884713549267887893793045038739678504128037902015956604576468794053471796972752303964160441196454738707679474055037319172634020883743787 false (.node 7576654306162067083517458700798312189988894617956444498373804494108958250159788097465711624324585368595934961350910332670536734325253618162252677489330424448285182093433597245721266444232295231097684819801580629487948045086682452113379217969573266496 false (.node 67111938 true .nil (.node 15713859690124944145756450182961675701419404548144416834932213131558653739616534161746836664373680421910994166261412835894117347536642711820564180398050911160372354842406707291668603772189092158938761983340726322954056826065603941116575986073949491536525149849651858139850150833893480398778848182662793919143599247583300811529217161220787241069472169865074713125430966830852148057667490302000368748516824567235423785946460130134060229310025084685621660788 true .nil .nil)) (.node 209006274753539 true .nil .nil)) (.node 18231086082 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 115444960345719855281620369595436842458723381099199163672311048284551390181935679448773041597649227964834595736605 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 107973810715651 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 14353365326583219957985960665927990853836348684152171012034827489606781320237738384750397535781869584839011623133021984753399609969649320045253213190495629696019339279824726876262643857734380411685939 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 48313488277890559767012453442219936129250074166006222639785078717156370 true .nil .nil)) .nil) (.node 43085001768580561259934159648850953 false (.node 1122581694110335241894911993926075522342324072897549 false (.node 80414463889763022328983522840157195812163857714382455407774460538593704806790923567941606538113945383494909692957 true .nil (.node 10042579970 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050562679818 true (.node 309522793365457063020344327 true (.node 42312747132841149731125670025681451707031087938742173105533095273636234914850488960075651460330870528358910734920747466099744 true .nil .nil) (.node 480413823159678178892568867918541427350984267454687719266223244237352009530388 true (.node 309522793365457063020344327 true .nil .nil) (.node 1759473659477662724 true .nil .nil))) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502864170037157705688154494012502404593003448166450265106 true (.node 309522793365457063020344327 true .nil .nil) (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil (.node 2773634595927732947845668871336459310697472790378051259741074615776570022526232867708147216511373476032662493844505916093471 true .nil (.node 151580405040558289851481991786440086146298199493622428945203656560057636895727486244726699683056989788925335084467677949896297934695006746018360385564158569167733047342049019218243812522390924977702667124579860169411065602446010092603 true .nil .nil)))) .nil) (.node 1366086367706862223125340483226467294865080752016843899525434347411610149853910967317 true .nil (.node 3626514452020989584131588257847734507099972631621063319423690577125242434784365294886211260506299264056552338460 true .nil (.node 2720709839233597271080863592444125164664809000956877380128534197729627409531666192118986306346033633924978744318662542476791183593519116260238739732676468330652713 true .nil .nil)))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19513662513808122746264069420917952722527243 true (.node 309522793365457063020344327 true (.node 42312747132841149731129029642794668499033112605478854007962086657027182404998773866565303245459717783140855447132270093143072 true .nil .nil) (.node 1192806631344280265850752449842213330778932294776616662980212153237508756073926855498430178345019248741403 true .nil (.node 675072184193747972 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 42312747132841149731129029642794668499033112605478854007962086657027182404998773866565303245459717783140855447132270093143072 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 429588065545120772 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 42312747132841149731125670025681451707031087938742173105533095273636234914850488960075651460330870528358910734920747466099744 true .nil .nil) .nil)) .nil) .nil))) (.node 359203856833983492 true (.node 309522793365457063020344327 true (.node 1532682635914218230702503446341208368455799900278359054 false (.node 41415954426169310573231990332001462698773349440891723392053503184585746 false (.node 265229855912313881796049209142506529727762367889318451585051390659823878869124595867511831 false (.node 494033358105694297874888757172835884713549267887893793045038739678504128037902015956604576468794053471796972752303964160441196454738707679474055037319172634020882988075 false (.node 7576654306162067083517458700798312189988894617956444498373804494108958250159788097465711624324585368595934961350910332670536734325253618162252677489330424448285182093433597245721266444232295231097684819801580629487948045086682452113379217969573266496 false (.node 67111938 true .nil (.node 1309539723781047431474341953887800897278675216458765 false (.node 3264659490723815923224897182249416654160504784959511304788091917242993699421005579516639957964330694167767488322297788027004275463816093242488525889686744049175819689815279649557668584863811768600372405623048927661039801990497947143339424922165690013906846037710273063379159354848818949548062025014075096513466518399129882995349478943200089907551194900047665588899409487901915551765795334160468339068007 true .nil (.node 30262100994 true .nil .nil)) .nil)) (.node 148936693083139 true (.node 1025 false (.node 67111938 true .nil (.node 1016542056878274539973766820106671353489458703658164562755408050410855470056133007162903881829444822204152800406977554725015098448836158554935041078296121446541981020175753350206904670129987145782616770348264944309285007375209844061533009862431420974451481251403210564145447822167112 true .nil .nil)) .nil) .nil)) (.node 13113279490 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213340109133652401603143265561747538502101764802404513808815712920558050894702214419317787 false (.node 67111938 true .nil (.node 19513662513808122746264069585320366882098187 true (.node 309522793365457063020344327 true .nil .nil) .nil)) (.node 11265 true (.node 56546008661856279049529690060931098194633978712522211252894846607814097939 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 79244807402499 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213340196417737920182810797304176014651438166657572007062770768571691749029152356696028187 false (.node 2166905443809244587291682202979777858469546969966294754797449187922483293827556016507785841688 true .nil (.node 248044609113091 true .nil .nil)) (.node 11265 true (.node 17089982466867630711754478937968540380206604949032069759265691623420172024761903011485984149734425 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 1016542056878274539973766820106671353489458703658164562755408050410855470056133007162903881829444822204152800406977554725015098448836158554935041078296121446541981020175753350206904670129987145782616770348264944309285007375209844061533009862431420974451481251403210564145447822167112 true .nil .nil)) (.node 27979586363743707148495685064898185063554276439602765417530305948938460384020368393010933350876482983187013046322348183754114308194233258005811369242382975119702795277652805644338837320843378683104396140183013375463953297928225394430343230363114224459189313 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 48313488277890559767012453442219936129250074166006222639785078717156370 true .nil .nil)) .nil) (.node 43085001768580561259934159648850953 false (.node 1122581694110335241894911993926075522342324072670221 false (.node 80414463889763022328983522840157195812163857714382455407774460538593704806790923567941606538113945383494909692957 true .nil (.node 7676640258 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050561905674 true (.node 309522793365457063020344327 true (.node 42312747132841149731125670025681451707031087938742173105533095273636234914850488960075651460330870528358910734920747466099744 true .nil .nil) (.node 480413823159678178892568867918541427350984267454687719266223244237352008199188 true (.node 309522793365457063020344327 true (.node 42312747132841149731129029642794668499033112605478854007962086657027182404998773866565303245459717783140855447132270093143072 true .nil .nil) (.node 1192806631344280265850752449842213330778932294776616662980212153237508756073926855498430178345019248741403 true .nil .nil)) (.node 1259500422653660164 true (.node 68786588675 true .nil .nil) .nil))) (.node 11265 true (.node 3794738405031335018281351522975712303044750380534479568895450966222103907385601045 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502864170037157705688154494012502404593003448166450265106 true (.node 309522793365457063020344327 true (.node 842601189939026222370948814519196044319697949494527460424500669457 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil) (.node 984663735356255555912443133728891157866512381510077515355850512807391557506976056134310247965720 true .nil (.node 2773634595927732947845668871336459310697472790378051259741074615776570022526232867708147216511373476032662493844505916093471 true .nil (.node 151580405040558289851481991786440086146298199493622428945203656560057636895727486244726699683056989788925335084467677949896297934695006746018360385564158569167733047342049019218243812522390924977702667124579860169411065602446010092603 true .nil .nil)))) .nil) (.node 1366086367706862223125340483226467294865080752016843899525434347411610149853910967317 true .nil (.node 3626514452020989584131588257847734507099972631621063319423690577125242434784365294886211260506299264056552338460 true .nil (.node 2720709839233597271080863592444125164664809000956877380128534197729627409531666192118986306346033633924978744318662542476791183593519116260238739732676468330652713 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 5165130265239398206449928697321950015212895764855973744563759465211765874847733753193777317939552895017877530775161670687 true .nil (.node 3855245273645630591042172490778994399207126922892375500519460454325284433184062990411587965978188827285097895258894138977993121341361110392165716706235389637380848359490611967514034729011388746199529915082171574436341615010496123090776654933128313195993587249012360312102193774442006952196669654705424222941854612955892272072140096735619017207708074745560679394760585923895628892875057939156132651719461991 true .nil .nil)) .nil) (.node 4256585844598613575788164862918697125318309082870999890224142464009904049240782845040463977558216811779108641950209163080708407537779414193830229032939003427665825988645318232990935343745923921460914924813421336302862026549805453364750356657471247882713815854419142952380095368229283010403403164276107332998158754962842015512875395557503866741452277687054129706713337955401965844348183569763428 true .nil .nil)) (.node 1192806631344280265850752449842213330778932294776616662980212153237508756073926855498430178345019248741403 true .nil .nil)) (.node 755206519109536043918725406764816763170749229298073450247052413970694565787738979090939061737789602774948080687694236992885028131902542803358258202596067161114330503449769889967039524243218217440696081485206861598210490278329759834311740 true .nil (.node 617917318505480903780793757738950940890563125225927107386617711018373930595930670599380692553723111612349445844001144088714057048173423052455577741613917033652318904434650087515748974474257690156476247621130134262305214221129915939109212996087901962292521077826 true .nil .nil)))))) (.node 24028318276404416612767640515911793195329712782893531238437100294589510591869312916362838114893881122018580158650276245442151343114421283 false (.node 67111938 true .nil (.node 6881405762344284290516537861905358535962989960676243507949619313665218544098270728346217097130025593512987 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19513662513808122746264069420917952722299915 true (.node 309522793365457063020344327 true (.node 42312747132841149731129029642794668499033112605478854007962086657027182404998773866565303245459717783140855447132270093143072 true .nil .nil) (.node 1192806631344280265850752449842213330778932294776616662980212153237508756073926855498430178345019248741403 true .nil (.node 516296654254869508 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 42312747132841149731129029642794668499033112605478854007962086657027182404998773866565303245459717783140855447132270093143072 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 381166121820943364 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 1532682635914218230702503446341208368455799900278359054 false (.node 41415954426169310573231990332001462698773349440891723392053503186256914 false (.node 17799274329159068218763142113652027322612361771002239020111798208800990950980556303290164269179929 true .nil (.node 214367115463683 true .nil .nil)) (.node 48313488277890559767012453442219936129250074166006222639785078717156370 true .nil .nil)) .nil) .nil)) .nil) .nil))) (.node 14695646893524377516087974640889823915916230532773661786228825227814759805098710040772437885877848772819186228482073344808332488035234508098620238891581265288670911134180153680864115050258770401500113910906532595151927 false (.node 149260179991236056180654513065417193275676508848048450558255905227643501233028093247051301110341678455500488111974442796862089521884575119451963046237378402709517324666328925771513123105362993 false (.node 3057713525324045100221172270755590540088820923149831027820729565966657616364098091831872448241751438191787082590194723872263468907757437198094383528826569497284661080025278671215315429578952494184437410075057599593335227449 false (.node 9196189238151866301603119054242410679028318806738902030 false (.node 4310958249207628845648373705922283402925503533849794176797736937638329280363191553109396475276746080566521869525808059538127713735966831424857675403816982399161298009309678597685235461069060252142705059658288117830000663715627029207382607436987420138874992424333015467370443404208208663731541893627024725013158167376168184500789759105170898694178866266 false (.node 67111938 true .nil (.node 49208156882138772622115293909158012776306848796237488980188450258470994116779890746857375969144545261893593186664530290708151023379056524608812276270646936409129 false (.node 4669190516177526676426809185398725096386079998550272833326926253979603232553198808648225767642603235745289379041027656411227541190281578987439340870935271893520923030648093048210228348728654460612863943590831295835901034829219694933642926425121167262577731259028630361222808552469175336183042357253891873001187059125759247484702138743139908323477102394618302383092991265297205158974065913461103514197438847485382344600427522320320524030220568129391244470708286129095845431855910118035598214229506754182420175909763730688522809598997499313848501266282895262538465740993545436518217255602963090400554160217383466339181530271 true .nil (.node 32493792258 true .nil .nil)) .nil)) (.node 2393089 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420316096753050564686858 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 159855923313116141537395256696159868704505373708 false (.node 64245541345972698052194360926873085823135444788446371453818316959756767987766283885551438659768314858583987523603839439307136407618852588390939811815828330566584514160292760500712027782586737354856061083268343248591622620199452682068713165951038408703001153456472996172107578351765070161357127361795231908119945696747354909472275647231283954776 false (.node 67111938 true .nil (.node 49208156882138772622115293909158012776306848796237488980188450258470994116779890746857375969144545261893593186664530290708151023379056524608812276270649301998633 false (.node 1052957206287708904234805983792436669512513768103978631996622786385153526144461360148536200670887669987723339995093198760579838983036956913215100804563717322768449389245032165128449895797565164682517890786922654615661238536201126404177948618012543469815015185113887655843259532879694791029314914313789288680328514816039473359677459473328830606377314966282998335435298019572204698338605810532492612093356061611241452829016734209614917430291072407156156390267431438809324977335985109458945654225783363580734399956482855913849410561614877616752251113983145694688924938669675930048664013579659383633997968968859 true .nil (.node 32510573570 true .nil .nil)) .nil)) (.node 160757986829315 true (.node 68786588675 true .nil .nil) .nil)) .nil)) (.node 11938708482 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 25633930610551271041333605284548733471273719605927256260365123204808956099521769840654543539405849 false (.node 67111938 true .nil (.node 733258677752893755169440715151399564389986526910029187503284964836701663088498871726652621763118285863006013433106694977106914272592313954365436382188583 true (.node 309522793365457063020344327 true .nil .nil) .nil)) (.node 11265 true (.node 842601189939026222370948814519196044319697949494527460424500669457 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 73471515575299 true (.node 1025 false (.node 67111938 true .nil (.node 4578098428563434768534626020213032955112026118710460785480529973726422024049896745298239788547852790037228331481987282262488050234914431214518677728553202990433609038005555750534638405983673741139587432348473041156644327538225634482361308091404856898175200320854585374978566050177520132428125965388 true .nil .nil)) .nil) .nil)) .nil)))))))))
def atlas44Trie_15 : WordTrie := (.node 1293989119934463014220397716227326610879982749154836456974345030581813525232849992725 false (.node 108815087374030838880800530255099475890739656702189308250561252198344831737975060455999300928608700128627249719834971939878765257841408307187466102650919 false (.node 529545713551874351327546864168500162772078553686946231988288155957598581426888786540825458159865563347313075370732080479019640283775393300773971477510899401464701136512022539660491906573997694296982124024563099119391800 true .nil (.node 11265 true (.node 1532682635914218230702503446341208368455799900278359054 false (.node 147469710068920289170642993364504156078966693171107704181233879043158942945533381171838215785549557889460209478450852154738771240590221464873899228579213040367284729743301187975656748477771449916307630395588821584775100827200945530405411223787945480945499954530868264298674795649446300779273250844668149192934029454712608644732957145670561539885989699375212959461163806716871158175594195669268505684449692776 true .nil (.node 19513662513808122746264069420917952721454091 false (.node 309522793365457063053888519 true .nil (.node 302455642222033196378661314226573349601599928397220106634170138353417101205878628484239146971613273972680865696764561935961205836786493021355294746817172918378041804630207017754252624026197337817779649716221087873086507254376421644652652119822388931262764755815863694695685005553944484060636951996556262536136501513450742352113313012476655858813504601 true .nil .nil)) .nil)) .nil) .nil)) (.node 52852333394947 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 19181584157976286486223062017354293458708596382674659027698383167692693851771432800121082115754661207396188533239071042248806313985910419846200208422 true (.node 309522793365457063020344327 true (.node 42312747132841149731125670025681451707031087938742173105533095273636234914850488960075651460330870528358910734920747466099744 true .nil .nil) (.node 43085001768580561259934159648850953 false (.node 345562272400737820712437473134159468382854862012479641594164186318636268716502986952462548700469446239069454200703788596748199410615323514539296908315967482606128170 true .nil (.node 19513662513808122746264069420917952725431307 true (.node 309522793365457063020344327 true .nil .nil) .nil)) (.node 1318055602944785412 true .nil .nil))) (.node 11265 true (.node 56546008661856279049529690060931098194633978712522211252894846607814097939 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 102856590568728787604593049832585768537186290134570390012849168 true (.node 309522793365457063020344327 true (.node 12555736153409275745911502085687980105413309225487695332367 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil) (.node 716050539963602529147637017997055319879768238452610030548419473153674195123237436231633192562864896898557163928933673770852868702150749587739255135158078188858528368259709578365364282607327561645106 true .nil (.node 2050496084286824030465089984831091667234696608548526193687673442937727948164175926518307446642201882824929314967586702080112693299789237412217248975403644032049185448328707888578909773739377966207043117455364022444210673169465 true .nil .nil))) .nil) (.node 892386527127563125095702621962678545876802627691266830254242616073705484932502351985909436321510694230512866087309861148450894349310284867771668057025583494363958154374653006586128890927 true .nil (.node 2467188684075949432822557951998353444548183652383598616038867287664134760878021688994308097697966062187646420102784423182799629941429645849113760100005206704679459822707504395155140881796779939168999884990994986038 true .nil (.node 1850105855290353600898417232993335325815770673151736298531363181144769975214684571434980363705569787147670530450209931397891673745291930112259756499314376990249637855036754874565864478869730826034522357227652116755013015339544873106383687069172162823076361576598595 true .nil .nil)))) (.node 357161384631723800450683643760956339383262682539747785922179855897697692844350568028862723125855164559636455709250050595785542689 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 815907066716608349379626512119517745698622802310907315387712285558001984589468373869815155843972438039296379125929878955452575603221762940254807128425196451006163463448565195486243134511 false (.node 1645675100660548344587647565659743908798579798468105296636425909961761674448192002395270733543233148585545367565357316772838057190743246067649688631385829500726619178430335308833734209232501296810537509412130898515426460370057664076860 false (.node 1257435037209348570842736734951663831682181006758944129941837127842379165898435248320316540722584411784860110561802967719072320912779194227843834805735539446005234948599354990512995435095777418457115141149379994799154477445740631093346128347623085248979139880497972201414708542425398345 false (.node 25927928909507891354362202275182800625048511149415775104743307240392293904494720794498510016133781890868887270530847241523398656406003887907974555690101901715300646001768058761737682358755507168389479154432779444934921315263196360428279820668258796990073574832145009068961512922710993292055880674269086082190230422609 false (.node 9196189238151866301603119054242410679028318810313221134 false (.node 36839067161393893778282503380620767790888707854449134545974349018788848189235836130751219984982613202659454239921665314321131122916586593311277956914966687357079781325898471611522889238569294084673875615240638492336914974799161244965674653480990085572703135577113755825005875801962015377260896619134235255322106743606964693317190535859892772048889938634353881706442542841844944446256117038266622091492205034824429476889382845959450471044420209778 true .nil (.node 3300353 true (.node 68786588675 true .nil .nil) .nil)) (.node 159855923313116141537395256696159868708079692812 false (.node 549005433023302981378979769609817325752532236341687704053138975331336970982335238539905119472130753692605075877464838507479083992082477851917899337159532611222414593019180546757390316353336683589069089883944904095046452244921914760748971203929870133443230651000291315398850727212458287077092323011863654470383354592634732693905583302783470999670752965781889500006702456079645521783087609749007659276824011188408343626202910230744353737840 true .nil (.node 221652470682627 true .nil .nil)) .nil)) (.node 16234316802 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 25633930610551271041332587394292269758554315661132212521177977728562439254185619904339742392585241 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 97114589643779 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 14889878222123422311730891536156487621148000381252499128151942683417531029818047398448680874620304042261975931648817953226707257377441692002063771772179521258852092189203580504685849172823466264444688839275139971810248334337128619311644108085330846150250710141896041141017886964888273939307549361876080086482772616722688741949786892492488870786332076052020215156446562066345495649 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 64261629092867 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 10740463066117112861662757609855720398191684765860564593076042584188969908391972381125890425328619453974084067127072175993782882616729122980047039648864326975023682313873219536725291416275246422846705617639747768231123678431375331299337049864531506240 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 842601189939026222370948814519196044319697949494527460424500669457 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 1532682635914218239923239272647273208598336559626306574 true (.node 309522793365457063020344327 true .nil .nil) (.node 8050466949785512784711193795876497846693264267308143050267437528812306905159229828746568918175351494107009433745271961392769538505448421392495934832494325991211952667014454366336908575797327357620737233586172730828100075484984369273606419363482432760344024899844234177090437630833675920643146 true .nil .nil)) .nil) (.node 9413421081429218831300159428737972820199409520360337864625181287750279666959816113697768308456813415305508127966440779180920274513868431849783346135414686635055736557254530714803313974110685620587183508764472592608855890824099727295021523320962944917385983179843805458139014140999 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 8278992972060805737827970755828049753072857108328681969875444383499345723890594419455797012409586341921524844927806308436114833537996784864644816998733367355817660673997447675640418362834378535269016665466167606726108212919717654152886864666035007637878881364093880756310578861127 false (.node 13701867021357966678088059927960030422616609897511239757085482406822132849181774423616956504445323570434863668820403950717451332008547641453588514268537203871833104501949952000160695279836221965280370192427564725851155416300422120668282995095318471110930884624016915822350541032236790786918858104030133574837449368310496150275156 false (.node 158883654258342170004960818466424731738527202948368789287340375240899761860053186757633217778093215007497651520808388750602409103386092111081001041683254183755977362446857101798542241088861542887631374917166590004632636018849841634558125659224400608997082020649319020610816829150586668617564303957249104004709795018113526607998683298780590762348603845278849136644545823839 false (.node 3301639307997723096913613482723700898235156188714329563917183960089119944339800125954896849121084165705723575304508928434670663687250389535579899810684124758789410210691532448681941485195552551242245374773227804988219116090215753522281547582626455416418974710500338872887081395613446160880275230958292036324620607188252048381236398281912935665812923827624467829042097452113116871673479580590270777918567 false (.node 9196189238151866301603119054242410679028318815565591566 false (.node 70618570828489241981873976122683370495270122092378917436857604519955376550341622394983318537731140535134670469270018446198969719977920310796199186107237380807012295284288783446543121362699189708088432487475806233751950372268300087441357088606956231656072025102748637815454236217610290253507083170576004611326992549447907056675567984468863028509429175666792784852875606493200235096205627408557634028009994953489390118511907983868143351537673055558808102345291170497471907379336464186852645632679978962630047424952642807270534 true .nil (.node 4623361 true .nil .nil)) (.node 590474697951866607892678662423478901684085444978856655571073992386344987741252808812352824526425211220000197549416364619988391532842582569990402830037883269457858016361395442733749620975365690316860580269156896731355810493410003512000756747178737224998533388330607702272306613883073286969124691394193831777129108880711947803798445784101023459363998650553500614622420988852373315390705709020535906480814059704935315643306492050650967658182482558604304481042763470604672717789764564918162133193028054362727492269191127972098032487861473820186045844954620578188233872 true .nil .nil)) (.node 22560234498 true (.node 68786588675 true .nil .nil) .nil)) (.node 132304213773315 true (.node 68786588675 true .nil .nil) .nil)) (.node 83643407649795 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 89615194800833990591097990986527157022452497578286694558551972849651659140257866804190929233439527902058132429551780046291692320592217069025093051176057354482489189180217574497015328538690182591031549331091091502224281636802691779728343971275041927800972219625562293063237084928484018118844273313908428097315440871398572438241329172141328516184 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 12555736153409275745911502085687980105413309225487695332367 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 38083839493294090241072573957340568954164340592917230072109388076720727978302575190916786035751879566218764532589943466089334573559637232986305090004143039340130231037046895689904699137451470513576130035628660247162251190297827822419694941658937874298316711893935912194672523889409461063452429387 false (.node 149260179991236056180654513065417193275676508848048450558255905227643501233028093247051301110341678455500488111974442796862089521884575119451963046237378402709517324666328925771513123105838129 false (.node 279303332734371199874729726430939706248506456372519784821549281693274906915321125746403987083304621643650914482076684097452702371072774260104901414473853164758318375307963638016809320649114055453386923604514520342531080768037332469906693613854176596091410844484366560325 false (.node 6796290667587029415770277867291725904736547531985874720075975683727989518171259516887114506403232354938857415507588228724804301388696671193452036292081741906001208252085006382302090587873737724783319631863120509829075563818824167313748212622605190465832763983275425100689534527505857246143920848243823287750266650912427729894643901920498647184960665181510985538617160276650349802239453003917663981683407833670545711917748195732439997713503750984715332855623096148039734130778977050085331466052732799059150103842888530409537317541321472771638860999213823417525897022691792200153605023137742295755141535585843335900413499666910934277572703141060265195695109019382579708623495975204957024484562138389275180293614134298490598903695202306479503600977723797821262550467065859512782386298704585632556304798017276785313964033681289392237937656841973814975394185421254031819168453604558290132132618584318109791795907875942098828134790711175585513071383380415176741764120451696441104398322843161135054209831953508397216921374759062377614218277173969901089744768255203978411846967493836849194885472193363604480738612743452 true .nil (.node 191136509273091 true .nil .nil)) (.node 16653808642 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 99039053810691 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 1340093011998639584343075025436149456220380783774693990180941371529673640372769119519811908435570057894998491366322113530517413784289701002500907646708216709630896864518458765477829306994255487919966712402910640375322793243925435806188883206494063115908833785964073034491733257408390313409170032664862668489507826367427112899383909838169097270954859473667524941706333 false (.node 1699336495970331853700398347137429381815398291976984524782486300523164619218926440670891961415517765435551207332172739592904263991246070341679263731252509359836348980523002907455487367997892255214557182613052017709832603968141737075968736444929026940335438587622433141104646552326116742142144854644981241907654032414799645455097196765262740379959280671408533972448099134787428528117973312569729189972050385058368618 false (.node 20232271080982513604715656283749631857311027602827472220814031054182154793393907605667028513045506833922915147124440713370337836639830594434976674688899058456954747313817336707214762803066081243476662830100409076551330181793585320983910025554876941296672634188206509409024289580722303057468530694529478300948764050492107716077605511073591525595742147045761303106323634195039175526134669811135179676751608058996353038712277389030785928104154426942433891060853 true .nil (.node 184126132640771 true .nil .nil)) (.node 112922200347651 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 15469616539918738098202960050829638532160952575315052741396325612156139408367838096597275471389378303923909819301217145987989057749259011868885260724256215225841076326474541853487143423403952818146701908129829836663400847633764759202649430661112397471551765464136787392094481854935160775015193030959554682621781668251339733014451715185487389054656848144281834212822200868953184854829800019542175727811157852639776690255829689447154015801560602303989311293198640510185885337749728982115936792091440255 false (.node 84385036900917112769279584933675254654078376405969062399865075722524836880711528892334351168302379018990174418716998955455614590300054807465956923216572736648600655453601104546057900886463353749509629839734545755297165141897275391317536632207182351234147237077314668740520283173309935493762123 true (.node 68786588675 true .nil .nil) (.node 134228677940227 true (.node 68786588675 true .nil .nil) .nil)) (.node 3352482294626083417459964852659870997017257404805755210503737652035033421470442652491446804887612360597464842879115837146121514096021550677290813903994075842667767225133711618785138822232348724651890372182763666921415153939548204933019766963283071545815770361430348584371706874879496800511151244705591999034458468532670519494510684930730220931823436360684827604000100811025955374333867543560307114671268719799062490874298077571620949667109270641 false (.node 1730598490884633420818140421513783056173808784292232531846059155287705912600028393231183208133257655557106099284884454443332552543365068887032898601444859170029803619314965079576890947494010624654234219394046932286708215994457817058569647976731456470587225754366958622932728400619483993720198696628208787279220782438027080697830150523465719016663024144681540643893169802087106435476189694571000189382158380415603044342206471009815861725384515905695463026317555150138972165974704675315527612513649224291457 true .nil (.node 155946918702083 true (.node 68786588675 true .nil .nil) .nil)) (.node 1448112017194844874139894160796983538077318528793579372640153769030187839412793081925264680637364839420568891741026172892390992571009608513966271352828084914360253578782848630390461050368165641233711466558280944679149722696455198523998356634152709322959108529399180979324242612342381016092185663908353961689667658867589016995954317960014577509685975443094672773202875599908497171156016714841543428303148712727458974666002896470260430245065687647516156419147407911049399936200005692881073375648676778773184533871378297410646646867350206467443620879700059282575864903955661045623336532838506978098802068253253215800477915089453105588076666919515885530576722589513632141273040676044509805743 false (.node 10662501545446105552327794891791985888477305622962480102128782163750509356298696342884608573752439745260918876229323330723306990591499194974007791890179836095110894003524840472032526655487621196476221221449143953964650940550495458675098954959800645950702353720600341846784503516377956264469190885521691934773924993338458193696564949676938031310108776042695328787596305556207762529 true .nil (.node 186050596807683 true .nil .nil)) (.node 4677216828249919302100514768281775768913746197721627177476774612505612326725690847499898422880614175689437897812749289408050634872138705466265278247390104373438399714134642379560658552391002126724687293931254344293845851504154709898204619326144537724141963118272293297323280780924947582057407169630821453 false (.node 265229855912313881796049209142506529727762367889318451585051390659823878869124595869064215 false (.node 271597710873217730655530177497013189685749815508895594937578706172445796367844583294219111825587407900242336809337425244179586029152498605592946777180913742783019264967765792594990 true .nil (.node 28399557634 true .nil .nil)) (.node 166943578713091 true (.node 68786588675 true .nil .nil) .nil)) (.node 8578864858157396254748377173220608443392510601140216483627768709569533629868742698803239059586109697050274837313690398975958782363346171376321218915745177219831457265761615732964195717434713846449814892594464789594136715405872737362272488283723657234443999308629598796047054380175741356915036136611299656897784719196732671443102446215706704665736833099828632086482329434834183911021708828446904026975597944642997886210929456007928687805835147515127278196172378112236289536323259632574570815107338343420036516560455933625477 false (.node 75335182238940088742732751292353828282599986671136421551119 true .nil (.node 19513662513808122746264069420917951348956171 true (.node 309522793365457063020344327 true (.node 284298095959929306530599334415490040992720150636336633999500691602596794521976092500998487453358003999830515653867063007920878945267475193326391774719495710788741182476606495108888673689209358761844539403678041367277173862400299742473058407724888700992720735897366051945283271575065429410601659186859353828515985055874100820244594317808208328153780298617518047966346150228469097626039825934641407329675883534983021980234246730807398406367814626304841621209859362948210037236012639719069878408911425023570390381787093434237092970815089684901339269395167320344528966147090890306214760769837972154329633963027934396269666570043739297 true .nil .nil) .nil) .nil)) (.node 2040086675968772298530814081237150513208113039706181160639241828661000666553061439551272323296196846461442989725369465773601980579621086556899505453682335369113869783692294561088498747617210686871625772837814579817837916600971449956904828692967854669793271018893719785368999253828512208856389836549921123667451950830232869668888709580692998142167682277056884996367429361921398657612553345474564465887715925546850337898 true .nil (.node 2257706233704902561763936123698403301913936021572409312275360871171620366992495718402798741080448710102018982788541351102368615298531017112926183375592222481769693648550101482584623440735832010993379849344266691979226101077332940592386056742614577525647240251947707818759641205205094353332882475799323623025184037867676194754123886859970038904168602265233745236032249258994780007504697831437467002927092864702353838021308824116966820486050225828915238833445249095639663552530740213411800490602104332278812789236379112980827205883145709764227455019764080822164670435110724840472234999234673095400704507267357037291727233026905880971371399451677655200637929395012880135646434103499135544430454219429103484855243141774445226620372427294518983932825540336771890900659775730880310478143487596654657452121298002169688931029528903716063120732814843473464668210934602093801002810839158596312439606942291536928110099990405877458126116377195013418241186945076248699909183747362408927266554437964931063105401553470813180471595522143889932210029155672889392473259077670420469814674814808004618349876133130468177532471817225729744788178495303844317624897506847340328320289602940400298537000957331057195811741233223074550857798324174140000552797627836461373686622335882606371172477947195061690173225314426956106324664380267463040879951387566272220865732588428341624039737615610112954009426237473606965763731115500716208986156922821175096025071531455832866464190732680957300 true .nil (.node 293333736065355735064008285854089527305386602494843642707172200567621900108860743095799325113828557018921862295427611552366165586570112635957915385272451941213811830071678546407296063347903513800713855920599930201730095899117230343598039026364515860865704674028056902785105861293629495845983972521338425095795062936733729897377610015192898985790809666431603474695139658240995181334611427448466612001889818497558785154841502899686853557255325309805748443759383094459390167939337954364183393497532939969695553025155297347282364974483908926703989279927285907859018847270084124515142762246021657574272333724303771472572377151713977659294401192905892 true (.node 309522793365457063020344327 true .nil .nil) .nil)))))))))))))

def atlas44Trie : Fin 16 → WordTrie
  | ⟨0, _⟩ => atlas44Trie_0
  | ⟨1, _⟩ => atlas44Trie_1
  | ⟨2, _⟩ => atlas44Trie_2
  | ⟨3, _⟩ => atlas44Trie_3
  | ⟨4, _⟩ => atlas44Trie_4
  | ⟨5, _⟩ => atlas44Trie_5
  | ⟨6, _⟩ => atlas44Trie_6
  | ⟨7, _⟩ => atlas44Trie_7
  | ⟨8, _⟩ => atlas44Trie_8
  | ⟨9, _⟩ => atlas44Trie_9
  | ⟨10, _⟩ => atlas44Trie_10
  | ⟨11, _⟩ => atlas44Trie_11
  | ⟨12, _⟩ => atlas44Trie_12
  | ⟨13, _⟩ => atlas44Trie_13
  | ⟨14, _⟩ => atlas44Trie_14
  | ⟨15, _⟩ => atlas44Trie_15
  | ⟨_ + 16, h⟩ => False.elim (by omega)

def W_Atlas44 (w : Word) : Prop := ∃ (c : Fin 16) (ns : List Nat), TrieMem ns (atlas44Trie c) ∧ w = decWord ns
def B_Atlas44 (w : Word) : Prop := ∃ (c : Fin 16) (ns : List Nat), TrieMem ns (atlas44Trie c) ∧ w = invWord (decWord ns)

theorem Atlas44_inv_iff (w : Word) : B_Atlas44 w ↔ W_Atlas44 (invWord w) := by
  constructor
  · rintro ⟨c, ns, hm, rfl⟩; rw [invWord_invWord]; exact ⟨c, ns, hm, rfl⟩
  · rintro ⟨c, ns, hm, hw⟩; exact ⟨c, ns, hm, by rw [← hw, invWord_invWord]⟩

def atlas44ObsU : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 222, .neg 151, .neg 173, .pos 1, .pos 151, .neg 172, .neg 248, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 250, .neg 151, .neg 173, .neg 197, .neg 224, .pos 1, .pos 197, .pos 173, .pos 151, .neg 223, .neg 270, .pos 1, .pos 223, .neg 151, .neg 173, .neg 197, .pos 1, .pos 173, .pos 151, .neg 222, .neg 249, .neg 316, .neg 324, .neg 336, .neg 352, .neg 1, .pos 7, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 222, .neg 151, .neg 173, .pos 1, .pos 151, .neg 172, .neg 248, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas44ObsV : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 16, .neg 28, .neg 44]
  | ⟨1, _⟩ => [.pos 1582, .pos 1337, .pos 1135, .pos 959, .pos 248, .pos 172, .neg 151, .neg 1, .pos 173, .pos 151, .neg 222, .neg 1, .pos 249, .pos 222, .neg 151, .neg 173, .neg 1, .pos 197, .pos 173, .pos 151, .neg 223, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 270, .pos 223, .neg 151, .neg 173, .neg 197, .neg 1, .pos 224, .pos 197, .pos 173, .pos 151, .neg 250, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 288, .pos 250, .neg 151, .neg 173, .neg 197, .neg 224, .neg 1, .pos 251, .pos 224, .pos 197, .pos 173, .pos 151, .neg 271, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 318, .pos 271, .neg 151, .neg 173, .neg 197, .neg 224, .neg 251, .neg 1, .pos 272, .pos 251, .pos 224, .pos 197, .pos 173, .pos 151, .neg 304, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 319, .pos 304, .neg 305, .neg 821]
  | ⟨2, _⟩ => [.pos 334, .pos 323, .pos 315, .pos 302, .pos 248, .pos 172, .neg 151, .neg 1, .pos 173, .pos 151, .neg 222, .neg 1, .pos 249, .pos 222, .neg 151, .neg 173, .neg 1, .pos 197, .pos 173, .pos 151, .neg 223, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas44ObsM1 : Word := [.pos 1]
def atlas44ObsM2 : Word := [.pos 172]
def atlas44ObsM3 : Word := [.neg 151]
def atlas44ObsPre : Word := [.pos 3, .neg 5]
def atlas44ObsTail : Word := [.neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
def atlas44ObsP1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 46, .neg 70, .neg 95, .pos 1, .pos 70, .neg 94, .neg 160, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 16, .neg 28, .neg 44, .pos 1, .pos 28, .neg 46, .neg 68, .neg 117, .neg 137, .neg 156, .neg 179, .neg 1, .pos 7, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 46, .neg 70, .neg 95, .pos 1, .pos 70, .neg 94, .neg 330, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas44ObsQ1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 16, .neg 28, .neg 44]
  | ⟨1, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 94, .neg 70, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 94, .neg 70, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 203, .pos 180, .pos 157, .pos 139, .pos 95, .pos 70, .neg 46, .neg 1, .pos 68, .pos 46, .neg 28, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas44ObsP2 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 248]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 223, .neg 151, .neg 173, .neg 197, .pos 1, .pos 173, .pos 151, .neg 222, .neg 249, .pos 1, .pos 222, .neg 151, .neg 173, .pos 1, .pos 151, .neg 172, .neg 248, .neg 302, .pos 1, .pos 248]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 151, .neg 172, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 248]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas44ObsQ2 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 151, .neg 1, .pos 173, .pos 151, .neg 222, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 249, .pos 222, .neg 151, .neg 173, .neg 1, .pos 197, .pos 173, .pos 151, .neg 223, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 270, .pos 223, .neg 151, .neg 173, .neg 197, .neg 1, .pos 224, .pos 197, .pos 173, .pos 151, .neg 250, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 288, .pos 250, .neg 151, .neg 173, .neg 197, .neg 224, .neg 1, .pos 251, .pos 224, .pos 197, .pos 173, .pos 151, .neg 271, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 318, .pos 271, .neg 151, .neg 173, .neg 197, .neg 224, .neg 251, .neg 1, .pos 272, .pos 251, .pos 224, .pos 197, .pos 173, .pos 151, .neg 304, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 319, .pos 304, .neg 305, .neg 958]
  | ⟨1, _⟩ => [.neg 151, .neg 1, .pos 173, .pos 151, .neg 222, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.neg 151, .neg 1, .pos 173, .pos 151, .neg 222, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 352, .pos 336, .pos 324, .pos 316, .pos 249, .pos 222, .neg 151, .neg 173, .neg 1, .pos 197, .pos 173, .pos 151, .neg 223, .neg 1, .pos 270, .pos 223, .neg 151, .neg 173, .neg 197, .neg 1, .pos 224, .pos 197, .pos 173, .pos 151, .neg 250, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas44ObsP3 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 248, .pos 172]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 223, .neg 151, .neg 173, .neg 197, .pos 1, .pos 173, .pos 151, .neg 222, .neg 249, .pos 1, .pos 222, .neg 151, .neg 173, .pos 1, .pos 151, .neg 172, .neg 248, .neg 302, .pos 1, .pos 248, .pos 172]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 151, .neg 172, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 248, .pos 172]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas44ObsQ3 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 1, .pos 173, .pos 151, .neg 222, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 249, .pos 222, .neg 151, .neg 173, .neg 1, .pos 197, .pos 173, .pos 151, .neg 223, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 270, .pos 223, .neg 151, .neg 173, .neg 197, .neg 1, .pos 224, .pos 197, .pos 173, .pos 151, .neg 250, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 288, .pos 250, .neg 151, .neg 173, .neg 197, .neg 224, .neg 1, .pos 251, .pos 224, .pos 197, .pos 173, .pos 151, .neg 271, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 318, .pos 271, .neg 151, .neg 173, .neg 197, .neg 224, .neg 251, .neg 1, .pos 272, .pos 251, .pos 224, .pos 197, .pos 173, .pos 151, .neg 304, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 319, .pos 304, .neg 305, .neg 958]
  | ⟨1, _⟩ => [.neg 1, .pos 173, .pos 151, .neg 222, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.neg 1, .pos 173, .pos 151, .neg 222, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 352, .pos 336, .pos 324, .pos 316, .pos 249, .pos 222, .neg 151, .neg 173, .neg 1, .pos 197, .pos 173, .pos 151, .neg 223, .neg 1, .pos 270, .pos 223, .neg 151, .neg 173, .neg 197, .neg 1, .pos 224, .pos 197, .pos 173, .pos 151, .neg 250, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private theorem atlas44Trie_0_ok : checkTrieNfa4 m4_1 atlas44Signed atlas44Trie_0 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas44Trie_1_ok : checkTrieNfa4 m4_1 atlas44Signed atlas44Trie_1 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas44Trie_2_ok : checkTrieNfa4 m4_1 atlas44Signed atlas44Trie_2 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas44Trie_3_ok : checkTrieNfa4 m4_1 atlas44Signed atlas44Trie_3 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas44Trie_4_ok : checkTrieNfa4 m4_1 atlas44Signed atlas44Trie_4 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas44Trie_5_ok : checkTrieNfa4 m4_1 atlas44Signed atlas44Trie_5 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas44Trie_6_ok : checkTrieNfa4 m4_1 atlas44Signed atlas44Trie_6 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas44Trie_7_ok : checkTrieNfa4 m4_1 atlas44Signed atlas44Trie_7 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas44Trie_8_ok : checkTrieNfa4 m4_1 atlas44Signed atlas44Trie_8 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas44Trie_9_ok : checkTrieNfa4 m4_1 atlas44Signed atlas44Trie_9 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas44Trie_10_ok : checkTrieNfa4 m4_1 atlas44Signed atlas44Trie_10 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas44Trie_11_ok : checkTrieNfa4 m4_1 atlas44Signed atlas44Trie_11 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas44Trie_12_ok : checkTrieNfa4 m4_1 atlas44Signed atlas44Trie_12 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas44Trie_13_ok : checkTrieNfa4 m4_1 atlas44Signed atlas44Trie_13 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas44Trie_14_ok : checkTrieNfa4 m4_1 atlas44Signed atlas44Trie_14 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas44Trie_15_ok : checkTrieNfa4 m4_1 atlas44Signed atlas44Trie_15 true [0] m4_1 false [] = true := Eq.refl true

private theorem atlas44Trie_all_ok : ∀ c : Fin 16, checkTrieNfa4 m4_1 atlas44Signed (atlas44Trie c) true [0] m4_1 false [] = true
  | ⟨n, hn⟩ => by
    match n, hn with
    | 0, _ => exact atlas44Trie_0_ok
    | 1, _ => exact atlas44Trie_1_ok
    | 2, _ => exact atlas44Trie_2_ok
    | 3, _ => exact atlas44Trie_3_ok
    | 4, _ => exact atlas44Trie_4_ok
    | 5, _ => exact atlas44Trie_5_ok
    | 6, _ => exact atlas44Trie_6_ok
    | 7, _ => exact atlas44Trie_7_ok
    | 8, _ => exact atlas44Trie_8_ok
    | 9, _ => exact atlas44Trie_9_ok
    | 10, _ => exact atlas44Trie_10_ok
    | 11, _ => exact atlas44Trie_11_ok
    | 12, _ => exact atlas44Trie_12_ok
    | 13, _ => exact atlas44Trie_13_ok
    | 14, _ => exact atlas44Trie_14_ok
    | 15, _ => exact atlas44Trie_15_ok
    | _ + 16, h => exact False.elim (by omega)

private theorem atlas44_obs_diag : ∀ i : Fin 3, W_Atlas44 (atlas44ObsU i ++ atlas44ObsV i)
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨4, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas44_obs_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas44 (atlas44ObsU i ++ atlas44ObsV j) :=
  fin3_lt_cases
    ⟨⟨15, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))), by rfl⟩
    ⟨⟨4, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
    ⟨⟨4, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))), by rfl⟩

private theorem atlas44_obs_ann : ∀ i : Fin 3, B_Atlas44 (atlas44ObsU i ++ ((List.replicate (4 + 1) atlas44ObsM1 ++ [atlas44ObsM2, atlas44ObsM3]).flatten ++ atlas44ObsTail))
  | ⟨0, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas44_obs_pre : W_Atlas44 (atlas44ObsPre ++ atlas44ObsTail) :=
  ⟨⟨9, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))), by rfl⟩

private theorem atlas44_obs_p1_diag : ∀ i : Fin 3, W_Atlas44 ((atlas44ObsP1 i ++ atlas44ObsM1) ++ atlas44ObsQ1 i)
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas44_obs_p1_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas44 ((atlas44ObsP1 i ++ atlas44ObsM1) ++ atlas44ObsQ1 j) :=
  fin3_lt_cases
    ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))), by rfl⟩
    ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))), by rfl⟩
    ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))))), by rfl⟩

private theorem atlas44_obs_p2_diag : ∀ i : Fin 3, W_Atlas44 ((atlas44ObsP2 i ++ atlas44ObsM2) ++ atlas44ObsQ2 i)
  | ⟨0, _⟩ => ⟨⟨13, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨4, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas44_obs_p2_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas44 ((atlas44ObsP2 i ++ atlas44ObsM2) ++ atlas44ObsQ2 j) :=
  fin3_lt_cases
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
    ⟨⟨4, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))), by rfl⟩
    ⟨⟨4, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))), by rfl⟩

private theorem atlas44_obs_p3_diag : ∀ i : Fin 3, W_Atlas44 ((atlas44ObsP3 i ++ atlas44ObsM3) ++ atlas44ObsQ3 i)
  | ⟨0, _⟩ => ⟨⟨13, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨4, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas44_obs_p3_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas44 ((atlas44ObsP3 i ++ atlas44ObsM3) ++ atlas44ObsQ3 j) :=
  fin3_lt_cases
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
    ⟨⟨4, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))), by rfl⟩
    ⟨⟨4, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))), by rfl⟩
end

/-- Concrete `EmThreeFactorObsSchema 4` (`1^5`, 4-way coupled active `e4`) instantiation on `Cpl_4way_R5L7R5R5_zc6e4(13750)`! -/
def atlas44ObsE4Schema : EmThreeFactorObsSchema 4 W_Atlas44 B_Atlas44 where
  u := atlas44ObsU; v := atlas44ObsV; hdiag := atlas44_obs_diag; hupper := atlas44_obs_upper
  m1 := atlas44ObsM1; m2 := atlas44ObsM2; m3 := atlas44ObsM3; pre := atlas44ObsPre; tail := atlas44ObsTail
  hann := atlas44_obs_ann; hpre := atlas44_obs_pre
  p1 := atlas44ObsP1; q1 := atlas44ObsQ1; hdiag1 := atlas44_obs_p1_diag; hupper1 := atlas44_obs_p1_upper
  p2 := atlas44ObsP2; q2 := atlas44ObsQ2; hdiag2 := atlas44_obs_p2_diag; hupper2 := atlas44_obs_p2_upper
  p3 := atlas44ObsP3; q3 := atlas44ObsQ3; hdiag3 := atlas44_obs_p3_diag; hupper3 := atlas44_obs_p3_upper

theorem atlas44NFA4_certifies : NFAPromiseCertifies atlas44NFA4 W_Atlas44 B_Atlas44 := by
  constructor
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_1 atlas44Signed rfl (atlas44Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact (evalNfa4Nat_iff m4_1 atlas44Nfa4OpNat ns hpd.1).mp hc.2.1
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_1 atlas44Signed rfl (atlas44Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    intro hacc
    rw [← decWord_invWordNat hpd.1] at hacc
    have ht := (evalNfa4Nat_iff m4_1 (signedOpAt atlas44Signed) (invWordNat ns) (invWordNat_ge_one hpd.1)).mpr hacc
    rw [hc.2.2] at ht; cases ht

/-- Concrete `ActiveEmSideBSchema 4` instantiation for `Cpl_4way_R5L7R5R5_zc6e4(13750)`! -/
def atlas44SideBSchema : ActiveEmSideBSchema 4 W_Atlas44 B_Atlas44 where
  obs := atlas44ObsE4Schema
  A4 := atlas44NFA4Dec
  hA4 := atlas44NFA4_certifies

/-- `[机证]` 44TH ATLAS FAMILY `Cpl_4way_R5L7R5R5_zc6e4(13750)` (`68`c / `76` AST, `5,646` UNFILTERED WORDS):
    Direct instantiation of `theorem_general_em_3factor_obs_forces_rK_ge_4_every_field` at `m = 4` (`1^5`)
    proves `4 <= r_K` over EVERY `[FieldK K]` (char 0 AND every finite characteristic), 100% constructively! -/
theorem theorem_Atlas44_Cpl4wayR5L7R5R5Zc6E4_rK_ge_4_every_field (K : Type) [FieldK K] :
    utCpl4wayR5L7R5R5Zc6E4.isClosed 0 = true ∧
    utCpl4wayR5L7R5R5Zc6E4.astSize = 76 ∧
    (∀ w, B_Atlas44 w ↔ W_Atlas44 (invWord w)) ∧
    (∀ w, W_Atlas44 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas44 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas44 B_Atlas44) := by
  refine ⟨utCpl4wayR5L7R5R5Zc6E4_isClosed, utCpl4wayR5L7R5R5Zc6E4_astSize, Atlas44_inv_iff, ?_, ?_,
    theorem_general_em_3factor_obs_forces_rK_ge_4_every_field K 4 W_Atlas44 B_Atlas44 atlas44ObsE4Schema⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_1 atlas44Signed rfl (atlas44Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_1 atlas44Signed rfl (atlas44Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩

/-- `[机证]` 44TH ATLAS FAMILY CROWN JEWEL (`Cpl_4way_R5L7R5R5_zc6e4(13750)`, `68`c / `76` AST, `5,646` UNFILTERED WORDS):
    Direct instantiation of `theorem_universal_dormant_vs_active_em_dichotomy` at `m = 4` proves
    EXACT Side-B `4 = r_K = r_+ = r_NFA` over EVERY `[OrderedFieldK K]` (pushing cumulative Atlas
    to `44 / 44` and `85,554 > 85,000` unfiltered words via 4-way coupled `T4096` engine!), 100% constructively! -/
theorem theorem_Atlas44_Cpl4wayR5L7R5R5Zc6E4_exact_rK_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utCpl4wayR5L7R5R5Zc6E4.isClosed 0 = true ∧
    utCpl4wayR5L7R5R5Zc6E4.astSize = 76 ∧
    (∀ w, B_Atlas44 w ↔ W_Atlas44 (invWord w)) ∧
    (∀ w, W_Atlas44 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas44 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas44 B_Atlas44) ∧
    SignedPromiseCertifies (decNfaToNonNeg K atlas44NFA4Dec).rep W_Atlas44 B_Atlas44 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_Atlas44 B_Atlas44) ∧
    NonNegPromiseCertifies (decNfaToNonNeg K atlas44NFA4Dec) W_Atlas44 B_Atlas44 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_Atlas44 B_Atlas44) ∧
    NFAPromiseCertifies atlas44NFA4 W_Atlas44 B_Atlas44 := by
  have hbase := theorem_Atlas44_Cpl4wayR5L7R5R5Zc6E4_rK_ge_4_every_field K
  have hdich := (theorem_universal_dormant_vs_active_em_dichotomy K).2 4 W_Atlas44 B_Atlas44 atlas44SideBSchema
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1,
    hdich.1, hdich.2.1, hdich.2.2.1, hdich.2.2.2.1, hdich.2.2.2.2.1, hdich.2.2.2.2.2⟩

end Track74A1Atlas44SideB
