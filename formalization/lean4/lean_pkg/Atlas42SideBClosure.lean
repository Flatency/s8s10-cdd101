/-!
# Sprint 73G1 Pillar 2 (42nd Atlas Family -- HISTORIC FIRST `T4096` `4,096+`-Word Single Family & SMASHING `78,000+` Words (`78,230` Total!)):
# `Cpl_3way_R5L7R5_zc6e4(10604)` (`58`c / `66` AST, `4,384` Unfiltered Words)
# Exact Side-B Closure `omega = 3 < 4 = r_K = r_+ = r_NFA` Over Every `[OrderedFieldK K]` -- Pure-Kernel Constructive Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  100% constructive foundations (strictly `[propext, Quot.sound]` only!).
* **MAXIMAL SYMMETRIC `K_4`-FREE 3-WAY COUPLED ACTIVE-`e4` SIDE-B CLOSURE (FIRST `T4096` ENGINE!)**:
  `utCpl3wayR5L7R5Zc6E4 = (lam x. ((R_5 x)(L_7 x))(R_5 x)) zc6_e4` (`58`c / `66` AST, zero Church numerals!)
  activates `EmThreeFactorObsSchema 4` (`1^5`, `mid = [1, 1, 1, 1, 1, 121, -108]`) at step `10,604`
  (`2,192` pos + `2,192` neg = `4,384` unfiltered words, `maxL = 2,174 > 2,048`, strictly `K_4`-free `omega = 3`,
  setting an all-time single-family record and lifting the cumulative Pure-Kernel Atlas to
  `42 / 42` families & `78,230 > 78,000` unfiltered words!).
* Verified via 16-case strict-WHNF compressed weight-balanced 13-bit (`8192`) Radix Prefix Trie (`WordTrie`, `16` chunks) +
  zero-check signed-pair `T4096` NFA4 engine (`152` custom matrices, `init = 1, acc = 1`, `1,513` full, `1,357` zero, `±1 = I_4`).
-/

namespace Track73G1Atlas42SideB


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
--   (HISTORIC FIRST `T4096` + 13-BIT `8192` ENGINE: SUPPORTS UP TO `maxL = 4,095`, `3.2x` PREFIX SHARING!)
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
-- SECTION 6: 42ND ATLAS FAMILY `Cpl_3way_R5L7R5_zc6e4(10604)` (`58`c / `66` AST, `4,384` WORDS)
--   MAXIMAL SYMMETRIC `K_4`-FREE 3-WAY COUPLED ACTIVE-`e4` `1^5` OBSTRUCTION SIDE-B CLOSURE (`4 = r_K = r_+ = r_NFA`)
--   HISTORIC FIRST `T4096` SINGLE FAMILY BREAKING `4,096` WORDS -- PUSHES GLOBAL ATLAS TO `42 / 42` & `78,230 > 78,000` WORDS!
-- ============================================================================

def utZc6E4Body : UTerm := (.lam (.lam (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 5)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.app (.var 5) (.app (.var 6) (.var 0))))))) (.app (.var 1) (.var 0)))))))))))
def utDriver3wayR5L7R5 : UTerm :=
  (.lam (.app (.app (.app (.var 0) (.app (.var 0) (.app (.var 0) (.app (.var 0) (.var 0))))) (.app (.app (.app (.app (.app (.app (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.app (.var 0) (.app (.var 0) (.app (.var 0) (.app (.var 0) (.var 0)))))))

/-- `58`-cell / `66`-AST zero-Church closed UTLC term `utCpl3wayR5L7R5Zc6E4` (3-way coupled active-`e4` Side-B family). -/
def utCpl3wayR5L7R5Zc6E4 : UTerm := .app utDriver3wayR5L7R5 utZc6E4Body

theorem utCpl3wayR5L7R5Zc6E4_isClosed : utCpl3wayR5L7R5Zc6E4.isClosed 0 = true := rfl
theorem utCpl3wayR5L7R5Zc6E4_astSize : utCpl3wayR5L7R5Zc6E4.astSize = 66 := rfl

private def a42_d8 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a42_8_0_0_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨(.mat m4_0 m4_0 m4_1 m4_0), .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a42_8_0_0_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_0_0_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_0_0_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_0_0_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_0_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_0_0_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_1 m4_2 m4_0 m4_8), (.mat m4_11 m4_12 m4_5 m4_10)⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_0_0_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a42_8_0_1_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a42_8_0_1_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, (.mat m4_5 m4_6 m4_8 m4_12)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_13 m4_13 m4_15 m4_15)⟩
private def a42_8_0_1_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_0_1_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩
private def a42_8_0_1_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_0_1_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_1 m4_2 m4_13), (.mat m4_12 m4_0 m4_1 m4_4)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_4), .id⟩
private def a42_8_0_2_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_4 m4_0 m4_0), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_0_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_0_2_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_0_2_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_0 m4_4 m4_0 m4_0), .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_0_2_4 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_4 m4_0 m4_0), .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_0_2_5 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_4 m4_5 m4_0 m4_8), (.mat m4_6 m4_5 m4_11 m4_13)⟩ ⟨(.mat m4_2 m4_11 m4_0 m4_15), (.mat m4_6 m4_4 m4_4 m4_1)⟩ ⟨(.mat m4_1 m4_14 m4_0 m4_5), (.mat m4_5 m4_2 m4_12 m4_3)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a42_8_0_2_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_3 m4_13 m4_2 m4_6), (.mat m4_5 m4_4 m4_12 m4_2)⟩
private def a42_8_0_2_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_0_3_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_1 m4_1 m4_1 m4_6), (.mat m4_5 m4_8 m4_2 m4_2)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_0_3_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨(.mat m4_2 m4_11 m4_0 m4_4), (.mat m4_7 m4_8 m4_1 m4_4)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_0_3_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_1 m4_12 m4_10 m4_2), (.mat m4_3 m4_8 m4_4 m4_2)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a42_8_0_3_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_3 m4_0 m4_8), (.mat m4_8 m4_5 m4_10 m4_4)⟩ ⟨.id, .id⟩
private def a42_8_0_3_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a42_8_0_3_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a42_8_0_3_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a42_8_0_3_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a42_8_0_4_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a42_8_0_4_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_0_4_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_0_4_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_0_4_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .full⟩ ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_0_5_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_0_5_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_0_5_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_0 m4_1 m4_3 m4_4), (.mat m4_3 m4_1 m4_5 m4_5)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a42_8_0_5_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_0 m4_0 m4_1 m4_2), .full⟩ ⟨.id, .full⟩ ⟨.id, .id⟩ ⟨.id, .full⟩
private def a42_8_0_5_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩
private def a42_8_0_5_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a42_8_0_6_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a42_8_0_6_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a42_8_0_6_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨(.mat m4_0 m4_6 m4_3 m4_0), (.mat m4_1 m4_1 m4_5 m4_5)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_0_6_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a42_8_0_6_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_2 m4_4 m4_3 m4_0), .full⟩ ⟨.id, .full⟩ ⟨.id, .id⟩
private def a42_8_0_6_5 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_0_6_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩
private def a42_8_0_6_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_0_7_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨(.mat m4_9 m4_0 m4_1 m4_3), (.mat m4_8 m4_1 m4_9 m4_5)⟩ ⟨.full, (.mat m4_5 m4_0 m4_5 m4_1)⟩ ⟨.id, .id⟩
private def a42_8_0_7_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, (.mat m4_0 m4_0 m4_1 m4_4)⟩ ⟨.id, (.mat m4_4 m4_7 m4_2 m4_6)⟩ ⟨.id, .full⟩ ⟨(.mat m4_2 m4_4 m4_0 m4_0), .id⟩ ⟨(.mat m4_5 m4_5 m4_12 m4_1), .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_0 m4_0 m4_1 m4_0), (.mat m4_5 m4_5 m4_5 m4_7)⟩ ⟨(.mat m4_0 m4_6 m4_0 m4_6), (.mat m4_15 m4_5 m4_3 m4_12)⟩
private def a42_8_0_7_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, (.mat m4_4 m4_4 m4_4 m4_8)⟩ ⟨(.mat m4_1 m4_0 m4_1 m4_3), (.mat m4_5 m4_0 m4_12 m4_0)⟩ ⟨.full, .id⟩ ⟨.full, .id⟩ ⟨.id, (.mat m4_10 m4_7 m4_10 m4_12)⟩ ⟨.zero, .full⟩
private def a42_8_0_7_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_0_7_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_14 m4_5 m4_0 m4_2), .id⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.full, .id⟩ ⟨(.mat m4_6 m4_1 m4_6 m4_2), .full⟩ ⟨.id, .full⟩ ⟨(.mat m4_2 m4_1 m4_0 m4_7), .id⟩
private def a42_8_0_7_6 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_4 m4_0 m4_1 m4_4), .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_2 m4_3 m4_13 m4_0), .full⟩ ⟨.id, .full⟩
private def a42_8_0_7_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨(.mat m4_14 m4_0 m4_1 m4_0), .full⟩ ⟨.id, .full⟩
private def a42_8_1_0_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_8 m4_4 m4_11), .id⟩
private def a42_8_1_0_1 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_13 m4_2 m4_10 m4_0), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_1_0_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_12 m4_4 m4_15), (.mat m4_7 m4_12 m4_9 m4_1)⟩ ⟨.id, (.mat m4_8 m4_3 m4_8 m4_10)⟩ ⟨.id, .id⟩ ⟨(.mat m4_14 m4_2 m4_8 m4_4), .id⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_8 m4_7 m4_0 m4_1)⟩ ⟨.id, (.mat m4_0 m4_9 m4_12 m4_12)⟩
private def a42_8_1_0_3 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_10 m4_3 m4_4 m4_9), (.mat m4_15 m4_4 m4_3 m4_13)⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨(.mat m4_1 m4_4 m4_11 m4_4), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_1_0_4 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_9 m4_0 m4_0), (.mat m4_5 m4_3 m4_9 m4_7)⟩ ⟨.full, .id⟩ ⟨.id, (.mat m4_15 m4_9 m4_4 m4_3)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_1_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.id, .id⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_1_0_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_10 m4_15 m4_12 m4_15), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_1_1_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨(.mat m4_0 m4_1 m4_1 m4_4), .id⟩ ⟨(.mat m4_11 m4_1 m4_6 m4_5), .id⟩ ⟨(.mat m4_2 m4_1 m4_5 m4_12), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_1_1_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩
private def a42_8_1_1_2 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_9 m4_0 m4_9 m4_12), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩
private def a42_8_1_1_3 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_9 m4_0 m4_0 m4_4), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩
private def a42_8_1_1_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_2 m4_0 m4_1 m4_5), .id⟩ ⟨(.mat m4_0 m4_4 m4_8 m4_9), .id⟩ ⟨.zero, .full⟩
private def a42_8_1_1_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_9 m4_6), (.mat m4_9 m4_12 m4_3 m4_5)⟩
private def a42_8_1_1_6 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_7 m4_9 m4_4 m4_4), .id⟩ ⟨(.mat m4_8 m4_8 m4_4 m4_1), .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_0 m4_0 m4_5 m4_4)⟩ ⟨.id, (.mat m4_4 m4_10 m4_11 m4_12)⟩ ⟨(.mat m4_4 m4_3 m4_5 m4_10), (.mat m4_2 m4_0 m4_5 m4_0)⟩ ⟨.id, .id⟩
private def a42_8_1_1_7 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨(.mat m4_0 m4_4 m4_13 m4_12), (.mat m4_1 m4_15 m4_4 m4_0)⟩ ⟨(.mat m4_0 m4_0 m4_4 m4_8), (.mat m4_0 m4_5 m4_10 m4_0)⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, .full⟩ ⟨.id, .full⟩ ⟨.full, .id⟩
private def a42_8_1_2_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩
private def a42_8_1_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_1_2_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨(.mat m4_0 m4_1 m4_14 m4_14), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_1_2_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_0 m4_8 m4_6 m4_12)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_1_2_6 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨(.mat m4_8 m4_4 m4_3 m4_13), .full⟩ ⟨(.mat m4_5 m4_1 m4_1 m4_1), .id⟩ ⟨(.mat m4_2 m4_11 m4_4 m4_12), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, .full⟩
private def a42_8_1_2_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_1 m4_1 m4_2 m4_5), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_1_3_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨(.mat m4_5 m4_8 m4_14 m4_10), .full⟩ ⟨.zero, .full⟩
private def a42_8_1_3_2 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_6 m4_9 m4_4 m4_12), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_1_3_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_12 m4_8 m4_9 m4_3), .id⟩ ⟨(.mat m4_1 m4_0 m4_8 m4_1), (.mat m4_10 m4_8 m4_0 m4_1)⟩ ⟨.zero, .full⟩
private def a42_8_1_3_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_1 m4_0 m4_1 m4_1)⟩ ⟨.id, (.mat m4_8 m4_6 m4_11 m4_2)⟩ ⟨(.mat m4_1 m4_1 m4_1 m4_6), (.mat m4_8 m4_12 m4_2 m4_7)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩
private def a42_8_1_3_5 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_7 m4_1 m4_11 m4_5), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_1 m4_3 m4_4), (.mat m4_0 m4_2 m4_3 m4_5)⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_1_3_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩
private def a42_8_1_3_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, (.mat m4_1 m4_3 m4_5 m4_1)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_1_4_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, (.mat m4_9 m4_3 m4_4 m4_2)⟩ ⟨.id, .full⟩ ⟨(.mat m4_12 m4_0 m4_4 m4_0), (.mat m4_10 m4_5 m4_4 m4_14)⟩ ⟨.zero, .full⟩
private def a42_8_1_4_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩
private def a42_8_1_4_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_6 m4_6 m4_2), .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_1_4_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨(.mat m4_10 m4_0 m4_10 m4_11), .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a42_8_1_4_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.full, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_1_4_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_3 m4_3 m4_2 m4_14), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_1_5_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_1 m4_5 m4_15 m4_14), .full⟩ ⟨.zero, .full⟩
private def a42_8_1_5_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_1_5_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_5 m4_5 m4_7), (.mat m4_2 m4_0 m4_0 m4_7)⟩ ⟨.zero, .full⟩
private def a42_8_1_5_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, (.mat m4_10 m4_6 m4_9 m4_3)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_14 m4_7 m4_8 m4_0), (.mat m4_4 m4_4 m4_15 m4_8)⟩
private def a42_8_1_5_6 : T8 Nfa4SignedOp := T8.mk ⟨.full, (.mat m4_4 m4_1 m4_5 m4_1)⟩ ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨(.mat m4_0 m4_0 m4_3 m4_14), (.mat m4_0 m4_4 m4_7 m4_1)⟩ ⟨(.mat m4_11 m4_1 m4_2 m4_5), (.mat m4_10 m4_4 m4_5 m4_4)⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨(.mat m4_4 m4_8 m4_1 m4_8), .full⟩
private def a42_8_1_5_7 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_2 m4_4 m4_0), .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_1_6_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_1_6_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_1 m4_3 m4_5 m4_0)⟩ ⟨.zero, .full⟩
private def a42_8_1_6_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, (.mat m4_1 m4_9 m4_0 m4_2)⟩ ⟨(.mat m4_0 m4_0 m4_8 m4_8), (.mat m4_6 m4_3 m4_7 m4_13)⟩
private def a42_8_1_6_4 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_12 m4_4 m4_2 m4_0), (.mat m4_9 m4_0 m4_2 m4_12)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩
private def a42_8_1_7_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_1_7_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, .full⟩
private def a42_8_1_7_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩
private def a42_8_1_7_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_5 m4_9 m4_2 m4_6), .full⟩ ⟨(.mat m4_0 m4_2 m4_1 m4_8), .full⟩
private def a42_8_1_7_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_2 m4_1 m4_0), .full⟩ ⟨(.mat m4_0 m4_6 m4_13 m4_2), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_1_7_7 : T8 Nfa4SignedOp := T8.mk ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_12 m4_13 m4_0 m4_0)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_2_0_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_8 m4_2 m4_0), (.mat m4_11 m4_6 m4_5 m4_9)⟩ ⟨.zero, .full⟩
private def a42_8_2_0_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨(.mat m4_14 m4_8 m4_5 m4_6), (.mat m4_3 m4_9 m4_5 m4_2)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_2_0_4 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_2_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_2_0_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a42_8_2_0_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a42_8_2_1_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_4 m4_8 m4_4 m4_2)⟩ ⟨(.mat m4_12 m4_1 m4_10 m4_1), (.mat m4_4 m4_1 m4_15 m4_5)⟩ ⟨.zero, .full⟩
private def a42_8_2_1_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_2_1_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_2_2_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨(.mat m4_0 m4_0 m4_3 m4_5), .full⟩
private def a42_8_2_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_2_2_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a42_8_2_2_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_2_3_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_2 m4_2 m4_1 m4_0)⟩ ⟨(.mat m4_12 m4_0 m4_2 m4_5), (.mat m4_4 m4_1 m4_0 m4_2)⟩
private def a42_8_2_3_4 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩
private def a42_8_2_3_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a42_8_2_4_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_2_4_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_2_4_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a42_8_2_4_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_2_4_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_2_5_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_2_5_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a42_8_2_5_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a42_8_2_5_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a42_8_2_6_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_2_6_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_2_7_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, (.mat m4_4 m4_0 m4_2 m4_5)⟩
private def a42_8_2_7_3 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_7 m4_8 m4_1), (.mat m4_0 m4_0 m4_1 m4_6)⟩ ⟨.full, .zero⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a42_8_2_7_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a42_8_2_7_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a42_8_3_0_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩
private def a42_8_3_0_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_3_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a42_8_3_0_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a42_8_3_0_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a42_8_3_1_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a42_8_3_1_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a42_8_3_1_4 : T8 Nfa4SignedOp := T8.mk ⟨.full, (.mat m4_0 m4_8 m4_4 m4_8)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a42_8_3_1_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a42_8_3_1_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a42_8_3_1_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_3_2_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a42_8_3_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_3_2_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_3_2_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_3_2_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a42_8_3_2_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a42_8_3_2_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_3_3_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a42_8_3_3_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a42_8_3_3_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a42_8_3_3_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_3_4_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a42_8_3_4_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a42_8_3_4_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a42_8_3_4_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a42_8_3_4_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a42_8_3_4_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a42_8_3_4_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a42_8_3_5_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_3_5_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a42_8_3_5_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a42_8_3_5_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a42_8_3_5_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a42_8_3_6_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a42_8_3_6_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a42_8_3_6_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a42_8_3_6_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_3_7_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_3_7_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a42_8_3_7_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a42_8_3_7_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a42_8_3_7_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a42_8_4_0_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a42_8_4_0_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a42_8_4_0_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a42_8_4_1_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a42_8_4_1_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a42_8_4_1_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a42_d64 : T64 Nfa4SignedOp := T64.mk a42_d8 a42_d8 a42_d8 a42_d8 a42_d8 a42_d8 a42_d8 a42_d8
private def a42_64_0_0 : T64 Nfa4SignedOp := T64.mk a42_8_0_0_0 a42_8_0_0_1 a42_8_0_0_2 a42_8_0_0_3 a42_8_0_0_4 a42_8_0_0_5 a42_8_0_0_6 a42_8_0_0_7
private def a42_64_0_1 : T64 Nfa4SignedOp := T64.mk a42_8_0_1_0 a42_8_0_0_1 a42_8_0_1_2 a42_8_0_1_3 a42_8_0_0_1 a42_8_0_1_5 a42_8_0_1_6 a42_8_0_1_7
private def a42_64_0_2 : T64 Nfa4SignedOp := T64.mk a42_8_0_2_0 a42_8_0_2_1 a42_8_0_2_2 a42_8_0_2_3 a42_8_0_2_4 a42_8_0_2_5 a42_8_0_2_6 a42_8_0_2_7
private def a42_64_0_3 : T64 Nfa4SignedOp := T64.mk a42_8_0_3_0 a42_8_0_3_1 a42_8_0_3_2 a42_8_0_3_3 a42_8_0_3_4 a42_8_0_3_5 a42_8_0_3_6 a42_8_0_3_7
private def a42_64_0_4 : T64 Nfa4SignedOp := T64.mk a42_8_0_4_0 a42_d8 a42_8_0_4_2 a42_8_0_4_3 a42_8_0_4_4 a42_d8 a42_8_0_0_1 a42_8_0_4_7
private def a42_64_0_5 : T64 Nfa4SignedOp := T64.mk a42_8_0_5_0 a42_8_0_5_1 a42_d8 a42_8_0_5_3 a42_8_0_0_1 a42_8_0_5_5 a42_8_0_5_6 a42_8_0_5_7
private def a42_64_0_6 : T64 Nfa4SignedOp := T64.mk a42_8_0_6_0 a42_8_0_6_1 a42_8_0_6_2 a42_8_0_6_3 a42_8_0_6_4 a42_8_0_6_5 a42_8_0_6_6 a42_8_0_6_7
private def a42_64_0_7 : T64 Nfa4SignedOp := T64.mk a42_8_0_7_0 a42_8_0_7_1 a42_8_0_7_2 a42_8_0_7_3 a42_8_0_0_1 a42_8_0_7_5 a42_8_0_7_6 a42_8_0_7_7
private def a42_64_1_0 : T64 Nfa4SignedOp := T64.mk a42_8_1_0_0 a42_8_1_0_1 a42_8_1_0_2 a42_8_1_0_3 a42_8_1_0_4 a42_8_1_0_5 a42_8_0_0_1 a42_8_1_0_7
private def a42_64_1_1 : T64 Nfa4SignedOp := T64.mk a42_8_1_1_0 a42_8_1_1_1 a42_8_1_1_2 a42_8_1_1_3 a42_8_1_1_4 a42_8_1_1_5 a42_8_1_1_6 a42_8_1_1_7
private def a42_64_1_2 : T64 Nfa4SignedOp := T64.mk a42_8_1_2_0 a42_8_1_2_1 a42_8_1_2_2 a42_8_0_0_1 a42_8_0_0_1 a42_8_1_2_5 a42_8_1_2_6 a42_8_1_2_7
private def a42_64_1_3 : T64 Nfa4SignedOp := T64.mk a42_8_1_3_0 a42_8_0_0_1 a42_8_1_3_2 a42_8_1_3_3 a42_8_1_3_4 a42_8_1_3_5 a42_8_1_3_6 a42_8_1_3_7
private def a42_64_1_4 : T64 Nfa4SignedOp := T64.mk a42_8_1_4_0 a42_8_1_2_1 a42_8_0_0_1 a42_8_1_4_3 a42_8_1_4_4 a42_8_1_4_5 a42_8_1_4_6 a42_8_1_4_7
private def a42_64_1_5 : T64 Nfa4SignedOp := T64.mk a42_8_1_5_0 a42_8_0_0_1 a42_8_1_5_2 a42_8_1_5_3 a42_8_0_0_1 a42_8_1_5_5 a42_8_1_5_6 a42_8_1_5_7
private def a42_64_1_6 : T64 Nfa4SignedOp := T64.mk a42_8_0_0_1 a42_8_1_6_1 a42_8_1_6_2 a42_8_1_6_3 a42_8_1_6_4 a42_8_0_0_1 a42_8_0_0_1 a42_8_0_0_1
private def a42_64_1_7 : T64 Nfa4SignedOp := T64.mk a42_8_1_7_0 a42_8_1_7_1 a42_8_1_7_2 a42_8_1_7_3 a42_8_0_0_1 a42_8_1_7_5 a42_8_0_0_1 a42_8_1_7_7
private def a42_64_2_0 : T64 Nfa4SignedOp := T64.mk a42_8_0_0_1 a42_8_0_0_1 a42_8_2_0_2 a42_8_2_0_3 a42_8_2_0_4 a42_8_2_0_5 a42_8_2_0_6 a42_8_2_0_7
private def a42_64_2_1 : T64 Nfa4SignedOp := T64.mk a42_8_0_0_1 a42_8_2_1_1 a42_8_1_2_1 a42_8_0_0_1 a42_8_0_0_1 a42_8_0_0_1 a42_8_2_1_6 a42_8_2_1_7
private def a42_64_2_2 : T64 Nfa4SignedOp := T64.mk a42_8_2_2_0 a42_8_2_2_1 a42_8_1_2_1 a42_8_0_0_1 a42_8_0_0_1 a42_8_0_0_1 a42_8_2_2_6 a42_8_2_2_7
private def a42_64_2_3 : T64 Nfa4SignedOp := T64.mk a42_8_0_0_1 a42_8_0_0_1 a42_8_0_0_1 a42_8_2_3_3 a42_8_2_3_4 a42_8_2_3_5 a42_8_0_0_1 a42_8_0_0_2
private def a42_64_2_4 : T64 Nfa4SignedOp := T64.mk a42_8_2_0_5 a42_8_2_4_1 a42_8_2_4_2 a42_8_2_4_3 a42_8_2_4_3 a42_8_2_4_5 a42_8_0_5_1 a42_8_2_4_7
private def a42_64_2_5 : T64 Nfa4SignedOp := T64.mk a42_8_0_6_3 a42_8_0_0_1 a42_8_2_2_6 a42_8_2_5_3 a42_8_2_5_4 a42_8_2_4_7 a42_8_2_5_6 a42_8_2_5_7
private def a42_64_2_6 : T64 Nfa4SignedOp := T64.mk a42_8_0_1_3 a42_8_0_6_3 a42_8_2_6_2 a42_8_0_0_1 a42_8_2_0_6 a42_8_2_6_5 a42_8_0_0_3 a42_8_2_0_6
private def a42_64_2_7 : T64 Nfa4SignedOp := T64.mk a42_8_0_6_0 a42_8_2_0_6 a42_8_2_7_2 a42_8_2_7_3 a42_8_2_7_4 a42_8_0_5_1 a42_8_2_4_2 a42_8_2_7_7
private def a42_64_3_0 : T64 Nfa4SignedOp := T64.mk a42_8_0_4_0 a42_8_3_0_1 a42_8_0_0_3 a42_8_3_0_3 a42_8_2_5_7 a42_8_3_0_5 a42_8_3_0_6 a42_8_3_0_7
private def a42_64_3_1 : T64 Nfa4SignedOp := T64.mk a42_8_3_1_0 a42_8_3_1_1 a42_8_0_0_3 a42_8_0_4_2 a42_8_3_1_4 a42_8_3_1_5 a42_8_3_1_6 a42_8_3_1_7
private def a42_64_3_2 : T64 Nfa4SignedOp := T64.mk a42_8_3_2_0 a42_8_3_2_1 a42_8_3_2_2 a42_8_3_2_3 a42_8_3_2_4 a42_8_3_2_5 a42_8_3_2_6 a42_8_0_0_3
private def a42_64_3_3 : T64 Nfa4SignedOp := T64.mk a42_8_3_3_0 a42_8_3_3_1 a42_8_0_0_1 a42_8_3_3_3 a42_8_3_1_1 a42_8_3_2_0 a42_8_3_3_6 a42_8_3_1_7
private def a42_64_3_4 : T64 Nfa4SignedOp := T64.mk a42_8_3_4_0 a42_8_3_2_5 a42_8_3_4_2 a42_8_3_4_3 a42_8_3_4_4 a42_8_3_4_5 a42_8_3_4_6 a42_8_3_4_7
private def a42_64_3_5 : T64 Nfa4SignedOp := T64.mk a42_d8 a42_8_3_5_1 a42_8_3_5_2 a42_8_3_5_3 a42_8_3_5_4 a42_8_3_5_5 a42_8_0_3_6 a42_8_3_4_6
private def a42_64_3_6 : T64 Nfa4SignedOp := T64.mk a42_d8 a42_8_3_6_1 a42_d8 a42_8_3_6_3 a42_8_3_6_4 a42_d8 a42_8_0_1_0 a42_8_3_6_7
private def a42_64_3_7 : T64 Nfa4SignedOp := T64.mk a42_8_3_5_1 a42_8_3_4_7 a42_8_3_7_2 a42_8_3_7_3 a42_8_3_7_4 a42_8_3_7_5 a42_8_0_3_6 a42_8_3_7_7
private def a42_64_4_0 : T64 Nfa4SignedOp := T64.mk a42_8_4_0_0 a42_8_4_0_0 a42_8_4_0_2 a42_8_4_0_3 a42_8_4_0_0 a42_8_3_4_4 a42_8_3_4_3 a42_8_4_0_0
private def a42_64_4_1 : T64 Nfa4SignedOp := T64.mk a42_8_4_1_0 a42_8_3_7_5 a42_8_3_5_2 a42_8_3_3_3 a42_8_4_0_2 a42_8_4_1_5 a42_8_3_6_3 a42_8_4_1_7
private def a42_d512 : T512 Nfa4SignedOp := T512.mk a42_d64 a42_d64 a42_d64 a42_d64 a42_d64 a42_d64 a42_d64 a42_d64
private def a42_512_0 : T512 Nfa4SignedOp := T512.mk a42_64_0_0 a42_64_0_1 a42_64_0_2 a42_64_0_3 a42_64_0_4 a42_64_0_5 a42_64_0_6 a42_64_0_7
private def a42_512_1 : T512 Nfa4SignedOp := T512.mk a42_64_1_0 a42_64_1_1 a42_64_1_2 a42_64_1_3 a42_64_1_4 a42_64_1_5 a42_64_1_6 a42_64_1_7
private def a42_512_2 : T512 Nfa4SignedOp := T512.mk a42_64_2_0 a42_64_2_1 a42_64_2_2 a42_64_2_3 a42_64_2_4 a42_64_2_5 a42_64_2_6 a42_64_2_7
private def a42_512_3 : T512 Nfa4SignedOp := T512.mk a42_64_3_0 a42_64_3_1 a42_64_3_2 a42_64_3_3 a42_64_3_4 a42_64_3_5 a42_64_3_6 a42_64_3_7
private def a42_512_4 : T512 Nfa4SignedOp := T512.mk a42_64_4_0 a42_64_4_1 a42_d64 a42_d64 a42_d64 a42_d64 a42_d64 a42_d64
private def a42_d1024 : T1024 Nfa4SignedOp := T1024.mk a42_d512 a42_d512
private def a42_1024_0 : T1024 Nfa4SignedOp := T1024.mk a42_512_0 a42_512_1
private def a42_1024_1 : T1024 Nfa4SignedOp := T1024.mk a42_512_2 a42_512_3
private def a42_1024_2 : T1024 Nfa4SignedOp := T1024.mk a42_512_4 a42_d512
private def a42_2048_0 : T2048 Nfa4SignedOp := T2048.mk a42_1024_0 a42_1024_1
private def a42_2048_1 : T2048 Nfa4SignedOp := T2048.mk a42_1024_2 a42_d1024
private def a42Tbl : T4096 Nfa4SignedOp := T4096.mk a42_2048_0 a42_2048_1

def atlas42Signed (a : Nat) : Nfa4SignedOp :=
  match Nat.blt a 512 with
  | true => getT512Unchecked a42_512_0 a
  | false => getT4096 a42Tbl ⟨.id, .id⟩ a

def atlas42Nfa4OpNat (k : Nat) : Nfa4Op := signedOpAt atlas42Signed k
def atlas42NFA4Dec : DecidableNFA 4 := nfa4OfOpDec m4_1 (fun l => atlas42Nfa4OpNat (encLetter l))
def atlas42NFA4 : PromiseSafeNFA 4 := atlas42NFA4Dec.toNFA

def atlas42Trie_0 : WordTrie := (.node 33561602 true (.node 75567088223988540770310 false (.node 2199467934723 true (.node 1025 false (.node 37783544111994295563270 true (.node 41543446089725120676767657546081289 true (.node 309522793365457063020344327 true (.node 41543446089725120676769856904924169 true (.node 309522793365457063020344327 true (.node 102856590568728786910452576998690077158767975332413872264973328 true .nil .nil) (.node 1134559911801860 true (.node 309522793365457063020344327 true (.node 102856590568728786910458701333603906422095137566956172685085712 true .nil .nil) (.node 2815158617687888786369562216791239483722763 true .nil (.node 197621206751800324 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 102856590568728786910458701333603906422095137566956172685085712 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil) (.node 9271794324151198725 false (.node 23064567161134796470769079459611464897352698892 true .nil (.node 19175343219715 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162152579824600542218213374330359042700161846289 true .nil (.node 11265 true (.node 41543446089725120676772605985817609 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 186520876916026656974340808007486730139117388532564869459621790767243712405958037605398 true .nil (.node 217584607805276751466543832480574932249540412134441428187383036884838787984553739815958 true .nil .nil))) (.node 1594507984619051796244660372350847409255839573514028272585743 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) (.node 179604402998548912218264653378513041387144843947889677176082358018347811018619962171214216547883749919620926543902711725223590260256792576578801527292560912959884152144047189466904336198350283898965690201089992463953345475208081117633030926592189547586813184369243020078978237994702765358435136677240889521589465719254153555488445837664971682405833817 false (.node 274272964167491416773876500508953553466982926170427866046827166165410094838466810614126557920568004718503377168147803577368974890484344635407526399820173073908341717634042310786806294583063463208110190096413497335763315150407464079355118550925777228791474430315383929925 false (.node 2316164805917750438684100772730352368346878804293580296041034299474980512956090077793513218273234932521952932089918179942011055048648820028047289733616602486447731062261225219610457317442418006793975858136751002622377129341540412478157396240904383734076324347581774462755243533793238114268707764507432904415445152651102607956661650952421783691768586991309581233245 true .nil (.node 2391041 true (.node 68786588675 true .nil .nil) .nil)) (.node 11670236162 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 14353365326583219957982509525665705220800807136009168548077124023711008283605954609945022880827915389431598672202381073804524542100883148249511718855703838971063196911093556318059274739803407003946035 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) (.node 9253777176510266373 false (.node 23006020898676701168360820995201710782895098892 true .nil (.node 14914181942275 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162094033562142446915805115865949288585704246289 true .nil (.node 11265 true (.node 41543446089725120676769856904924169 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 12555736153409275767003088855670597346983730315130805685263 true .nil (.node 8764520888524200215715993879072557292562216631055600312600391808621066849299 true .nil .nil)) .nil) (.node 11416717407655639988141485318936938061463959241339095066074942480 true .nil .nil)) (.node 1134559911959556 true (.node 309522793365457063020344327 true (.node 1532682635914218230701367576921044385762440227969827854 false (.node 67111938 true .nil (.node 186520876914273703097152982196296719406364728935221453448807739955098552653281870482454 true .nil .nil)) .nil) (.node 41949132348416578566574487340319753 false (.node 67111938 true .nil (.node 186520876914273703097152982196296719406364728935221453448807739955098552653281870482454 true .nil .nil)) (.node 289958332822440964 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 1532682635914218230701367576921044385762440227969827854 false (.node 67111938 true .nil (.node 186520876914273703097152982196296719406364728935221453448807739955098552653281870482454 true .nil .nil)) .nil) .nil)) .nil) .nil))) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 2886780161027 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 5071221446499648524649136006152 true (.node 309522793365457063020344327 true (.node 41543446089725120676771093989735433 true (.node 309522793365457063020344327 true (.node 102856590568728786910455299506855693876147408498737150213229584 true .nil .nil) (.node 1135659524103172 true (.node 309522793365457063020344327 true (.node 102856590568728786910460743360112430999104886040552528364440592 true .nil .nil) (.node 2817200644196413363379310690387595163077643 true .nil (.node 202125218729587716 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 102856590568728786910460743360112430999104886040552528364440592 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil) (.node 9281928522925083653 false (.node 23081295442666475179447446544567006358331722764 true .nil (.node 19862621881347 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162169308106132220926891741415314584161140870161 true .nil (.node 11265 true (.node 41543446089725120676773705598108681 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 186520876916196301903757926015078540606706748680036648416467862874433616743768109616150 true .nil (.node 217584607805276751466543832543355146073230108461075592420904549969522822533063089589270 true .nil .nil))) (.node 1657288198442741492571294536584368922340523608062537622359055 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 2593516070514291929361984744111810666641434727907841944389321167672657655138746708073061741021798417020314812544936896640093185056348015849786236193831466028927215985202687113929074613176578983924358017074015112246 true .nil (.node 7541372066163423385188972140620271606862171997330555397723778051497051053646922104459136912140863887960300917800051879676060287061457829583156160883753789444614997942427961328833162218215607109545692989102093451444897783575368442922775098429 true .nil (.node 1491076462653509266898027310148198176924188678623563568909762940926811093973001253588355809641357759807737390603409166203281511021387419304120306411974114132124160303819121012643375801563969768144845924801940655217422341236571897272635600679085156109401915137517675328078693446 true .nil (.node 4350776249459616416567939841702640539035399817664816056403067361072521077612984923885011380820289531874342580392344808714512381939052245426709683071845087579580181004123995304345914123825889025807593052735081672697253753152700513669860343489253005818781409788036132228409899302511687615482348542579717197 true .nil (.node 868008513800505279683438126825127779649196190427656041547348194651933218445683213269356030193027735821493108438825847001023216353905388043366668963576900967297244384073475569356474942970581204653936332289369837591791036593722811042346368173639824848806446666612625081590537542491569526365826948709816140525271442135493953769984505789146198 true .nil (.node 2554658472859668905664147792172749111277927488889045259261372731121212606917929143199380874253406810899719667238668271118160530083007098200547039544553954805342306409438615844556857904294737736769902416745445016919076247302861356055619125413489511375193964240879532801322823384073498093515367669877469412437941113997420110532990105004622019273350524156387943736423517 true .nil .nil))))))) .nil) (.node 176524835931440183207964770705666759230182374035000056357604560548926743771655430860040155017843031787737436530397531166 false (.node 1025 false (.node 6526708444113986438272326905641364106944849872470392424897889186042361902540384252147856691211311930915221078737684189352599294464925190101025745006105622154436747168454404936436906500082134960151351515374157100662028153037191286176431122693737518342480543804613904101596593468659290025692557492156237143246553826250795254389279828 true .nil (.node 18983728734942666334718056043553473870961633278557958657703702389947361562229809232549938421193634243640603173588730228586768999774154900232072290853069211162002158342202328231897439967358960280349971761277476320923865154007595668060386643281728232075892162445522888288377912247440244734375421601746346207338670602049789114159239553897683632475775069948228699 true .nil (.node 26286329871595984384283691043162894774581706010051419857662467797267262096070212554279370374131028849404813184171332033946069574232659608850777231484644077175539556051553549049216873602744832695000218143330832798257075653930869602457760233835149931245510223818583858847601079492375101408182002658829800407561566310619267127933473741594710575659855415071831124412533805337103274759023083885919472741 true .nil (.node 3754455897351427534121072294367651721424757770739601575990677641130442016325698540834730053116112285815627338709600763026350214048560555207525306167349169349876327486379331414242372010916805667757824735480915309767052681829140169373525385461065207487256982511046382878032797487449945448214910362955468795704207794660062336129368131394666209925017170701182380754457307534324906797473222250021988 true .nil (.node 960311621759872042401606336873811130747074318213405095437532340342683270035206386092702135638752201627841391810339778308347694026791100807257430541401153905107438040911131483923371256151179579674790807320452857636892228353688156962929079501263850697369724238948221293485689674264022247288281081262418235841343600542099432011946180622347582933625001553099234680321635478079183957328046020928012065932436060862004148775749476159097530708805195561041079505138038993845662649767782582994410214265972822070648675604039817879400070690053758049823940810184660031842593184325297632557541880822328991887053982752987293557907606086028491878043434742581415547159836976826347584687137475053199699279449042182807738387468250155674901373024998869393615384526849739729806691665624102941252274059382662544814557731624452914605414076079683931531391548092230973052822611204731084382580554778366455837850562757270766552374554947144425190847082658031576865221226881230365447840093514892052700883429793980803589003116903345196289 false (.node 14213551181825231170890184513315962003964395479383824530044337209959039015030316511490403155108447588673280759113958228914108458237008179589101210109668075652361340320108103342683699818139852103356182086597185988575947394829244402186547605035039977863258196394157284486618552068953289989701954162939164105299985679625237588608084 false (.node 67111938 true .nil (.node 66978672382684196308363918630259725319552150170799357898419932402036372747442213596159827370541296031268593325187861283118522124621860917131182672362849531953454963448593485118640853625960284305734707 true .nil .nil)) (.node 2874369 true (.node 68786588675 true .nil .nil) .nil)) (.node 10957345576499540901148455195526509547648461138997836852186805789138953119697497271680927889714006222991485144321535634231095315367658063833967516066297542926650730969397638968640976532923708624778413985788535902796233773158358043026688974223796381635345867137366410675513356208037777040868314953840963774101782156819703200455987215636354162965383294579388570565734968502044507657497829922976987963329860392838047566148715 true .nil (.node 15098258196253307511530202823936170303991357377105186393589974651744031586596321464389383835939460499506770606734692187014560769240694686485653524224874688392451075818044103193752492809038824542369493446683207185962029873719603497302486008322814569708243619552060977859260813773018296865642542239297506717565986527817729887018884748146265216909039413078945328319553847451227883292057689787911955801285969627177637810967489771568985637260746144239943476475595893 true .nil (.node 2186500187607697684507858553213340950534032155822609924281626416864225723810399823526679842577018693266305232613259404030549768767473439580836507138601054986060450573947362225053345823983374372688047809907400487861367429491873938871777507003620516194831943025098321138500317316805707985064467405893054313501708678441737608882053034193397684609764364289516526828155245923130657814210232611258744824092942064135691242414985862574381337700294550312250375267444 true .nil (.node 38786658634726379513081752758251450547058060946684820101469824055716596218966630560619180493000506259334570911685619514880033473824677138970682299391375924747082230637098006809989111159225652546881004824976816777140428643173292012477290147097205745555119535736821829279364855598230539380229319312346410607082549332198439846447325689804962761831564759185528450254040108504365875553889379070124132013011977773471190276180320483464854545865811272492119832685017402118400864038411686844038350278777591379168922303616069117674507068124202054388372509000341950678502013750385007942452359305288075977827365422509431598277807570165948365203737026057141390625883197018871434255829625010093311527590566142760341354861240012118093491309999831245253701766076988009674921591020991755673624249197345904232709177861599680694062428632879867242942364349553699056938751820389333318493258080866373281990357610204371175348700415345966030716054162661764981068236583497469658523633447529815042066929741376504126145085561230813484865163754509369686282445709767506771031938049766977332093623309463386638367948808655728053294402046605373067709340992793316386732582156498247150617034273745854307414444928216934695416146761331800755655678965768076367146549459684143713552190069244470593 false (.node 402808802492383059040292740572958516306453424093119905554362368636535032732397184636348003186054013082704904965904845019151891450837965516746882053264066328592658437295451894818553543499805267372496884542376812857701806387551953176020119324411770066914642353375866121356373996960789897079092819886157455978061954283854353858258948497861050499542271411217554944257076473133145274739405776512371133542 true .nil (.node 4168705 true .nil .nil)) (.node 6436147835262292251993065858195000774670619998348822780940188764672316470751523808540687708911537268379953640162497443046261386968590457039384123876394286460299653857662566196976199412132203829654048083730964475508230855399684038213918493364599770776442062264318489837867927729781424510142475941197953167033569286098074869960564775530486236515099239701234946155889167156673766946753342143626488868541982771503333825525309715832678791540851747399130461180277766374605058384223780484219 true .nil (.node 8813384694056983879855318872923552693524701813482604039888552193574780796327500441906235886407394169622360339010213031662076323875830800558825914555274578516191055275869277494240949245577133609637065043797009593294343245954889932873772978520349795797608046626325829506193915050108232506029876306010042067396968698868585895536859186833903824305654653840637964323340427553018869951098517007372468959697061298454456929162501034874975647618183394746501950792628894303413105574072945017491371354082623289101344203852266434727045 true .nil (.node 1286398827428209814861555807044600723927987274008982676555208185048466753243275504274091909329737914374475494674460944079213107296637577382757838036699030792847856524835781479545357360772922593556788548757694043642393265113710429129155617306942713530111195525137615993792582566082970409146410037146739232342663591286254240072161401231626927435056206359861124675775593998799290263148665433062378225739244122074021160359371316329263727942497658212348951354771843093931957163809760861574563085600176823356948731376626207876 true .nil (.node 3827432780328248391399281730139134988098054777414856159393612607512106365766612429184984887480241188107784933527180171463216673828856110782654217378475053118259303224746814461777677142970538699650748446032150414173681887777256543946743946394004446693572316460775086703816748431773332558725213788069988007132908015688892886888883299488924267371350289564662754850964328726029464128100013613415805673883286793985017294470363349899758426551768790912858666481866270074124318889519781377801611099208501117176786477553978219176944704864694831755688948875 true .nil (.node 6974536193941484255268515662780092234842941032755172465407491774281960138472996596714322698512584075126858638120215512491621808380111382396495843882000981736656302970383883358018674376271005265120508181122327833856365889395653810831481526853962134377181058353298509951972541184502827221609761431682970546675271241975731475934787072713905624809775116922647456617576541171678599647937951618975215146757857016764940065928997258629470208277640568444126194472568062638622418088275916999739307378076303369760345372216463486461943324939822216 true .nil .nil)))))))))))))) (.node 261841461890431425157508115822558142513025572360446149389813054073794886895941500137180183 false (.node 32713410624687250311492635082875109146304330702044377439599487529023685991248510760067352543738674767277579483708265660581453388917796268261323517831483228014743748108551842861 false (.node 501011283608896052102799174277111990520485796592487266562856275989658144629720726860487721774942722241810750134758772102471651304859081799007553028525324310805228408424977875443476529965700210217927007988305676707554158497224804309845181798194239467985830978 false (.node 67111938 true .nil (.node 824742774787 false (.node 3419839265890577422664703659700826216664628114818792980777690216381296235303341901497707323195609854468228779036 true .nil (.node 9793007716266490774174811845970201591351805814678086473110064968202110509115512663413818649458773874085567459133624933494126084206326985763 true .nil .nil)) (.node 1309539723781047431474341945953302756248322876255245 false (.node 212968064012165743025670040077301535874798103821762173901952204981898428780102970678672377804256231990801878304254047184201186539784250336400915099909018503359240971066686955472831767472557237569053040117569527801825009691584959981090608114449346567945550757410793399411268270872684618069179116140095906636822786931841862325588797743075204221851049447822750947507038047909979081176785262946182130207783963853929 false (.node 67111938 true .nil (.node 36152444018331872392237335262703551940043056089477210641140335980399199848677134565844563096642583142359644637378371257375 true .nil .nil)) (.node 19204330498 true (.node 68786588675 true .nil .nil) .nil)) .nil))) (.node 1397761 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814771235850 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 8213623810 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339710694460409535361851555839587830221908251103597459746224394812891752383475934561307 false (.node 67111938 true .nil (.node 824742774787 false (.node 3419839265890577422664703659700826216664628114818792980777690216381296235303341901497707323195609854468228779036 true .nil (.node 9793007716266490774174811845970201591351805814678086473110064968202110509115512663413818649458773874085567459133624933494126084206326985763 true .nil (.node 1917009709012766510018108502301801388487235588770663609952661998032333596331786823481106150591504954221753983385234990335725495051708085457712703152671306944648139952198075436 true .nil .nil))) (.node 19513662513808122746264069467087131088970763 true (.node 309522793365457063020344327 true .nil .nil) .nil))) (.node 11265 true (.node 56546008661856279049513413796609181007545729512914772541082211178040921107 true (.node 309522793365457063020344327 true (.node 2049 false (.node 102856590568728787384358556736556866906425771139187903962657808 true .nil (.node 2327033429091097057722326366320603431882543057953687829750804892573541597936156466084634633956748916917324969377627820026560736999344946044955408691674052133129257 true .nil .nil)) .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil)) .nil) .nil)) .nil) .nil)
def atlas42Trie_1 : WordTrie := (.node 10143371272461672851443239880712 false (.node 2886780161027 false (.node 9823163871473862572524561078126710064939675437150337051317062785363978240362965063375610442062104695413166919196345145288213111587962216261993668001158126129971805624100046563373918036829474061737199035140886762430179906034344107595466635065232398644836736931483980245478121191769743970572631340117051955015267876637189482853537894762873691119096753430883327189442394471041493816309044042557552592172190742072268778544030569121874951284024450456934275878005 true .nil (.node 9261659712942971909 false (.node 343148778478910069227613184318595138570 false (.node 67111938 true .nil (.node 824742774787 false (.node 2593516070514291929361984744111810666641434727907841944389321167672657655138746708073061741021798417020314812544936896640093185056348015849786236193831466028927215985202687113929074613176578983924358017074015112246 true .nil (.node 7541372066163423385188972140620271606862171997330555397723778051497051053646922104459136912140863887960300917800051879676060287061457829583156160883753789444614997942427961328833162218215607109545692989102093451444897783575368442922775098429 true .nil .nil)) .nil)) (.node 15464021652483 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 18832837888795956509740894099625543481878500776019559973903 false (.node 67111938 true .nil (.node 824742774787 false (.node 2593516070514291929361984744111810666641434727907841944389321167672657655138746708073061741021798417020314812544936896640093185056348015849786236193831466028927215985202687113929074613176578983924358017074015112246 true .nil (.node 7541372066163423385188972140620271606862171997330555397723778051497051053646922104459136912140863887960300917800051879676060287061457829583156160883753789444614997942427961328833162218215607109545692989102093451444897783575368442922775098429 true .nil .nil)) .nil)) (.node 11265 true (.node 41543446089725120676771093989735433 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 12555736153409275769725597021287314726416896638408753941519 true .nil (.node 9047250931833378779487358895015000275768865167372402110912093171809309953043 true .nil .nil)) .nil) (.node 11828168884468414115685013519108502577502056298843203253940784144 true .nil .nil)) (.node 1135659524252676 true (.node 309522793365457063020344327 true (.node 1532682635914218230701398005487210020409597248443253774 false (.node 67111938 true .nil (.node 186520876914556433140462160760068084422307171918428101985124541753410254016470113586198 true .nil .nil)) .nil) (.node 41979560914582213213731507813745673 false (.node 67111938 true .nil (.node 186520876914556433140462160760068084422307171918428101985124541753410254016470113586198 true .nil .nil)) (.node 291084370185016324 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 1532682635914218230701398005487210020409597248443253774 false (.node 67111938 true .nil (.node 186520876914556433140462160760068084422307171918428101985124541753410254016470113586198 true .nil .nil)) .nil) .nil)) .nil) .nil))) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 3711564899331 true (.node 1025 false (.node 37783544111994295563270 true (.node 41543446089725120676769856904924169 true (.node 309522793365457063020344327 true (.node 102856590568728786910452576998690077158767975332413872264973328 true .nil .nil) (.node 1134559911767044 true (.node 309522793365457063020344327 true (.node 102856590568728786910458701333603906422095137566956172685085712 true .nil .nil) (.node 2815158617687888786369562216791239483722763 true .nil (.node 177353221554445316 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 102856590568728786910458701333603906422095137566956172685085712 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil) (.node 100459524190226585852234394831898850395554893977486491403556814988704869244977884540515494958750136499071397557700679176412515262831474695361710152842370271466303843149471216031413746398316166065714627002677299836635654767056761089444010009774772718818469011887420956626920164202227670315502959201926153960584071111564718850456811225402327780806295152841214281284046442322291470363527024094796553370310421515969641 false (.node 2246844122460089686211596292169347510001524131188145078655608145227039496916720112550924762485293094653979665761466806905806642302847751253258456267326857821457135350858074609965517165224455890600838677269819370174573077712137945738077131169183967058259758533143632169702470 true .nil (.node 16469224450 true (.node 68786588675 true .nil .nil) .nil)) .nil)) (.node 9271794324151170053 false (.node 23064567161134796470769079459611464897352698892 true .nil (.node 16976034714627 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162152579824600542218213374330359042700161846289 true .nil (.node 11265 true (.node 41543446089725120676772605985817609 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 186520876916026656974340808007486730139117388532564869459621790767243712405958037605398 true .nil (.node 217584607805276751466543832480574932249540412134441428187383036884838787984553739815958 true .nil .nil))) (.node 1594507984619051796244660372350847409255839573514028272585743 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 4673788584963 true (.node 1025 false (.node 37783544111994295563270 true (.node 41543446089725120676771093989735433 true (.node 309522793365457063020344327 true (.node 102856590568728786910455299506855693876147408498737150213229584 true .nil .nil) (.node 1135659524068356 true (.node 309522793365457063020344327 true (.node 102856590568728786910460743360112430999104886040552528364440592 true .nil .nil) (.node 2817200644196413363379310690387595163077643 true .nil (.node 182983270894808068 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 102856590568728786910460743360112430999104886040552528364440592 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil) (.node 93884974369010030839283979505661526659297457538562830454591317761855658988583455352697025271779265428985865187959764455474796796696563066907263476043698067762260959131167031175216174 false (.node 3100959141831621310004327788813361907649002078277401983297710498745963890727994120286143398673097449240782660575047175746303591094884673828872361245112880807340940988631590336284261595737433393230015985326440873829232197146604410181180577528887783175625531304769247665515694766568319548818800453472885752802852446488926991573903617528677812861669142901389359439957016610600978966752550623007935923067617753753905235179647171741975030342307202998257677917643415949001856418591740663259854324844966436388812822268937541782514501519237723424449593085545443712714936178065265989720737926382199177166990604085847488843437444697524914718969884050702664220915021980301823255188419536462898242248584299002069708834913361730890152413170016102950194187624459310262203207527754381092465486821637937856937841395326199256491562823574717510035397868042249410083449145769441387249032839781713782325503428243772656604926046796558421889186672913787902638633595370284376163192108751304477250177348850919546230792262757790350633573673544281309054889914047111083532724783288222668635694845030564502943725375298935767081374526760138526254336634064597076014223987073071217839497906728036021339768029611738597125776606178686065961907674571320904461775493124912530253695847952240092610004161994450781562403752957725349590658867330581219729935153472250935473798568538036648364645922391320310029340961565147727008784077772154572087663157962933227096938634409785524726822638638496326345885389360059406214524995117493433513153388868504994640855079477651388262470013956013168183684563880302950308785932664492439760942384219822242209816645020 true .nil (.node 261841461890431425157508115822558142513025572360446149389813054073794886895941500137497623 false (.node 32713410624687250311492635082875109146304330702044377439599487529023685991248510760067352543738674767277579483708265660581453388917796268261323517831483228014743748108552309805 false (.node 501011283608896052102799174277111990520485796592487266562856275989658144629720726860487721774942722241810750134758772102471651304859081799007553028525324310805228408424977875443476529965700210217927007988305676707554158497224804309845181798194239467985830978 false (.node 67111938 true .nil (.node 1309539723781047431474341945953302756248322877082637 false (.node 14292044844135725194168639228422178258012946976832517968730459858630344118817616165271012302622450093823172502064735473934140376137011845167483260915340735115418845470542229825400322778195467388237271078036517451796893527191257023816452191629877633717124725184177926373188482457510153348896483896685901145447237800309952808314662347663540821896427905651212089442120955400016270401537842168259575895344465771647257807979 true .nil (.node 27543856130 true .nil .nil)) .nil)) (.node 1973249 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814772485130 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 11418539010 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339710694460409535361851555839587830221908251103597459746224394812891752383475934561307 false (.node 67111938 true .nil (.node 19513662513808122746264069467087131090220043 true .nil .nil)) (.node 11265 true (.node 56546008661856279049513413796609181007545729512914772541082211178040921107 true .nil .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil)) (.node 9281928522925052933 false (.node 23081295442666475179447446544567006358331722764 true .nil (.node 17663313378307 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1263850356613254969162169308106132220926891741415314584161140870161 true .nil (.node 11265 true (.node 41543446089725120676773705598108681 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 186520876916196301903757926015078540606706748680036648416467862874433616743768109616150 true .nil (.node 217584607805276751466543832543355146073230108461075592420904549969522822533063089589270 true .nil .nil))) (.node 1657288198442741492571294536584368922340523608062537622359055 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 5910923742211 true (.node 1025 false (.node 37783544111994295563270 true (.node 102856590568728786910452576998690077158767975332413872264973328 true .nil .nil) (.node 3862728068961497266037115484013335987539105171617319937119219450698708098573549037407727326842622462203772907922529781789792705625752512747597079541073597246605849225322479807533396218445990318870467108283830639466900727188033934534096516657459463231887419160201422516128701317568783531994418275770351863055560049939584068254483821329346238192900944504115047902967050398802539468729427276328252342684053742074506484917565897138771271294559511450960938783826366609152717105696926368891 true .nil .nil)) (.node 1134559911736324 true (.node 309522793365457063020344327 true (.node 102856590568728786910458701333603906422095137566956172685085712 true .nil .nil) (.node 2815158617687888786369562216791239483722763 true .nil (.node 158210449018833924 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 102856590568728786910458701333603906422095137566956172685085712 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 7148008553475 true (.node 1025 false (.node 37783544111994295563270 true (.node 102856590568728786910455299506855693876147408498737150213229584 true .nil .nil) (.node 52171691100716900795248371050837560651003804348613232273596636117394458696526612279724525103179374987268921317352505007150837479639428536806093554646703907740942065397000310284933864037983800606144701360475505948500950314528545927366473669530686 false (.node 94951165060955124125763072740107566308391045696585834655289489548971215456857939264271952936964462378837704775317101654620881253730734122762073314868754894953351106782566032744466996626467386593929466509667014212228904850603904290299090898520051402918949097405503436798370480008993118896527022671949604069567909885218766989496348139299531586815229138355131353406036855096145453879319231214741406898158822198720782610436092118395948140380156962314892677232432165057390531452286428383909747748721653628449548612518194650960772196884494670706839002823824432936884710956805043024695355137239443138396512288458934602088812453244261355910219290754336084029142358878615171447313934893555352289464054637857152653102174466906090950113576482519504568058149761477382417257787921220208790284672061837096530453135886599737231070855836715818360862726053157516685232818877950112485491770015934766399532806888691139078964680228732840405119077984210080407731227935825503059859513461022992822755046899338310263346206721417859921384327425349734817917943052992642218291302976189439865067269120898303555209936729221079949892359451253046251259649446433100955007691898902983497326610091801837437596780352666651455648185768093446127931989143121643881635947630491833664706381634749719339967781194835285987934512700322652565558677761714054783305076642479921279529419971723577704198720385742025129930098884177356781406824395255334573288858067930179787589570893707492764164806087305741176472047982428611767070781864450948456915775699756317841089468067555859824768099896542146276626263193056862667978697339471530468221871624020044236391155112167477797975395314703749025057421984013768844054015338397944084681011199761147857741772129478807453156825458155272428927820567995042225563949510187329239285461808682273646066789863971762048360708708956398445676906490514248700746399329581453239389660 true .nil (.node 261841461890431425157508115822558142513025572360446149389813054073794886895941500137964567 false (.node 32713410624687250311492635082875109146304330702044377439599487529023685991248510760067352543738674767277579483708265660581453388917796268261323517831483228014743748108553004077 false (.node 33622298094174834350703663805875006884608570537456891393498469276936433834448258616861617494264469754715452744531508109831764111273210659614473211164094109729721803749928294446145206136660100072286273941014119248595219795224703769856014166350292662040493480667515972 true .nil (.node 2800641 true (.node 68786588675 true .nil .nil) .nil)) (.node 16133630978 true (.node 1025 false (.node 67111938 true .nil (.node 4413140138956527391630534084846878635345823699978979054115723278406164627579524443325822801205167976132682080820661278 true .nil .nil)) .nil) .nil)) .nil)) .nil)) (.node 1135659524037636 true (.node 309522793365457063020344327 true (.node 102856590568728786910460743360112430999104886040552528364440592 true .nil .nil) (.node 2817200644196413363379310690387595163077643 true .nil (.node 163840635814929412 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 102856590568728786910460743360112430999104886040552528364440592 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 21441132957731630350435198167893875362826 true .nil (.node 9759616926723 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 51047503274593304461604434658634517442917983465041861175890453646050736384113834538431255507462573013671804749601973745387866132089212096115875587041436104865994064022324298459174165207993196006881921923460212102554537307883051997976698073601531845583030836098174514091602645720910442782804750601503650660251285430937601197237056664214813783 true .nil .nil)) (.node 249017549563507989328753499139442889156661631574091679539356897808708588608708628322559888331154543606505890953680031111535291806124231906229121602495445217708066253697183392300092548254531071739369046526095135181226758390564841054049572294220835146400885879757603049403877343465511558139822667844995199559033574513709400588837625512431222111237219555329831153707296172022228605368595396501668609512550 true .nil .nil)) (.node 1489667479118443407828152437826229255034609093412211546259357092281863347729698515949362017839131382738096952691253522491308809994281914822280125318818812435617702743678147007448857779197377502277757952263548849189741345665903043181100481213633596242706332294261233001312045332097094847084297408831086618419447960344154465227445710974444342631565197710934562449392490909556936039469071833252311589045069689230929261995075655027587700771713579940377338060950645 true .nil (.node 5197772401128344763647822380979110338130150917368319304831179283769112415808904892554949305305029438565168052504300207154951461952725256790853123054612266257579111042624994181759425457474848520811845985840099887605460435131680918089562149155586163975784703207537466174081939211912702206613423022025220883394015788959414088174861801311349736598616 false (.node 17571883055566145412221390723632302517999251364059339618724647231262947028595120284791224659711001 true .nil (.node 156084726854659 true .nil .nil)) (.node 14845428630531 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 824742774787 false (.node 17317364135912068558926859395907647597638056470271490980940721995688238011472330519434098226136203470575981090049053 true .nil (.node 185589297637558301413830445758846237547289737203387547715109454745253493528758811014446346761298210440753288350675371590477964793231071404384084613317020075391692864006909167801761665344801330597834448384822325 true .nil (.node 158932796585454197801177570374960944889530553087738707117783552819528779826243333280351490222448365727470688789877124134440782854574403187101414298401019493428001340470112394542989042316227094611381981677758530363411376434898187294691751705622100081805059778725711198136759700146321896325060806593500464568863823 true .nil (.node 11647043865995585732839994883144561184184190459612118302708991626269445840650837531839551292516979515988468881293166661504634867279292145105296275451636664841176647183844372927490873550396482507473840733692684161274547651069037583577167829268285584011208872148712905555188155802987297199190009505478302642558861098016686067466476700998947920319041232474998094366956118241928517677613699552026915772060252797165729199688811 true .nil .nil)))) (.node 3242263314206551782288310423611295018522527432382495840170327507774634469622804 false (.node 67111938 true .nil (.node 824742774787 false (.node 83536279477333613723208063474884667838963734405232018164282277058574869833778155142462746759576821821305084521683476651157768637473 true .nil (.node 63854200964404000198236995561566513040318342439062287470284752132501282443613438878624999327498292873282116582796742173823424373241471225733650036112571534060925439761097005081042653914740878480539135242061630537561248477096072711227 true .nil (.node 4477941095057920055888787108730381874495333448581903814365406001202703291092894510187197289920069045594535086715118816155647195411022792464156011887389202960930831063527197788304427626791494961753949194591547104131122355051247378772761580304992296801600343737967829574704854505330474818642140538754948586433337706967327144024652004981894810711 true .nil .nil))) (.node 217584607805276751466543833020514497097208791328684796372535560296978597773252231169046 false (.node 67111938 true .nil (.node 824742774787 false (.node 412117114293106963695739581195155367088180049140208711795535125787729525765291205140076231160902561101282394573264179009812902297323011961195072549 true .nil (.node 26044441463414349203536994746428656270926115711227504407019367583213557519963360212587519399899981359933519571851663307001044507745406205559496646150591254006128381380422851281478646508354399282112174999732818465197807989478925142888582965427380777459387457 true .nil .nil)) (.node 14601855853697655996530090651164997773289784987545679771643717144180941126149198015833967690776 false (.node 67111938 true .nil (.node 23190291542486847569764818366386196298968605202144864522009687909768540645374368798690683783624097731609961027680038184174866813169896282338143390270396176564465499501497388 true .nil (.node 979913958633399893389922326038757675364240527714382366417476212823322080857214233951423370063146648602 false (.node 67111938 true .nil (.node 65760912581630459303118796420795897176054473220988795967634369111152956300668782641378384846525907160828740636 false (.node 67111938 true .nil (.node 19513662513808122746264069467087131088299019 true (.node 309522793365457063020344327 true .nil (.node 1399135517072913412 true .nil .nil)) .nil)) .nil)) .nil))) .nil))) .nil))) .nil))) (.node 31617966869941609479580000839859554438676054370419725 false (.node 67111938 true .nil (.node 824742774787 false (.node 83536279477333613723208063474884667838963734405232018164282277058574869833778155142462746759576821821305084521683476651157768637473 true .nil (.node 63854200964404000198236995561566513040318342439062287470284752132501282443613438878624999327498292873282116582796742173823424373241471225733650036112571534060925439761097005081042653914740878480539135242061630537561248477096072711227 true .nil (.node 4477941095057920055888787108730381874495333448581903814365406001202703291092894510187197289920069045594535086715118816155647195411022792464156011887389202960930831063527197788304427626791494961753949194591547104131122355051247378772761580304992296801600343737967829574704854505330474818642140538754948586433337706967327144024652004981894810711 true .nil .nil))) .nil)) .nil)) .nil)))))))))) .nil)
def atlas42Trie_2 : WordTrie := (.node 10143371272461672851443239880712 false (.node 1381149748155540682617743124148531024658153085259632061305392436078858655902685888732659760593047745166911357719742041529187224065066078890572300420134 false (.node 67111938 true .nil (.node 824742774787 false (.node 412117114293106963695739581195155367088180049140208711795535125787729525765291205140076231160902561101282394573264179009812902297323011961195072549 true .nil (.node 26044441463414349203536994746428656270926115711227504407019367583213557519963360212587519399899981359933519571851663307001044507745406205559496646150591254006128381380422851281478646508354399282112174999732818465197807989478925142888582965427380777459387457 true .nil .nil)) (.node 14601855853697655996530090651164997773289784987545679771643717144180941126149198015833967690776 false (.node 67111938 true .nil (.node 23190291542486847569764818366386196298968605202144864522009687909768540645374368798690683783624097731609961027680038184174866813169896282338143390270396176564465499501497388 true .nil (.node 979913958633399893389922326038757675364240527714382366417476212823322080857214233951423370063146648602 false (.node 67111938 true .nil (.node 65760912581630459303118796420795897176054473220988795967634369111152956300668782641378384846525907160828740636 false (.node 67111938 true .nil (.node 19513662513808122746264069467087131087957003 true (.node 1025 false (.node 37783544111994295563270 true .nil (.node 62285709875529666199982473854218432011306373552799728656795110735185026753820078221884615387279344161835563785093804769122328768615498654539680253323217777255218702406467264933443503791616880078259450087679522617296757792203638734849771830272849064384088257204290028265306562704357360768914250395987885668831197080158843171516126800084100631324459415292975879590748705237506949501820404894176716553851645958085999612381429099609450967593813558422764804800324003015830466437666061741351637162161840687087207831201395720451269982498620757042927871985266621626753574603985345056747733894569596250817489377675460122523326953952572601110726568936738127410270084372350267843290634753159515795359859134905919539000337054776306485196146222435539065022088987639177414161156480850036571787279677678506236082267890422743921394522788614714264002164733051381984982611225546876784143438482980876781182370040646401811798360488775478100983284019166944495 true .nil (.node 185348225304437369155712142579071784476664249887181708692841283688276445289747693597317064765628500979963564599628734140195366489266964615401223376304802847439356209805009582160208322077834401558226190713590544355425337183824278118517461667651265048560431024397394035998259684406158889240307716512691125603459554847945420920147250927825719137805553825421973532094265061137034026228685673207476190794191252679263506288235317654994494734145066217381655590628514553543163991103322842321446196968893452905892634844910405217270387079249649138208830346630808665847889420855035164067216351378729968620266515886843188624480386492989941239366312490528235458838498475599844746249127912290579318032325100618272794201834481312929772847243199276930735431671047405251143516994324286077647604212515296843972462020843251836228231574499087141308961602959402960236858218368464924495057846949188555399544867209207495887130595072446281374439880587337531140520869164990063110628642403574 true .nil .nil))) .nil) .nil)) .nil)) .nil))) .nil))) (.node 613609429825358163626174449714184 false (.node 137033898203213793223412651791353776705458666508 false (.node 1025 false (.node 7053435745622754505312800878672421408444629483994604238183654193448062794522177308924061799616402922082882225679897159314563060673671794997893752731399686877954680587777957398784762214832217571157144719362883545388816793538263435919304247530068854494138975059970971402065700028441613245941786602555822555200053907344876781707130138785616034522463368120075748260774874624920982717222304116395003406396451684616317069332673077945586188136810082006671443157700441582621210378424954654818982568033013171222748240513623038526672749659863012695786535677660690769560516874076908690 true .nil (.node 20953262599864242469470225912782149171377549584509565396297467284233525689378430051097613274510351404795565175598612309044430964319386372780366792218177429462506723933777225023110096318210146053266536494238389770556956822226865009413884223274089072169611551564461069276933813431039119314037762371041926953986769071385538770179151907140648976647355069762834337233547237634100535730817898804178529951647485164414551331445089250101809912123596662344469507108418779535435569906629801445556658544034736066406653866202205451404323527094435053357361323751865201182381933486008199755277474266936574994066453657 true .nil (.node 324331978397513000210015444487319761582496084408624073773238699464804396275304712453660715786255204941832141959515192903192070886232123744573667705865092329054980754378164682500326863817251864825253704759292092620137699321395870556095232641816874721210466105201860137312155831212503790739782992828866069501712786625486727538776920884541709797509720262600732777717967531522892738173127775010864985728632543093195466693547342673470704053064481964504313351157759172202577684851725295973883414491943025840773018164001397505375558514556015759214355439874915790993939877600962120920356775888214987894983977966049780945945758073055979212122959718654834495753828564169495055229522085877282909548477803139975494948365658903670429601963324051116057694226651683885192829230713833262277 true .nil .nil))) (.node 77531895053492391902214 false (.node 261841461890431425157508115822558142513025572360446149389813054073794886895941500137200663 false (.node 487467804918993269078323767824100094233517806262439153188459389344210713971384029985477813239971917380058459694806719729050769643442351967209684934181494593798523745323 false (.node 7466520151505217929179758666495851697703977726973192695965260610531763273051037226260721950640720357715438128094510851003827914095618251035664446257106976884523232935389462947667547927148328426832353720054028359749466070780152413364569797891660448832 false (.node 67111938 true .nil (.node 1309539723781047431474341945953302756248324218479629 false (.node 47724949951588217103215227941025503032645333368567109419382388419682130082158982436529690957699438198334661442369857344527040101834616155967842722723024575875333571326857602713598658240855350584942093471864868471941320965224051305470120565242357398893255891070101160690535774238332221543167534291880401578191300105946757601584569714441922867280065127754450126066081504212849176561239187536217189 false (.node 67111938 true .nil (.node 36152444018331872392237335262703551940043056089477210641140335980399199848677134565844563096642583142359615380886640403487 true .nil .nil)) (.node 19741285378 true (.node 68786588675 true .nil .nil) .nil)) .nil)) (.node 96152433126403 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 26592098540024389153776871034760840773483216341206961095463835062273152516344344917558328026721643882153488857194398929899778357210234359958144090111979274531208933228813168136214525348255120662089283962484262094784325892855291099765237575075299598783734015132946217892508077127 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 8414985218 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339710694460409535361851555839587830221908251103597459746224394812891752383475934561307 false (.node 67111938 true .nil (.node 19513662513808122746264069467087131089052683 true (.node 309522793365457063020344327 true .nil .nil) .nil)) (.node 11265 true (.node 56546008661856279049513413796609181007545729512914772541082211178040921107 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 102856590568728787384358556736556866906425771139187903962657808 true .nil (.node 2327033429091097057722326366320603431882543057953687829750804892573541597936156466084634633956748916917324969377627820026560736999344946044955408691674052133129257 true .nil .nil)) .nil) (.node 3133039947406712048144704123748275716923022063199382820853377208314800489456564955423255538356952292429937691891450147796162793358548630558274154925094 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 50790883374083 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339782795420795859490662893370356889326992732336549018069201391932712286968130243064859 false (.node 2140166642261579021469987952807919700575629329204076409716617164130099753602690391419096402968 true .nil (.node 161858085784579 true .nil .nil)) (.node 11265 true (.node 17089982466867630711748824730543183051835918924262635760199821367321528886778008429406170652869657 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 1016542056878274539973766812715693346868002136694442887956252008289318581758261521573059960815633601929877374829809422070139088911053923120545096236640577055493358931895359586371144502498012723684302164525804287039680159418485156132613407091329040786032798942821676636624763351993416 true .nil .nil)) (.node 20588608357122250581531963390099029021432739551304893931940462027924649163746092967433765218221606973649230810887958238912458763803184635917530975478547214952070820855554491038516376663573773835147671452254093772692850917739806712121761696435593539989015617 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 19513662513808122746264069363491144896349195 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 4332903483518917907849414663 false (.node 105187828086026525508908254884975292994630741220512392469478302182275385407934951585429869189034767777615839726795737777605642499025987578699404291209917186481861016533594394654536639372666179955234723244359875938297229129753378284978422164954316609687873860996651201208455615440385284443246360516424624050056212460064585596506093943911226615940955826422852501352337610902017831701882463301613608442738012628487169394920031584324590553509654194251159916473360318790695700726546613264606522373147183692245465299725726595026825367354796577175277478840112436169932500112 true .nil (.node 312434543524200190039663797156307888602803024470182196382333076096962467694874816143628728720917120704038017428170146630524910903693801985735323160257739035925974765137831380201007075680430657617201251206853420042055790815613569766259403518133246473364035405038741760049505494866695974119686253224042958291063206092703495531250327316817426467480676412359463352200015204104294004354875106658100841739848825041583487016054427903733099515612796441384381482084074173546548343834345382211855753899865956236531276239376363827160066494587282369708649835416004633462563654131307817289227790034109740183 true .nil .nil)) .nil)) (.node 105187828086026525508908254884975292994630741220512392469478302182275385407934951585429869189034767777615839726795737777605642499025987578699404291209917186481861016533594394654536639372666179955234723244359875938297229129753378284978422164954316609687873860996651201208455615440385284443246360516424624050056212460064585596506093943911226615940955826422852501352337610902017831701882463301613608442738012628487169394920031584324590553509654194251159916473360318790695700726546613264606522373147183692245465299725726595026825367354796577175277478840112436169932500112 true .nil (.node 312434543524200190039663797156307888602803024470182196382333076096962467694874816143628728720917120704038017428170146630524910903693801985735323160257739035925974765137831380201007075680430657617201251206853420042055790815613569766259403518133246473364035405038741760049505494866695974119686253224042958291063206092703495531250327316817426467480676412359463352200015204104294004354875106658100841739848825041583487016054427903733099515612796441384381482084074173546548343834345382211855753899865956236531276239376363827160066494587282369708649835416004633462563654131307817289227790034109740183 true .nil (.node 234103832527126141331341093059104334618320271382783330235096885869903669390524869506564446962581783390616766539808531860830286169473704311312337296360714697614785583718060828175981997759679957868863002762194480427184255018321014315792998024407116623787973649479634221463088557132929559654678994664001284098743912297088690045531219187526175979476179409218337152053626468827586178137438880838592816554051679766321890961229443070164639217758810096910862581178976588046029961038615430040790754578295360768541302952335898463246360996131497873614881541367559615812098126693799870715800809362299065380853237440942447908702618742905446545371472683324580 true .nil .nil)))) .nil)) (.node 94091566576680279905292076039 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 187095048329372343223401720422602768996763529380877 false (.node 41415954425076973791030554503422450224348946268575583475636475785876498 false (.node 261841461890431425157508115822558142513025572360446149389813054073794886895941500137356311 false (.node 487467804918993269078323767824100094233517806262439153188459389344210713971384029985477813239971917380058459694806719729050769643442351967209684934181494593798523970603 false (.node 7466520151505217929179758666495851697703977726973192695965260610531763273051037226260721950640720357715438128094510851003827914095618251035664446257106976884523232935389462947667547927148328426832353720054028359749466070780152413364569797891660448832 false (.node 67111938 true .nil (.node 1309539723781047431474341945953302756248324218868749 false (.node 3202767175707940245582144694623280503549383237265832020898451668451622990913915978711459662442281350928445821222042594233266278516565406103048745652609165931075441592808386407872923306468040966077199398678667284661397924635569588587816777076452489721721260111022233259023311360494940642358300188009138173776225324793166547125705073465001837598787940569616018904951518679135522442360188307838487700180071 true .nil (.node 23734850562 true .nil .nil)) .nil)) (.node 113884809976835 true (.node 1025 false (.node 67111938 true .nil (.node 1016542056878274539973766812715693346868002136694442887956252008289318581758261521573059960815633601929877374829809422070139088911053923120545096236640577055493358931895359586371144502498012723684302164525804287039680159418485156132613407091329040786032798942821676636624763351993416 true .nil .nil)) .nil) .nil)) (.node 9941937154 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339710694460409535361851555839587830221908251103597459746224394812891752383475934561307 false (.node 67111938 true .nil (.node 19513662513808122746264069467087131089640459 true (.node 309522793365457063020344327 true .nil .nil) .nil)) (.node 11265 true (.node 56546008661856279049513413796609181007545729512914772541082211178040921107 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 59038495837187 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339782795420795859490662893370356889326992732336549018069201391932712286968130243453979 false (.node 2140166642261579021469987952807919700575629329204076409716617164130099753602690391419096402968 true .nil (.node 194573372511235 true .nil .nil)) (.node 11265 true (.node 17089982466867630711748824730543183051835918924262635760199821367321528886778008429406170652869657 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 1016542056878274539973766812715693346868002136694442887956252008289318581758261521573059960815633601929877374829809422070139088911053923120545096236640577055493358931895359586371144502498012723684302164525804287039680159418485156132613407091329040786032798942821676636624763351993416 true .nil .nil)) (.node 20588608357122250581531963390099029021432739551304893931940462027924649163746092967433765218221606973649230810887958238912458763803184635917530975478547214952070820855554491038516376663573773835147671452254093772692850917739806712121761696435593539989015617 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 48313488277890559767012453300038046659161397491929107996252936047954962 true .nil .nil)) (.node 2804014845619480608631092483010229308419948010430448830099937436221695075586948974615804572912560211873124696094459453060839812043787763426315268508297296403729199766647775363581642492292767567533493483499887632481233260525564273097785675346333778160222254322143232754066677765758896206269867227257671129088138278914283814866146148908534001967898971748269971831738886657402684439819291178347230743598751045280279001230271716250255055691220752930864681426036 true .nil .nil)) .nil) (.node 3013506565116956119923753987707617093285651538174687553704924353659927386909384770752193076710419521393499936769037001849445494647731921990280275127638352849464647738057080460250801747785339319942492880502272140152826262925971816305910786957124140434567274624971429140252312853853481082737854177815326396671035280948114749969194442043135871359797178524195070983705728199862084964170089569934170169356171986997919667239931807931639442764337486961 true .nil (.node 8896641664810084504444681550957958319076586988152570989442403029413809582982622022573566665836128632444712825889420100295708791887764061053274047351986397284329269763901244270164123685530456471022658278412199855957423283839833229077334005906983038002522322700567116563545733321554450275351012418758757456797797421706839664731264187071527093874584389309579466476258224268102878921911728509220847540395447523687832592069276303274319238895586657940634645948419498970772943992 true .nil (.node 597721958174706549227117329257575707069605332103401429166935181960525500637571580640878533759007466618882964715504542956467543303241193094515789130393900714577184566695442590063118372838059985610241367295283107621923556955834635248694273601084774407218804528006544084698572269036397855878968049268417687563253592225060038749338140841219706222606356210706279199564140446642539264376719486122781649524278375951238680557391715110690594693612428390957268386864553277875247318430647418 false (.node 345562272391623691002899076085997397026193928410913831331412013928184347278767087690662140843125425614001472615790982720397173988126658455358626780795352625029581866 true .nil (.node 19513662513808122746264069363491145804885003 true (.node 309522793365457063020344327 true (.node 42312747132841149731114050614945431909753849164970802306894729363258981327953331644338060523758610983702316105027925028375584 true .nil .nil) (.node 1177827603495043676571489009334161629711575001008415585934769931010266034372820056059890836240674183973915 true .nil .nil)) .nil)) (.node 2142017064028105529421554540789938497125717939940345554642365920657159865491503874704785866855718302414740944763711842651247835177355484972038477581057467874298408312843615812973181644243534597177512970651468320313495438185378223009456977507222843077081724022935404291666125141546286970257783345732748876487922798243760057557131734314390356293069030991154222033302445064649547526308745873445640030429801491090254224022834727589297134428513990655139972099935386622318934729799675529656282170324297717990267483325981377927138590512160977588988552262061687432924353920879612436241432457613425420274840 true .nil .nil))))) (.node 31541859363033843813094739242673123788796851461967972773068416128314443315219383507990 false (.node 79362196390003866039585596081642553980691384268394580867385901481430621185687129110467984131279518204658152639517 true .nil (.node 5377858562 true (.node 1025 false (.node 67111938 true .nil (.node 19513662513808122746264069467087131087608843 true (.node 309522793365457063020344327 true .nil .nil) .nil)) .nil) .nil)) .nil)) .nil))) .nil)
def atlas42Trie_3 : WordTrie := (.node 10143371272461672851443239880712 false (.node 15633643057622963290871481883206033458253340746865471786502325264 false (.node 5055658499154904027225409485281060818401970982656452936509935335441 false (.node 510465093827497420315978519814769875978 false (.node 52380643847901734491670105391834489175011594482995422863885956170308320517544019631510616080496817915663031204902327836906187621829205466931138549255207 true .nil (.node 474759615734320850521882843149107428285114011356044581282328662157538510572564 true (.node 309522793365457063020344327 true (.node 42312747132841149731114050614945431909753849164970802306894729363258981327953331644338060523758610983702316105027925028375584 true .nil .nil) (.node 1177827603495043676571489009334161629711575001008415585934769931010266034372820056059890836240674183973915 true .nil .nil)) (.node 940826487432182788 true (.node 68786588675 true .nil .nil) .nil))) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502847893772835788501066244812894965881190812736677088274 true (.node 309522793365457063020344327 true (.node 842601189939026222370728580026100015418067188975532077938450478097 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil) (.node 721806901091677575034889200164462351361289656717403451724084821166863222333645296987841336130584 true .nil (.node 2071183185484642665422942249488179091396584289737613669288286683388478798783382949384243753809424064179658104131217298306079 true .nil (.node 114898232220170323542017571930743709893172532284182446553824730588060192257537186777116232288232101815472426209147070233637425852603991582542491618321897468672497021041094171775338968763756641455421094057567324423096155050331714096187 true .nil .nil)))) .nil) (.node 944873185115933646741749375752526834650631155159236948986773780341002029796440882197 true .nil (.node 2555458613419435231930011575636740123097961761966296946936335462871082286440297420704302257579440942486701224988 true .nil (.node 1919250709997631841812676416084775740832843470505871538260937721375450887739919857752926341890206474288929787104643446848076973230194444352966998627002879436321833 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 5165130265239398191470900848085360735949455256804272677206465697010688829405511525951055616832753456478535426430096903199 true .nil (.node 2970186631360631505204082084072127364330761765445938728308508526918015076763259001588136546974326150361687589070882369028255231805701188488117667405614997846368353171558618734741595323673899624227051711957313042008395709144583976465900291715568630403959360890888485173525202241842625068883120575421615968378704377095321397516365381906629361871030382979048292281357406423952307275427013503514585401741282407 true .nil .nil)) .nil) (.node 3225175408936584712816839264357898996515821892636511382264925890648933391564147663034481191803526644793591958454829251048311341078069714043961151526716815476316115306339478552610067666564048524825598788392392716205720014364814013157088404442620732763511843130593328521579354021988146760218001268576952222604045160440125951441009525125286560449043795581620403306284103127521189072402102567832676 true .nil .nil)) (.node 1177827603495043676571489009334161629711575001008415585934769931010266034372820056059890836240674183973915 true .nil .nil)) (.node 554874045907453052983551192057051490615732358530945130350406015302279819018448516898357793118373476966770356858671884756595887642112109980719081150417807396962579705333526702590915960995653065483253646659411495042742337987485246920068156 true .nil (.node 476169241644815787345096103150033630898139633423892302044753635656749068368461385701884137983917858726293881724023655160005789314903689394217567295927486918516677153853206025243486690375690702695951271060507245709984073768632186689233118891603847237503534763074 true .nil .nil)))))) (.node 23781291773436978962924580116621872235927216345557375336002194764755686027044860355618766240582776145840318965490029106756639897191187491 false (.node 67111938 true .nil (.node 6881405762081427456251959881027804602398561154171020783156945250033452852457742393172886337983556681677851 true .nil .nil)) .nil)) .nil) .nil)) (.node 19513662513808122746264069363491144896775179 true (.node 309522793365457063020344327 true (.node 42312747132841149731106491476440581820543217797273883807456068807395578861788103499269452405310003451198476030876922465487904 true .nil .nil) (.node 1170268464990193587360857641637243130272914445145013119769541785941657915924212523556050762089671621086235 true .nil (.node 241536114170010628 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 42312747132841149731106491476440581820543217797273883807456068807395578861788103499269452405310003451198476030876922465487904 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 6355916519819898200310156766050864137 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 22838751016769084885325977049976740521819063308 true (.node 309522793365457063020344327 true (.node 1532682635914218230701570428870731786387735885712983054 false (.node 41415954425076973791030554503422450224348946268575583475636475785999378 false (.node 261841461890431425157508115822558142513025572360446149389813054073794886895941500137542679 false (.node 487467804918993269078323767824100094233517806262439153188459389344210713971384029985477813239971917380058459694806719729050769643442351967209684934181494593798524234795 false (.node 7466520151505217929179758666495851697703977726973192695965260610531763273051037226260721950640720357715438128094510851003827914095618251035664446257106976884523232935389462947667547927148328426832353720054028359749466070780152413364569797891660448832 false (.node 67111938 true .nil (.node 1309539723781047431474341945953302756248324219356173 false (.node 3202767175707940245582144694623280503549383237265832020898451668451622990913915978711459662442281350928445821222042594233266278516565406103048745652609165931075441592808386407872923306468040966077199398678667284661397924635569588587816777076452489721721260111022233259023311360494940642358300188009138173776225324793166547125705073465001837598787940569616018904951518679135522442360188307838487700180071 true .nil (.node 28550650882 true .nil .nil)) .nil)) (.node 136427986504707 true (.node 68786588675 true .nil .nil) .nil)) (.node 11787695106 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339710694460409535361851555839587830221908251103597459746224394812891752383475934561307 false (.node 67111938 true .nil (.node 19513662513808122746264069467087131090379787 true .nil .nil)) (.node 11265 true (.node 56546008661856279049513413796609181007545729512914772541082211178040921107 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 69485383252995 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 14353365326583219957982509525665705220800807136009168548077124023711008283605954609945022880827915384852042467187949857149598004073363414541313222923040300204605989740254464244365935490572692611927091 true .nil (.node 11265 true (.node 17089982466867630711748824730543183051835918924262635760199821367321528886778008429406170652869657 false (.node 309522793365457063053888519 true .nil (.node 20588608357122250581531963390099029021432739551304893931940462027924649163746092967433765218221606973649230810887958238912458763803184635917530975478547214952070820855554491038516376663573773835147671452254093772692850917739806712121761696435593539989015617 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 48313488277890559767012453300038046659161397491929107996252936047954962 true .nil .nil)) .nil) (.node 42151984298103979191870145083474953 false (.node 1122581694080727394086196443474770138771117396593677 false (.node 79362196390003866039585596081642553980691384268394580867385901481430621185687129110467984131279518204658152639517 true .nil (.node 6250396674 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814770140170 true (.node 309522793365457063020344327 true (.node 42312747132841149731111670886156902627148031923258529329688680261135254524558362742161230572860382364638042236481361544219680 true .nil .nil) (.node 474759615734320850521882843149107428285114011356044581282328662157538511062036 true (.node 309522793365457063020344327 true (.node 42312747132841149731114050614945431909753849164970802306894729363258981327953331644338060523758610983702316105027925028375584 true .nil .nil) (.node 1177827603495043676571489009334161629711575001008415585934769931010266034372820056059890836240674183973915 true .nil .nil)) (.node 1124374289659034628 true .nil .nil))) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502847893772835788501066244812894965881190812736677088274 true (.node 309522793365457063020344327 true (.node 842601189939026222370728580026100015418067188975532077938450478097 true .nil .nil) .nil) (.node 721806901091677575034889200164462351361289656717403451724084821166863222333645296987841336130584 true .nil (.node 2071183185484642665422942249488179091396584289737613669288286683388478798783382949384243753809424064179658104131217298306079 true .nil (.node 114898232220170323542017571930743709893172532284182446553824730588060192257537186777116232288232101815472426209147070233637425852603991582542491618321897468672497021041094171775338968763756641455421094057567324423096155050331714096187 true .nil .nil)))) .nil) (.node 944873185115933646741749375752526834650631155159236948986773780341002029796440882197 true .nil (.node 2555458613419435231930011575636740123097961761966296946936335462871082286440297420704302257579440942486701224988 true .nil (.node 1919250709997631841812676416084775740832843470505871538260937721375450887739919857752926341890206474288929787104643446848076973230194444352966998627002879436321833 true (.node 309522793365457063020344327 true .nil .nil) (.node 554874045907453052983551192057051490615732358530945130350406015302279819018448516898357793118373476966770356858671884756595887642112109980719081150417807396962579705333526702590915960995653065483253646659411495042742337987485246920068156 true .nil (.node 476169241644815787345096103150033630898139633423892302044753635656749068368461385701884137983917858726293881724023655160005789314903689394217567295927486918516677153853206025243486690375690702695951271060507245709984073768632186689233118891603847237503534763074 true .nil .nil)))))) (.node 1595935475367901033793766689303481363306215475632586978954020740211000432479698638241825217339922977087347154072747233439099619437698803652627493 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19513662513808122746264069363491144896805899 true (.node 309522793365457063020344327 true (.node 42312747132841149731106491476440581820543217797273883807456068807395578861788103499269452405310003451198476030876922465487904 true .nil .nil) (.node 1170268464990193587360857641637243130272914445145013119769541785941657915924212523556050762089671621086235 true .nil (.node 268562935436684292 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 42312747132841149731106491476440581820543217797273883807456068807395578861788103499269452405310003451198476030876922465487904 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil)) (.node 1069989884808575551915860820618588010691969477889016945007256844927536070370184906271738213210337282668072818077493785330256300802090107357652632088079429069520103368554602478616698175313769401395140990194045727321118315348493941963730357476809713781056555896581348524377161143797229510167371208156416925873722187547315649982154298755758049001163099544976986005191493124845618272 true .nil (.node 3153199955053425488218444529126656447385835705654431768384335046685854432672994114155965952261008858736639483941057096258615156209744684804994688888025954610173773608125916281504300061223954900764818271216379079722207760641510132449697607761142872047456096602667760512239550594790913949691296710263307009228874466514674917410328478294083084595905574315829604120129396420058088654532419949017384119984731239 true .nil .nil))) .nil) (.node 1176963249381295650781237148926164075131024433561256006259485046087922670992161233575409854322990597611501058723458707703427736666087365345009118994606387917848916025255607900342877351637749332512044370327095472431829046290876588046128056941077046252962369575417988047990817516254998718285223317997000949827132144037887644307858255967200178984402592093403383763715165 true .nil (.node 3437868241982775931629495854834970055233237131278781179135464568643529477593228327153914168311687935321742099102270053688838798877587862068822813961245083793995004328188579127614870902482987762715031950566341971400084849796683516352950253753610617946879398642868963403213851632190701988793745413581964313635960984290118623423674669988811328252170501566759576370195350555052431803366503023129700 true .nil (.node 231077628860153606403368479741796710594510665121089530937395260462829786476219806146291730423966180934579645117162892935058434900073088325750016872559276891349096336278265327122358731304642510734773409096360434629484558155862426167268774951550015072437208346951927576081778617005003170228275876402890393611461566838476759963181424366973918206959551452667512347881690134391650609080427613178247893746790 false (.node 345562272391623691002899076085997397026193928180175683045325943661078288452326085248115187675279769926496266440528036026509508647684715266752560788231739113792867370 true .nil (.node 19513662513808122746264069363491145804135435 true (.node 309522793365457063020344327 true (.node 42312747132841149731114050614945431909753849164970802306894729363258981327953331644338060523758610983702316105027925028375584 true .nil .nil) (.node 1177827603495043676571489009334161629711575001008415585934769931010266034372820056059890836240674183973915 true .nil .nil)) .nil)) (.node 818194325213358849760109913199417308199361175812874824948965517286543392954906269399259779052882721753257408264160672682601238891391056836087572118696241919426178332543401976304513342946725992588792889928198313522440986051371377860271697915456945237440629713176378711022683973061140051766304379548454260257416159257219039127805641733120288504346101461775684046858735756636520094592012829381727733174823208632857669903860999033979237631261291680193190115521642516369404089490683564279707765902906987270090743861456407684 true .nil .nil))))) (.node 42309172981674785881228123321027593 false (.node 104965880671206794793191818963316427179346699274899843601927184 true .nil (.node 28797076702211 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 5691875995095523564099443678668717956208422186482938353255663949607328644258073621 true .nil (.node 11265 true (.node 1532682635914218230701570428870731786387735885712983054 false (.node 137033898203213793223412651791353776705458666508 false (.node 6836678107491092494951942409939189550140363494564158427510508471833291007578544657950519647043089239032402367666886565225956659428200470311600131110 true .nil (.node 77531895053492392496134 false (.node 261841461890431425157508115822558142513025572360446149389813054073794886895941500138073111 false (.node 487467804918993269078323767824100094233517806262439153188459389344210713971384029985477813239971917380058459694806719729050769643442351967209684934181494593798525019179 false (.node 501069685400623065299686055902691468145385353538473120279326023036733069171376922276068017927362815347956688038709107846540150966446528204670264473503501145194613343901372255988060591056479080223626376598999861846569992616599622207754696985218927790617791554 true .nil (.node 199659385650179 true .nil .nil)) (.node 17090079746 true (.node 1025 false (.node 67111938 true .nil (.node 4413140138956527391630534084846878635345823699978979054115723278406164627579524443325822801205167976132682080820661278 true .nil .nil)) .nil) .nil)) (.node 99039104195587 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 19513662513808122746264069363491144896349195 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 345562272399480672490581103647718231356432261059883520826336432590862111501250288626849206992411398418796531324678745787650751429966723636371149686189475726840826922 true .nil (.node 403113221178480825320368485168316516397192255553797564212506630544635459630865079469172013750012980859817344938466505791199722826656689406850911625144778203712195626 true .nil .nil))) (.node 4861574413264727264560128402213990602067154930175556013746395849837744678317932574292756210810667974292425594493533223163383274231514008611 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 158024519923366471284948287246764921528631081239311889353593974298620654745764286973309223933866071152747486411451048997167879014603473411952855478466777594298275344707928855921172651162541130091835818971717331509731714748521158052864360798952677489662524663148141158297517181271754800583756652960983373196083910337788507070994340611697962077363600052396312874766501157624092432964481714578427225607223949640970215030181510683938986603528276977844702658535099728188697118704403641136772539723018510262497441125129414093233517567058753878291005808097450925729978312898138951867956704769348906182382952120771739 true (.node 309522793365457063020344327 true (.node 42312747132841149731111670886156902627148031923258529329688680261135254524558362742161230572860382364638042236481361544219680 true .nil .nil) (.node 474759615734320850521882843149107428285114011356044581282328662157538512575508 true .nil .nil)) (.node 476715014020640849270700195789022970761294859 true (.node 309522793365457063020344327 true (.node 12555736153409275745908594181379725358212216911434749398031 true (.node 309522793365457063020344327 true (.node 187095048329372342614956984564734203256481184564237 true (.node 309522793365457063020344327 true (.node 1532682635914218230701570428870731786387735885712983054 false (.node 41415954425076973791030554503422450224348946268575583475636475786155026 false (.node 261841461890431425157508115822558142513025572360446149389813054073794886895941500137767959 false (.node 487467804918993269078323767824100094233517806262439153188459389344210713971384029985477813239971917380058459694806719729050769643442351967209684934181494593798524570667 false (.node 7466520151505217929179758666495851697703977726973192695965260610531763273051037226260721950640720357715438128094510851003827914095618251035664446257106976884523232935389462947667547927148328426832353720054028359749466070780152413364569797891660448832 false (.node 67111938 true .nil (.node 15713859690124944145756450087751436381825718704169582369141411141064487113240382275413503790021414556527720130197398005325771873601940755527910911796775539572966039341194383486870761704637386602518599886047482103128198660169743647702372459213461441760906102021995710246140707556424725102675088269287519993988162961376365244052521939342243265926562851193804183540797602296473781492266731135218088148119216729879885598100091743591355739851043390960712027252 true .nil .nil)) (.node 162545381229571 true .nil .nil)) (.node 13952291842 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 115444960345719855281593630793889176892901686849027305514417130643789171836854847424980658057424362339745906297885 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 81994173776899 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 14353365326583219957982509525665705220800807136009168548077124023711008283605954609945022880827915389756268701662359406328567841438655069669122806253915060003013521300070954636716638343293644218305587 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 48313488277890559767012453300038046659161397491929107996252936047954962 true .nil .nil)) .nil) (.node 31541859363033843813094739242673123788796851461967972773068416128314443315219383692310 false (.node 79362196390003866039585596081642553980691384268394580867385901481430621185687129110467984131279518204658152639517 true .nil (.node 7257185282 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814770473994 true (.node 309522793365457063020344327 true (.node 42312747132841149731111670886156902627148031923258529329688680261135254524558362742161230572860382364638042236481361544219680 true .nil .nil) (.node 474759615734320850521882843149107428285114011356044581282328662157538511651860 true (.node 309522793365457063020344327 true .nil .nil) (.node 1338328124701594628 true .nil .nil))) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true (.node 309522793365457063020344327 true (.node 56546008661856279049513413796609181007545729512914772541082211178040921107 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil) .nil) .nil) .nil)))) .nil)
def atlas42Trie_4 : WordTrie := (.node 10143371272461672851443239880712 false (.node 476715014020640849270700195789022970761294859 false (.node 1025 false (.node 309522793365457269254260743 false (.node 1532682635914218237015334964392526007506022506680372238 false (.node 38483219334776685841029611829265846296093824359182174462689425244846910555992896406375636034627462859417639191581 false (.node 5149279123419876262588785232394894913229255716387889822255137861277594228693500475848922323481199979397166669331427592756800796945217750003865412419970925608 false (.node 309522793365457269254260743 false (.node 721806901091677575034889200164462351361289656717403451724084821166863222333645296987841336130584 true .nil (.node 2071183185484642665422942249488179091396584289737613669288286683388478798783382949384243753809424064179658104131217298306079 true .nil (.node 114898232220170323542017571930743709893172532284182446553824730588060192257537186777116232288232101815472426209147070233637425852603991582542491618321897468672497021041094171775338968763756641455421094057567324423096155050331714096187 true .nil .nil))) (.node 944873185115933646741749375752526834650631155159236948986773780341002029796440882197 true .nil (.node 2555458613419435231930011575636740123097961761966296946936335462871082286440297420704302257579440942486701224988 true .nil (.node 1919250709997631841812676416084775740832843470505871538260937721375450887739919857752926341890206474288929787104643446848076973230194444352966998627002879436321833 true .nil .nil)))) (.node 19513662513808122746264069363491144896936971 true (.node 309522793365457063020344327 true (.node 42312747132841149731106491476440581820543217797273883807456068807395578861788103499269452405310003451198476030876922465487904 true .nil .nil) (.node 1170268464990193587360857641637243130272914445145013119769541785941657915924212523556050762089671621086235 true .nil (.node 367658485024824324 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 42312747132841149731106491476440581820543217797273883807456068807395578861788103499269452405310003451198476030876922465487904 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 42309172981674785881228123321076745 false (.node 104965880671206794793191818963316427179346699274899843601927184 true .nil (.node 32921017189379 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 5691875995095523564099443678668717956208422186482938353255663949607328644258073621 true .nil (.node 11265 true (.node 1532682635914218230701570428870731786387735885712983054 false (.node 137033898203213793223412651791353776705458666508 false (.node 6836678107491092494951942409939189550140363494564158427510508471833291007578544657950519647043089239032402367666886565225956659428200470311600131110 true .nil (.node 77531895053492393337862 false (.node 17571883055566145412221390723632302517999251364059339618724647231262947028595120284804420779250713 true .nil (.node 166944015033347 true .nil .nil)) .nil)) (.node 19513662513808122746264069363491144896349195 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 345562272399480672490581103647718231356432261059883520826336432590862111501250288626849206992411398418796531324678745787650751429966723636371149686189475726840826922 true .nil (.node 403113221178480825320368485168316516397192255553797564212506630544635459630865079469172013750012980859817344938466505791199722826656689406850911625144778203712195626 true .nil .nil))) (.node 4861574413264727264560128402213990602067154930175556013746395849837744678317932574292756210810667974292425594493533223163383274231514008611 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 6169420278969185016689786361751626646857874213008439996042271908182918381660336178156304885332288197373738656262248758342716653557333616528212678311077735618371739115307700793640930409017178622063968345662193188902602607340841877458533611816460370645728514971253328466482904322830241714840650 true .nil (.node 17953269780826710488760447888106126146326837253758760111259907181701455847819937939744052275746789764209469353422860807952492389124153951496222549957550665292318521089174374466920176196105370831085784296352105404165264121547764864634382874339113308809801448376581061291450431690903075620465416976521689031437250860168273 true .nil .nil))) (.node 7002412086873719798457086225824661288672397424901265299663586368296753447794477949054157034075186007440386767818508268202304380643806180909793266321033089969385121955831069168880455870933368878745328551357473695605836112730748779058050612960999612614762743671559652889375038678087 true .nil (.node 20146028111056117329199058871498263040297148411637316321518372287485145362503797474809715218424073685599683943712240244256817381316900859263292815424722411913330636214514042520761496341291595715430887577154145368525746961582861640640092169543953882903676375668837715068459217044601774056427404605163642565710 true .nil (.node 1354922401077200292596486564359959148731087545826683753434524597791897814312895372000514900164401780363057980167376198595929420327204296067726380554818395722897490801919170701726767369970182097215887255125614009307140877604056985484382886945793244063508427329539995520510343581870140247175317505858997570127307736144 false (.node 5149279123419876262588785232394894913229255795815105114277422827660473109062785357651058295271068561892257523887532188602099809080774340737058195844370531368 false (.node 67111938 true .nil (.node 168902020111923102718364969845153869046939522747538076626873291662590240299727971992655936186673628496904653966006017374692245435591166550791090447839417836004653000691823277232045664987231334240187678080349319159258978175615593086835961545252919019590468481567155231022824959125175916846154780442860405922696287726673 true .nil .nil)) (.node 19513662513808122746264069363491145803623435 true (.node 1025 false (.node 37783544111994295563270 true (.node 42312747132841149731114050614945431909753849164970802306894729363258981327953331644338060523758610983702316105027925028375584 true .nil .nil) (.node 1356694879055069258068699124188754886377537082615465256178548093210549476863758917112340570166541903934273138397039998424124390593987831555918965258946163262223507247221706344819358531390745728926650342972317730992647422366130178609150293965443364171710919363959608513999536952030940609536221825350708656802776043644363656853623997022802920422245395396402131831901423852246392969054029187967891982157527496122992923646946556114976960350320206851723208788341601396227098882623426845543402143601492044462331288523867988126118221090379744240870433454828985315241551815425508039715452129251646732776196946861600995484175488141076660993755410615420200745676433577627663265783150203315041514840101583054399412347723197073850515093548574927349854002506257775089528034074047565838706780612347772034846113563335157590816745795597485872126389821534956563801073472779357603100599601990972195311808395419426477389158493365474229804999704304796111514175081427774957731792247086408799415982075831547782211891107908905602843973767615671404869214920523036540542401557965568093111416422648187970440731414331589561493338750619752744446550628187124352217642226313762085 true .nil (.node 4032335912931873460653764460671980942304078644942572957732877431033041314875660119321069155747435213102546066063834310229473655622206946853830629135857524913975551722193908605205020304432997913381397645652574183533640733519713488378367605147631315232494449837273689341448410320283783042045554276132239159426463744334891829882970124028692641299249132103899324328178383221462812472509308664740752722499126107869035526514152961497117093889666491245818142499674647160015083064674917269211937834042774519245763304488514354160673685822604349858969152179094768412359741655024332098513268415406544793396291583782911411798008239705931703894404454299099741393854870590040613634412454056842125788097382726760934634439860921891809943835724655861320974347989346735087467503223974001872859805559363474398341462142897992784534861074146809679139530342841298574426774948116969437727855386169708371673309925138545221952060613708072256688692370179360974952052768886558119419960479338952095312728986037330985467089548086096171399858384892377926739527373520706093373537124159973214035160120307831531330487291945132415928019919627301548079841823028116877672014123887820841333696287957463343334176044 true .nil .nil))) (.node 17550998978242928930692210932585025276416167631870740442496090099368483340335191131530565563450393 false (.node 67111938 true .nil (.node 2516836227654264907812550214605836109026365321092874953551192457416508202250718653092621806065345235122809618204921742896620116168128945690260685203066734016010954986390818316221917643952836606505329580312212097037717374795907632810413264412476405793286390327917862400752677904444574070664566463870708998466639 false (.node 65568799423407696265826647602014785633391363224861487745228042925235874515033026640394199654586721149597401207347332834264347579492266935766472356921017558619543522792334175740797421610636877003945889762366803687087654025674307770370858523585357370336389969279492324710122201153557483568698536718499522805503681641139100327036637149962956966102750640871495840271763052436408431269575813111627197215000018536469704435358898600481393775 true .nil (.node 25748417538 true .nil .nil)) .nil)) .nil)) .nil)) (.node 4723959648483548027684377742097807569304989820369495769312216913562191780600891925747911172866967010506387483988062428979656757323656508858894199592210752499687105413371805299698905242609704603274307084087548570119201622461034842502163067768058329948588707523805771321318671109534394338287529616564095246938627363815941293136069807456030553473404947178282564886106945615068975835459367081961774824690710681466626150075043025036250222 true .nil (.node 5363674712958228472947499590138918747370435452864535330238189198060987659050237392666075355093504842928812688446387066941304136201711671237728295117954623386618598100148217152924243994046991102807882620950543715259367236178109810104672105846344551862286058721115264218096581926678018557687923899206428670178657746296861754962844572295972533559857238438895728146544265431442715369127300588971354815585397104398311409741216892487117637290411327698625822108059974278150461716505222006565759438616649282390177529275243727008901 false (.node 936876223726036121381400846619818917263594544831046872455548909067475662087564348308156018311574497723230979306842569869938022669793044631863663805008193861955749570760544512865634491696541906627058311385401906847267963459433605725407562175703865095148000092918089486228578022122150826934482904599702746961808938827507172046383231059826847975316307902625741358710581014418517334527221396629052894983214768710278683638653521005 true .nil (.node 24271807490 true .nil .nil)) .nil)))))) (.node 2839660817946692498748905588308533867615243 false (.node 7044986697102859184214341393709747159036533557759253116392854398176274 true .nil (.node 29759333958659 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 381975332059730157871945693993937308054111083656254072327510161531172172289309296067349527 true .nil (.node 11265 true (.node 187095048329372342614956984564734203256481184564237 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 187095048329372343223401720422602768996763529380877 false (.node 41415954425076973791030554503422450224348946268575583475636475787209746 false (.node 17571883055566145412221390723632302517999251364059339618724647231262947028595120284804695690716185 true .nil (.node 167081487545347 true .nil .nil)) (.node 48313488277890559767012453300038046659161397491929107996252936047954962 true .nil .nil)) (.node 17317364135912068558926859395907647597638056470271490980940721995688238011472330519434098226136203470575981090049053 true .nil .nil)) .nil) (.node 28279665476891621527403568291842800318649587152198028929335346882744376478880767558428260139514218941466 true .nil .nil)) (.node 42151984298103979191870145083474953 false (.node 1122581694080727394086196443474770138771117397687309 false (.node 1182588881105242163532757700706162363003065947717347456028847418448785263086663620329916240741007301280795 false (.node 67111938 true .nil (.node 253879061911620055087424741189211619446679152912504652908690573625120268717449562087830542500505669477578545882326644241206304 true .nil .nil)) (.node 17157194754 true (.node 68786588675 true .nil .nil) .nil)) (.node 19513662513808122746264069363491144898102283 true (.node 309522793365457063020344327 true (.node 630509065580981220768488816565879908510196474153904375545025897136264724460066907096944040139168552327133357984973854 false (.node 67111938 true .nil (.node 253879061911620055087424741189211619446679152912504652908690573625120268717449562087830542500505669477578545882326644241206304 true .nil .nil)) .nil) (.node 17438359036895537188065910959798740301622665601149396892928209691370396553340740852893155248309273 false (.node 67111938 true .nil (.node 253879061911620055087424741189211619446679152912504652908690573625120268717449562087830542500505669477578545882326644241206304 true .nil .nil)) (.node 1152525911035657220 true .nil .nil))) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 34423741767187902403307303717469910311033386253552653 true (.node 309522793365457063020344327 true (.node 2049 false (.node 102856590568728787384358556736556866906425771139187903962657808 true (.node 309522793365457063020344327 true (.node 12555736153409275745908594181379725358212216911434749398031 true (.node 309522793365457063020344327 true (.node 187095048329372342614956984564734203256481184564237 true (.node 309522793365457063020344327 true (.node 1532682635914218230701570428870731786387735885712983054 false (.node 41415954425076973791030554503422450224348946268575583475636475786341394 false (.node 261841461890431425157508115822558142513025572360446149389813054073794886895941500138032151 false (.node 487467804918993269078323767824100094233517806262439153188459389344210713971384029985477813239971917380058459694806719729050769643442351967209684934181494593798524959787 false (.node 501069685400623065299686055902691468145385353538473120279326023036733069171376922276068017927362815347956688038709107846540150966446528204670264473503501145194613343901372255988060591056479080223626376598999861846569992616599622207754696985218927790617791554 true .nil (.node 195260667956227 true .nil .nil)) (.node 16704144386 true (.node 1025 false (.node 67111938 true .nil (.node 4413140138956527391630534084846878635345823699978979054115723278406164627579524443325822801205167976132682080820661278 true .nil .nil)) .nil) .nil)) (.node 97114623255555 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 48313488277890559767012453300038046659161397491929107996252936047954962 true .nil .nil)) .nil) (.node 42151984298103979191870145083474953 false (.node 1122581694080727394086196443474770138771117396835341 false (.node 79362196390003866039585596081642553980691384268394580867385901481430621185687129110467984131279518204658152639517 true .nil (.node 8666682370 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814770922506 true (.node 309522793365457063020344327 true (.node 42312747132841149731111670886156902627148031923258529329688680261135254524558362742161230572860382364638042236481361544219680 true .nil .nil) (.node 474759615734320850521882843149107428285114011356044581282328662157538512481300 true .nil .nil)) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502847893772835788501066244812894965881190812736677088274 true .nil (.node 721806901091677575034889200164462351361289656717403451724084821166863222333645296987841336130584 true .nil .nil)) .nil) (.node 944873185115933646741749375752526834650631155159236948986773780341002029796440882197 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19513662513808122746264069363491144897250315 true (.node 309522793365457063020344327 true (.node 42312747132841149731106491476440581820543217797273883807456068807395578861788103499269452405310003451198476030876922465487904 true .nil .nil) (.node 1170268464990193587360857641637243130272914445145013119769541785941657915924212523556050762089671621086235 true .nil (.node 582737257817623556 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 42312747132841149731106491476440581820543217797273883807456068807395578861788103499269452405310003451198476030876922465487904 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil)) .nil) (.node 42309172981674785881228123321207817 false (.node 104965880671206794793191818963316427179346699274899843601927184 true .nil (.node 45017641896963 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 5691875995095523564099443678668717956208422186482938353255663949607328644258073621 true .nil (.node 11265 true (.node 1532682635914218230701570428870731786387735885712983054 false (.node 7008835552215562839709129860940718627705179122088507560963140602755583807684659844276396958822880346375863300499548030602756282275163246750979381493762722159166136087798889334347575019879387892786 true .nil (.node 19513662513808122746264069363491144896349195 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 345562272399480672490581103647718231356432261059883520826336432590862111501250288626849206992411398418796531324678745787650751429966723636371149686189475726840826922 true .nil (.node 403113221178480825320368485168316516397192255553797564212506630544635459630865079469172013750012980859817344938466505791199722826656689406850911625144778203712195626 true .nil .nil))) (.node 4861574413264727264560128402213990602067154930175556013746395849837744678317932574292756210810667974292425594493533223163383274231514008611 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) (.node 2839660817946692498748905588308533867678731 false (.node 7044986697102859184214341393709747159036533557759253116392854398176274 true .nil (.node 36082599740419 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 381975332059730157871945693993937308054111083656254072327510161531172172289309296067349527 true .nil (.node 11265 true (.node 187095048329372342614956984564734203256481184564237 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 5165130265239398177332511910691066045057436827710508099407226804636949512487410850994977351911119468543675031530764241951 true .nil (.node 17317364135912068558926859395907647597638056470271490980940721995688238011472330519434098226136203470575981090049053 true .nil .nil)) .nil) (.node 28279665476891621527403568291842800318649587152198028929335346882744376478880767558428260139514218941466 true .nil .nil)) (.node 42151984298103979191870145083474953 false (.node 1122581694080727394086196443474770138771117398924301 false (.node 1182588881105242163532757700706162363003065947717347456028847418448785263086663620329916240741007301280795 false (.node 67111938 true .nil (.node 253879061911620055087424741189211619446679152912504652908690573625120268717449562087830542500505669477578545882326644241206304 true .nil .nil)) (.node 29456747522 true .nil .nil)) (.node 19513662513808122746264069363491144899339275 true (.node 309522793365457063020344327 true (.node 42312747132841149731106491476440581820543217797273883807456068807395578861788103499269452405310003451198476030876922465487904 true .nil .nil) (.node 1170268464990193587360857641637243130272914445145013119769541785941657915924212523556050762089671621086235 true .nil .nil)) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 539665442882975662054580883371685047641997974038491111532147489681254976141153318293511985234591688076873235716899953958646250223439201600150017993317015308860520876761466184672584723756313270053938 true .nil (.node 1561730215524100758674156160969001523227779914518151036611657592555288748032039145455455535853766740011380070085858764303268701188686053363209844965297299022404907656628521953425715147792593257541582662617043926611106344219705 true .nil (.node 2832675281917622895479002165749265234475258413899605155913259127101272498798296834094794594964442423611530171079241201488882644119609344756945998648811345691331913754154207247083605365908162030272199404471352422942424381251212849286164811826260872923389177015747817176355503078097470813645041868221275674972051843168644115134042143882980637790366832470291879864378286057772700308869097150268784438208182328512544734691082105468606904413053189581279167465213063937435237897886454104072060605756542 true .nil (.node 8337363798376518177189688171793094950526751084161726398961501680761734899591532610339146760040380273018197644022647682103198567348394665891144450757621400922865206866036311832500634124930178756193413493831978010311525328696567917984104009175780786122726906272631564240238238906020182257875375545896408018136547589153222550392153992537108634339677304493447190164338384014071033477832641622017832557622024391852210049210103675647075240188315224089906867602504841534656999716347092756389776811561226828031907854962899508278405 true .nil .nil))))) .nil) .nil) .nil)) .nil)
def atlas42Trie_5 : WordTrie := (.node 10143371272461672851443239880712 false (.node 34423741767187902403307303717469910311033386253552653 false (.node 1025 false (.node 639540461641643591413838468618641051463540159195650382273052006472662518047703337131594425536026163458205363384737883271923362393713356254864502822552597015985345922541321301563680517167 true .nil (.node 1804351196283524695966826211480226622266003616688826945767777488274306807652060429269724671433872462738473463812336144416915562512400947770566856718482422193667336586359770996546926313203215807533322818474800591926 true .nil (.node 121440960784466891449397727343137345565747527774860065013650580284219886977791432480131806532824835844882645483778273337531411196236448316274527709564184025648706801727677466393483726579859408123233468023049354820787897400 false (.node 1122581694080727394086196443474770138771117413665805 false (.node 1915356624147133555053789033789667737663576589617367181836594274176550887115606247251763130215049829799382057395098180743703761033222169065517174820716459094234875305908881941170962425316105192789731012933774440661901037911473495234243446631071083012711115742992485335086484478964471301318025480995971494123634236977271737600331649059023881065799459727499849065493394271256857538242326646419935285031058271514545389916294807374551424584283912202234788392538301991775100704076673463977585364401646109380536938936631218511523867146228518621381227062069296828283359895322211401727381670051667357313232815574091602082382792435554212216535775780060904898030778407694278155127562229010351450160989195649001568674045300710839715930790881479259172727745820070495099597740206837278520215806004161060872680432232433949634992608311948652759369307140623014139848828960280650339804337473910924322534357252530493576193529118128821317553701951997781333298145467305446043963230263031424213207023478507730416048156704667197685722625368106246288553030191046453610133638266211964896527479117394112928058336542529613051329420277427749111373024259254245231736786065067139858207308529671879609879090240903597158589320738122171935386802272753791449317850588487676126617968947520530133465748537773664656857179385683914400561327140090908983970081608668895228241357605788091404813406835738502768563301611189818037644297664099189076919120661454489594838916399959551559052121748300692908042119575191646917277808819614827155714629932781327588765937955244790528564151480835047697406336015591028714308123994372178372192054710678435837303825359744167471679139783331355065248680432593276115280194962814391966133918428035607476165651248798488485482542960259694427607295775427876744954718835650114893486097133924359183159540003805052538317 true .nil (.node 1182728865151628276295917540848697890770448550560924656049970606420299885789199299031739357716629950563355 false (.node 67111938 true .nil (.node 301645123984427077956237488904929379707470677477987373972613150099281072957727546914250721401633441229800241973639578002519581369945095435494171658111990466559404170772417617626097467519980347474304364048325300163639 false (.node 4258094962657786520868385656636777565703721787109805021970495399736729632798271060025084351831069756547339804682818986088451448803400264135199069594150956505261681324738907912451449657165647927023564137494933055501587708838241996464547864082091030121184398190382603733326078777662577112999955398554940648043669699468198806649613383650478702871847130202 true .nil (.node 15177194498 true (.node 68786588675 true .nil .nil) .nil)) .nil)) .nil)) (.node 19513662513808122746264069363491145803273227 true (.node 1025 false (.node 37783544111994295563270 true (.node 42312747132841149731114050614945431909753849164970802306894729363258981327953331644338060523758610983702316105027925028375584 true .nil .nil) (.node 44548886493306116640132718407260531326571681061094754394500944715030054573970923397391081808633894550850555653314815678150257584616773045966525135895202864854024216804965270212380365127577103948471843982785744477774536458167257334833969430662037443021963650975191776404492665189465102015713440254754214810941070991464086170956685862691548027253162875196060945586908711404879712111119204269770408645502570907819752805332780374308194933370569428488018939775762983716916844134594291097271081006380853957214967938979228168979579611660731247298569621622423507712094741153503976257114422166124134445280341966336525969764314741375808485377956944462932908902465540468716356866421412637122160418248873534923548593597349347936881982459169296472679587372526355899675841 true .nil (.node 131141015195070858774674328464201404701368330450721824532268034959577558165488673919565201289973667100678154238345987193735353041312214628987581795497809651568492529624446111230554243137499903803265584188061706561491863509479283233762815625528902522077645429113187883668302939174076171751444595397784966946951609774038883854580463938810731470506619630765323491353146129443374203196436781510040685706130801564440873399186008753583279014810575146052754354514669618856026250995143154616361268318007500994648619098786977293621461905758573807307004164219829302839260554472175609754680811975590435650496078211125175541690381317966895568018964601925003819909808802929579485368935107380008412836840400156239511816448538875302830677130602935228785583673728434412569157120684362991893321500079304 true .nil (.node 69709638500845849982228793067316263827263145053414654302313897088216717066818756052675287397987203963584979031893434820574757112868974563313444156232218076949918307590499178725262656492023962696133727306447881665006320332764426942461292822614115223783510972253300340563580493250234937217526892994756234559896402332375788940443537504323860263357106812547603468498507081464701002705950648898479875934196896680374229376570576408233138501531075840088433674078827965635872629160168570041270767067257146472596958359728595261932835824230742763870645322286011412695229456701309237825868613279009114242929741359604749322317157705683529218913908996910025767049436969622162623735822702761729553673038111354965190254861894048923129817006288890636636125958789029012705725556903017638490163161560885143714729883008732467471640223270241697120604996166058799938867847895887781607936298283623430957206090454027349609217742986769549425954955223119675135080906340866270463413243953364865514118253439649926881599510913185583922135039476160790718069525063401617141713904721318960746017768130680812768766045391680029840852707651959072994200239490651175988914689973218013940503938084551452361734079076206724986103915001057653034292 true .nil .nil)))) (.node 17550998978242928930692210932585025276416167631870740442496090099368483340335191131530565563450393 false (.node 67111938 true .nil (.node 301645123984427077956237488904929379707470677477987373972613150099281072957727546914250721401633441229800241973639578002519581369945095435494171658111990466559404170772417617626097467519980347474304364048324562287671 false (.node 7706261937310599664513993509986207118103095091413913652476961251144104424700429609758094330981908843525970273579149781479041483603321997016192021257676246687006253760506200221223034556679155341180195491515513153122833848793306342490986060765084425862629347549971876681314931932289642952771081396455725716599990409323657086769143822021561431 true .nil (.node 18197550082 true (.node 68786588675 true .nil .nil) .nil)) .nil)) .nil)) .nil)) (.node 413952236720576925099731487108784927301496811527572670731789993777006355975325477846475151952685903043372385243741922803983713785607764732321608325016784510914049550763579985170785697629363719064577165788309316432870772908149508533665831692954696729392958154988255576165567150490844868736990673826902527167065872479304061420399653929618518 true .nil (.node 461510785015171395295423596146577017529721184497140629385432873833446555100458767985248561324973009958740349646265600665952123033277863429819342254510652264214651206032969261637542606817835485438712950865396290724488212700039304751495928935889134364725139898891037585018320597707683878502441685320746362401947978962018977941809367806124635474437409243707778468376174606743776436600902662487396300498986542288889576998127409990765 false (.node 487467804918993269078323767824100094233517806262439153188459389344210713971384029985477813239971917380058459694806719729050769643442351967209684934181494593798525008939 false (.node 501069685400623065299686055902691468145385353538473120279326023036733069171376922276068017927362815347956688038709107846540150966446528204670264473503501145194613343901372255988060591056479080223626376598999861846569992616599622207754696985218927790617791554 true .nil (.node 199109562717187 true .nil .nil)) (.node 17022960642 true (.node 1025 false (.node 67111938 true .nil (.node 4413140138956527391630534084846878635345823699978979054115723278406164627579524443325822801205167976132682080820661278 true .nil .nil)) .nil) .nil)) (.node 11945137571182958739172921072989630485071473172074424423492652350134483972391293837960372304862985016931479459725205059145510101351212439904541507153450583033826006980408459648794929758263751318370327291973785827461246173533879545373819737223522714396127181414845046318846791380568931436780886739344967990550175965306249924704577914405866255844179855176420720875128392381972201182233982352395141456162541436948626013849692173167305579728923282368308348778702122143945324468012011574677204707599984404834392500503953736922245 true .nil .nil)))))) (.node 190977458973212663367297234591587902692435893341197 false (.node 7055939278280423989645005986182758693929580762556526427589469706126354 false (.node 67111938 true .nil (.node 824742774787 false (.node 539665442882975662054580883371685047641997974038491111532147489681254976141153318293511985234591688076873235716899953958646250223439201600150017993317015308860520876761466184672584723756313270053938 true .nil (.node 1561730215524100758674156160969001523227779914518151036611657592555288748032039145455455535853766740011380070085858764303268701188686053363209844965297299022404907656628521953425715147792593257541582662617043926611106344219705 true .nil .nil)) .nil)) (.node 31271430929411 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 381975332059730157871956646575114872859541748248727083862403208735969445600505911375299607 false (.node 67111938 true .nil (.node 824742774787 false (.node 539665442882975662054580883371685047641997974038491111532147489681254976141153318293511985234591688076873235716899953958646250223439201600150017993317015308860520876761466184672584723756313270053938 true .nil (.node 1561730215524100758674156160969001523227779914518151036611657592555288748032039145455455535853766740011380070085858764303268701188686053363209844965297299022404907656628521953425715147792593257541582662617043926611106344219705 true .nil .nil)) .nil)) (.node 11265 true (.node 12555736153409275745908594181379725358212216911434749398031 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 22838751016769084885325977049976740521819063308 true (.node 309522793365457063020344327 true (.node 42312747132841149731099912226008037615062957146541708542316930124366607588636413543663104445493689349714381244633025695714336 true .nil .nil) (.node 42151984298103979191870145083474953 false (.node 1122581694080727394086196443474770138771117398928397 false (.node 79362196390003866039585596081642553980691384268394580867385901481430621185687129110467984131279518204658152639517 true .nil (.node 29507085314 true .nil .nil)) (.node 19513662513808122746264069363491144899343371 true (.node 309522793365457063020344327 true (.node 42312747132841149731106491476440581820543217797273883807456068807395578861788103499269452405310003451198476030876922465487904 true .nil .nil) (.node 1170268464990193587360857641637243130272914445145013119769541785941657915924212523556050762089671621086235 true .nil .nil)) .nil)) .nil)) (.node 83536279477333613723208063474884667838963734405232018164282277058574869833778155142462746759576821821305084521683476651157768637473 true .nil .nil)) .nil) (.node 133034257044434841310250525967286987209124671834807746355495630157534161842290957574265523883089643160917874288065776670 true .nil .nil)) (.node 42309172981674785881228123322373129 false (.node 1564113507735830467837927027990168738057415176554021902 false (.node 67111938 true .nil (.node 1143369648627888968787253931053503256902153702696996095313192541744339973839066187069316801663798018214015571181246033600421877057155420392484 true .nil .nil)) (.node 140826670644227 true (.node 68786588675 true .nil .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 2561222274040799835382262193826697119955520280935568387777551 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502847893772835788501066244812894965881190812736677088274 true (.node 309522793365457063020344327 true (.node 842601189939026222370728580026100015418067188975532077938450478097 true (.node 309522793365457063020344327 true (.node 12555736153409275745908594181379725358212216911434749398031 true (.node 309522793365457063020344327 true (.node 187095048329372342614956984564734203256481184564237 true (.node 309522793365457063020344327 true (.node 1532682635914218230701570428870731786387735885712983054 false (.node 41415954425076973791030554503422450224348946268575583475636475787217938 false (.node 17571883055566145412221390723632302517999251364059339618724647231262947028595120284805932825869337 true .nil (.node 167768833330179 true .nil .nil)) (.node 48313488277890559767012453300038046659161397491929107996252936047954962 true .nil .nil)) .nil) (.node 42151984298103979191870145083474953 false (.node 1122581694080727394086196443474770138771117397695501 false (.node 79362196390003866039585596081642553980691384268394580867385901481430621185687129110467984131279518204658152639517 true .nil (.node 17224313858 true (.node 68786588675 true .nil .nil) .nil)) (.node 19513662513808122746264069363491144898110475 true (.node 309522793365457063020344327 true (.node 42312747132841149731106491476440581820543217797273883807456068807395578861788103499269452405310003451198476030876922465487904 true .nil .nil) (.node 1170268464990193587360857641637243130272914445145013119769541785941657915924212523556050762089671621086235 true .nil (.node 1157030198008812548 true .nil .nil))) .nil)) .nil)) .nil) (.node 42309172981674785881228123321676809 false (.node 104965880671206794793191818963316427179346699274899843601927184 true .nil (.node 84193482304515 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 5691875995095523564099443678668717956208422186482938353255663949607328644258073621 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) (.node 2839660817946692498748905588308533867965451 false (.node 7044986697102859184214341393709747159036533557759253116392854398176274 true .nil (.node 60825453931523 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 381975332059730157871945693993937308054111083656254072327510161531172172289309296067349527 true .nil (.node 11265 true (.node 187095048329372342614956984564734203256481184564237 true (.node 1025 false (.node 37783544111994295563270 true (.node 647749463278223735955391500998205468478913884797718637668113416463619786355427700302062358304294853723482028934958110 true .nil .nil) (.node 28279665476891621527403568291842800318649587152198028929335346882744376478880767558428260139514218941466 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) (.node 190977458973212663367297234591587902692435893492749 false (.node 473516069418379127383424115005924632335737860971422224341507570340552316554260 true .nil (.node 45292553362435 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 25633930610551271041327668008905449787108278285546064044038611648225785432959749537681032809024537 true .nil (.node 11265 true (.node 12555736153409275745908594181379725358212216911434749398031 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 22838751016769084885325977049976740521819063308 true (.node 309522793365457063020344327 true .nil .nil) (.node 83536279477333613723208063474884667838963734405232018164282277058574869833778155142462746759576821821305084521683476651157768637473 true .nil .nil)) .nil) (.node 133034257044434841310250525967286987209124671834807746355495630157534161842290957574265523883089643160917874288065776670 true .nil .nil)) (.node 17404984239459274914963463035581810619284394142508707130043425841346019563483920389692727761046553 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 721806901091677575034889200164462351361289656717403451724084821166863222333645296987841336130584 true .nil (.node 2071183185484642665422942249488179091396584289737613669288286683388478798783382949384243753809424064179658104131217298306079 true .nil .nil))) .nil) (.node 944873185115933646741749375752526834650631155159236948986773780341002029796440882197 true .nil (.node 2555458613419435231930011575636740123097961761966296946936335462871082286440297420704302257579440942486701224988 true .nil (.node 1055119236129869951748312392360268821807518017089261930599416349132841177612431762266853207899565008609077541178199825144478664526532113385477609978440902521418081273517179948 false (.node 64415049285208664982366490525865333767734470352043312585350571263508948590325603602316480152020293793887617088287491853643095131002926140153022037894166755457589543691483180267002417616286631877647291339595381441053648734387519248456111039386635900643563809052460405296587610172442095665669353398049847356083954867210095036932035990018238017850732406906757880959497333718314308457851087790815146415845450060967491790191719137810554125994656669372296379740547891937153347170780975930597879622875492033318592665874808742683000549388971042547839617510224339085737563151546504523664807346779654076083588547588116263034912664653887153459747014854779529207629393149606071047252141382561036387581002848836431766758312445559868031106374702620033304100658377135225516709875633831410071866484308306495180483292541820156599199772019408336760516808847944654821707406606577800737635798393223496605233602202321841433539306950100420524026816993357306314901313230443271159596189435863868107506633307742905912001112374297250942720759628685736567877303544303138381136508511795613249972195021875915054359132921096584191542554 false (.node 67111938 true .nil (.node 221613836997989084635401132874481881537383753199469946618129934310322026451221340719701727839216128269509804547487482145189345849114494662582572614310638999880744656587298403373 true .nil .nil)) (.node 71849877713949116721904786229376016470876170922755520520728876219127695716297089056570276645671468258457232665685856551363918860584879443420178895472660535820852893195011769951465743373144386841883589661480215075161438810996522050673520771047917732554686527985178517704543008262271611260739676443946806476608988002942625808530881184638123790493856662594491228508859061715729243046042170062454167590389077983565304157529253114843440370127873600386016112601871206721185747159663246056658990712557801702663943342445384874498192029543597909739965332826804380865612742641995094027826313902011089513591434844311590590554254598442696817680491189864912400129317245045972866743525032180864842400831602679214915740468965318436626110932649078928746693091183384297132481114282552582655408661111616565154723199780995180718329063220500863829388418073544267527161427271285048470049444241824709725778495969738894851365729483729474056982764302703580527397453562626664209351127384603306490011549342349641353515488995884234273790997793456554269996318449860138803565513816927870530558067651340018431828691395320019611201933914375235318214236008146256583252077374173959141650911767701042994500964824016766520790927010162536684347883981268285371335018622330552314805905184295622420343542025630788969500366880674982331524777916905041985178464740161461458830246942824320409932393405212268321052784371258317638823833865218814427263728108123819788471660 true .nil .nil)) .nil)))) .nil) .nil)) .nil)
def atlas42Trie_6 : WordTrie := (.node 10143371272461672851443239880712 false (.node 2561222274040799835382262193826697119955520280935568387777551 false (.node 1025 false (.node 172124356644735765603796068989434004145205650389324041542252925930660442241874919095400238870733891915617180519753581598 false (.node 1122581694080727394086196443474770138771117413428237 false (.node 1025 false (.node 266644241808570947599511109548485014026087322895092593186414486179612136465021701227305628278168947613722512225910982832502623174835293543402643895011086465456975161200593420652619771708946750191283361100775921467655460841656621848914070093445179467727043561566068711501393689534995322339164260840025101760526076683942587080060004565243549651683225292738102120328249663383206303384690211796194016119131986864844091223111990494095442099665604877012370940657516699379718849721947519472005078205887416792446250325616022399675551897250459558004096549444028819342704946422092675970717628986395696082811140663410718639964639327610365536798931191407344434631268977709274986788950901672545025798348690882217384654524189039016537875558305885823468017838254154329739200439781778055669888694417424305087447635478533676924855057539586546244587137381012221524005640432066874497571319632600880821941454755234072463401402953049137517596975303195461057618988193239219179837833770848953375815632989058360699867622806098492981902170406597200304271468247288780911679637089550704484246380987014871179219835455644188126526641046860733176270692553942127890029308906767831931887576097751701094039899584678424077215377147618859103646654502748641741081961802995287469672166949064485257212821370532682948302786101294173706496450977569118933931327934771429768495670376893885861348717084960738167121224013443086287478192073517922091067021731986114968914369051507044202083203736310586103586485088015641636105347479850335128802810655113203157659424352045290641204703365675344554248168093600806289366817678870341833632101795459390331062914958448738263084657020320221030855865332042877522608974674043925112235260663175261601206011919316851536076958674718136 true .nil (.node 1127751361519519892359063101389264811818011189976673660551023930609411645101314725865123172936389686689668491632979736284620881396680684728940703915841046978560330716792572240881635416102385780514790231486781665913754706637114012959453146737470702161146976023440338607647381519446346672377468793295992590935687091122240232793877618259739869629844339267570392106535065202231054443596019753209002154552728525775019452877610786878440765260264702732004469973942731476428347446963843436270390835921603016277795685849392161140959342486780745274443536928630025568859643738143889 true .nil .nil)) (.node 1182728865151628276295917540848697890770448550560924656049970606420299885789199299031739357716629950563355 false (.node 67111938 true .nil (.node 538713395868716722611149180869811057151005507848817268626992940610635278354244449225732134232559548949593970521117 false (.node 7487494952013326764517535608366295400085081631897408051104406051053013758694346594973644162579824575677861826410655159537689340138542115529817590986647374732344654678827528836927255359989716681797280361847957210390778889723360817478085414030458111040 true (.node 68786588675 true .nil .nil) (.node 10982261762 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 56546008661856279049513413796609181007545729512914772541082211178040921107 true .nil .nil) .nil)) .nil) .nil)) .nil)) .nil)) (.node 19513662513808122746264069363491145803035659 true (.node 1025 false (.node 37783544111994295563270 true (.node 42312747132841149731114050614945431909753849164970802306894729363258981327953331644338060523758610983702316105027925028375584 true .nil .nil) (.node 1537322904512912852978434772283850414842276837224707636776048251203558071222890084510150558000729898163658283021666128336639161332550868023812796381927441208809231391674606012275023224388841180437102205042254350150920601464771741094134989194323935278946318957601809772937504813528826955087090000148616980075555709847474156881373146040224460441793004257754048411159479291904972052791321730318122168874957389752214834408846791188372001443858501119075790456874248968907207521275431014929106443867392034056187302133804621274857330898869184605818378885443896686863332492271241881040300985066278313409640640142387886778340319977412290069180316008679945053668628655141093575663834424949458847521222541153586761791194078096422380526100046862182636011622346183762257752494722633075522364030212764350028484112635890325914354144512387490686685082985847641859409020667884227479783953745026365040993987539766517854636338578132609608930031815432008013599431733696566816028554631804925561191899335217944131371343568331287887519167928518082252284882453088323099535871709625984604111966521841465245794783971586657832697457954864744266199116077794936954053089289298510080232399408150967491318706575862739482588832759097223094506122504819369865668757890100067614505545423736357177289864752701022723312583413920473030931595692462693966783126620804378042422022152493926262586796165496223501368586539902612611664453714115972541148016537377168438883522187916632367685871777387384180 true .nil (.node 5942278454728121396210259794776975329450676834978292336173103211838824896378921693817859008564324259523639865852368980786684777872206463450716730545797227263855082149867596884202774543020003583196036757673994195529743199985189398042261201157185148505022824330691900530877790497066080967111646731072120167468656624228575347672700084968146776297455717939012485175811296029901528043441997764861606150794841511463810162330088569993410165056537065084501589385094698517542670066291712343942549911894236633111214013081456826288999794574763899126704491699721627026232320032411165400183302065854722512652092955703812010549831962807527410029796934610448598441033667091235906504087285374928939739263984991294670122766913942199984130184825022389710784130894831724634470106858145431918449441736009317956106242675103341768865399653519384601424070731573771381671583358053340505861656258713246658334633395446807517504014515584948390938648927895068160244311736290609677700864417389421921365563775616999915121909864266958903542055431223418709377501700928584289639169389818634796192785063086829416760404582252907378977750958806190600160500861631355735328386387811283432612684513612316911853508317397986808979245121478837596803267180511748909857263553275253305212810493031555121387516304085583219374250556842985326441702135059125471384869352682946694561413298410604277278089614769122785614448501068462577436306189766391611280452295998206901856526477289068955751877842588052683134528136020526396544050345017361733842472697849397174356879854567417619450369471988685833649560168626527837125418973089399126656093859761046994071853716385970155881368675221734082274355978713769953086831919740159502992090528568142785590299996047388569066160025844927814591945080051315437286027333136678079723062013753234486389799371751539358830988286543305876537561646002016118541235808098682432519641703953496936258509599462665655368026307361113366638202886180875754694061854190 true .nil .nil))) (.node 17550998978242928930692210932585025276416167631870740442496090099368483340335191131530565563450393 false (.node 67111938 true .nil (.node 538713395868716722611149180869811057151005507848817268626992940610635278354244449225732134232559548949593534540829 false (.node 13578339735125918432045761720809508125664088456804203256124347053903915049131011156588655060445627951074055338486471182502472453372813994903303760940126459830742184352821836387089115738167164832532013443799815014538232080248181460379372605 true .nil (.node 13046195202 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) .nil)) .nil)) (.node 554874045907453052983551192057051490615732358530945130350406015302279819018448516898357793118373476966770356858671884756595887642112109980719081150417807396962579705333526702590915960995653065483253646659411495042742337987485246920068156 true .nil (.node 607248865611798150340343906924155363438868624651131778820591803555443564813228193145705354306562014539922513152848972300446237585184568516089956353690447391767453568330136546528943528936203160899432276932054250702504159311433757162954765076503131138625100410244433067243530678024278379810936527791387766193099739520449629062227 false (.node 487467804918993269078323767824100094233517806262439153188459389344210713971384029985477813239971917380058459694806719729050769643442351967209684934181494593798524277803 false (.node 7466520151505217929179758666495851697703977726973192695965260610531763273051037226260721950640720357715438128094510851003827914095618251035664446257106976884523232935389462947667547927148328426832353720054028359749466070780152413364569797891660448832 false (.node 67111938 true .nil (.node 1309539723781047431474341945953302756248324219425805 false (.node 3202767175707940245582144694623280503549383237265832020898451668451622990913915978711459662442281350928445821222042594233266278516565406103048745652609165931075441592808386407872923306468040966077199398678667284661397924635569588587816777076452489721721260111022233259023311360494940642358300188009138173776225324793166547125705073465001837598787940569616018904951518679135522442360188307838487700180071 true .nil (.node 29272169474 true .nil .nil)) .nil)) (.node 139727007996931 true (.node 68786588675 true .nil .nil) .nil)) (.node 12056173570 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339710694460409535361851555839587830221908251103597459746224394812891752383475934561307 false (.node 67111938 true .nil (.node 19513662513808122746264069467087131090478091 true .nil .nil)) (.node 11265 true (.node 56546008661856279049513413796609181007545729512914772541082211178040921107 true .nil .nil) .nil)) .nil)) .nil) .nil)) .nil))) (.node 12836202763330164824159472278468846337472696389117172753423 false (.node 474138123816615360897820052654759319278277875882852685202105322126276326065172 false (.node 67111938 true .nil (.node 824742774787 false (.node 721806901091677575034889200164462351361289656717403451724084821166863222333645296987841336130584 true .nil (.node 2071183185484642665422942249488179091396584289737613669288286683388478798783382949384243753809424064179658104131217298306079 true .nil .nil)) .nil)) (.node 36357511205891 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 25633930610551271041328290063303686020622674223194898730981151663137215893820347289466756818535449 false (.node 67111938 true .nil (.node 824742774787 false (.node 721806901091677575034889200164462351361289656717403451724084821166863222333645296987841336130584 true .nil (.node 2071183185484642665422942249488179091396584289737613669288286683388478798783382949384243753809424064179658104131217298306079 true .nil .nil)) .nil)) (.node 11265 true (.node 842601189939026222370728580026100015418067188975532077938450478097 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 1532682635914218237015334964392526007506022506680372238 true (.node 309522793365457063020344327 true (.node 187095048329372342614956984564734203256481184564237 true (.node 309522793365457063020344327 true .nil .nil) .nil) (.node 17404984239459274914963463035582653117617742600002290474264895204804570724247124782582762248866841 true .nil .nil)) (.node 412117114293106963695739581195155367088180049140208711795535125787729525765291205140076231160902561101282394573264179009812902297323011961195072549 true .nil .nil)) .nil) (.node 619012032450846063099229064745186630777140345194392578501878709290899952637958659119725853386587725012406559345320640398437249219300386 true .nil (.node 253452914197506363576055248796570677313399758994869616562412559361481016078423336591194343245825502308088761414558264043952833075248905054754183636359554139912360225347560884395786316329675750656174055169336256996977127023061070462011 true .nil .nil))) (.node 2839660817946692498748905588308533869689867 false (.node 104978482382042097810124477650370406494088970985401468223226896 false (.node 67111938 true .nil (.node 5149279123543198860132799486202746888003702092087494056017990664708363415791146379370386635828144733606625292945842680469157114578716837700873442127834516520 true .nil .nil)) (.node 201721288758275 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 94955591967179315835690214312802665153678013602658893437285853257568319550522388 false (.node 1025 false (.node 1069497763187970192649879486514727224584091071367977853186359555526140776314099509886245284317553725049858448913791655676922690716668405337709507592836813649090679220769154364995823069397882055319577881953526660568703661846704802930900240833445220118441803662077117909979205962730420400241125100954082605790588020316389711429643071909621775575304384080604803498167629991324265540421960709426326579471927641518072000455660323994358109958653428562990534249024330465141456232999365793554089850995838 false (.node 18471053844486221432754709277423138088739832763545943156711216335319736403191463563052403426326435791054541153014958194103410482867494294548682227310195617497032112830559645876908933786229067319401821171823854226307124973425258640532669652803794374571247380414304402291025564743 false (.node 4237055445845769582123825650424021535033113643583666225852214013395943046244315942847743158002408721448377960590042091171949211630021572651470603720136043249476359792747608955348392656054073477146764616363407154436195644117032576309296434525012134190419132366791574456123768555210081560700929454214030662226117296788284659611566387970103965549347210330 false (.node 67111938 true .nil (.node 833754394640044912719144783516765461937661820276949214352516166427644133405023830476407184943565438182826132655007148635222303941978381098462479307621587972470344541213040897084283139297910544676736766418699693900948573056981110930559633433942063887730255659847588423994265136522589237281332405034399927429753056178314101636802037159707402005559867883078135952072865350507426907083430012487978998081115517874273502026440759751900641071121248708630181047878371623821859197780695820999923021553301143147761371467286230043782777583079736215550942030889868360755961090241464116972820294956155998817123400910831122353453433016281821368625494642540130280240621405041977577260511794458567934919691350858709605232258435987518427450488349892587659611234028172875410123378439739547981644303560 true .nil .nil)) (.node 2247681 true (.node 68786588675 true .nil .nil) .nil)) (.node 12911959042 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339638597210798455856668239760692104431186693524849234757028126681593215856166515510299 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 3724978569850049791714173984533232592508419612637111026702582674786225735934712902256946788081937771233604419394297224274629528095412243963668333583170894901483919274982887994322163402790290549866286394776701205095419554876908122721810125180917867583585423074794862903517874014576474838092307449152777796302206076119563588888016761514264782571801576010167371993831251653434320882403827980458634232550513544438695143411002182186027543226032970614886038538708663819071277345966368300485484434983203999527216203302474224401899739496860592439580215929921417706707986908804726911945166428598544514423733635497353980696010652661110889003209134008020374031808765988659179539182706326926454783484930427730336168400756883443339471655348439454489839238358483458940579127822725879353416258259138587153610 false (.node 156211262455529765950517139958814081626556698429731023466336618830261652218780805869362140845416428998888514095193231543608139399312474829164668776772834894945728710206273559757557149984916978150371038944091074281663143976311391525317679422193343411985572004136390596178776508379311838181902842162467298363647834335570643344263805964448455932500558935855911338859613930591 false (.node 36050948809092962584271018615526900920750186860208675465699226149580291466262805374826133326480933257594680726474307311127730535705091435273070457656309263209243236431415300344534451083234845893216544052835247067679198589357337435063704096728268528665347034985453898460323265678444918676707487049504239934475128337378410218138239666664560188307007945427578790376872654535032464618513451535756750833485004115263830226317614603674477157784079043698 true .nil (.node 3169281 true .nil .nil)) (.node 18063313922 true (.node 68786588675 true .nil .nil) .nil)) (.node 2957640514202997575714995735256502329838610961159270213359097128936078614109239413946792256872261990964273199447154930609726709220411243524441160643027390773012430155312408900141121588949544339419357164688271637933032598178792277181236426092897835162400614651332576119079018514251964267157067546885507976756765849872841586060869144222104096529773665006596293584587634228893202815805002735106518824087817143445363449522039269642805746224772950257662117478760757657926446137655082191238456381656182437758351058435711691971922257084020862288395190751102530700853992177032523224326763074582303489499706044468864919151766898262091646844155237941188015213549276344721301392029707431958060891201271594392896650086368104610969946118113756793229368029326788701048934431716821401637124106317992446331444610406372913266755138836489104495489806183253055767127849353707285160194568936627163483140998385923139150578555756707981086669240855790071527539212557413671040533545366597704271169993694412745273148657363043154904131893066390134130336269643270252025224965720039652175190433447109906 true .nil .nil))) (.node 149010433762102790707602072405306052349898821674768829343609971869553873972804079143912853115283818374221990402441178787016933774294679141082599479832275880369219138862009534810108828971045542448232422211520011895779689241188549941264554529400579600920050206042660729003131891004488 false (.node 7466520151505217929179758666495851697703977726973192695965260610531763273051037226260721950640720357715438128094510851003827914095618251035664446257106976884523232935389462947667547927148328426832353720054028359749466070780152413364569797891660448832 false (.node 67111938 true .nil (.node 1309539723781047431474341945953302756248324218506253 false (.node 47724949951588217103215227941025503032645333368567109419382388419682130082158982436529690957699438198334661442369857344527040101834616155967842722723024575875333571326857602713598658240855350584942093471864868471941320965224051305470120565242357398893255891070101160690535774238332221543167534291880401578191300105946757601584569714441922867280065127754450126066081504212849176561239187536217189 false (.node 67111938 true .nil (.node 36152444018331872392237335262703551940043056089477210641140335980399199848677134565844563096642583142359615380886975996959 true .nil .nil)) (.node 19959424002 true (.node 68786588675 true .nil .nil) .nil)) .nil)) (.node 97526990459907 true (.node 1025 false (.node 67111938 true .nil (.node 1016542056878274539973766812715693346868002136694442887956252008289318581758261521573059960815633601929877374829809422070139088911053923120545096236640577055493358931895359586371144502498012723684302164525804287039680159418485156132613407091329040786032798942821676636624763351993416 true .nil .nil)) .nil) .nil)) .nil)) .nil)) .nil)
def atlas42Trie_7 : WordTrie := (.node 274936629251 false (.node 9224498074217351173 false (.node 1039540040645799304247903004918792 false (.node 41415954425076973791030554503422450224348946887545603118326613235340306 false (.node 261841461890431425157508115822558142513025572360446149389813054073794886895941500137212951 false (.node 147328103899359525277297992663890230966545368616480875682212100728964075635905077888358423653420910715430622814868671894214417213483672948160158278434558631286108879031869857800627679150484529 true .nil (.node 8549219330 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339710694460409535361851555839587830221908251103597459746224394812891752383475934561307 false (.node 67111938 true .nil (.node 19513662513808122746264069467087131089087499 true (.node 309522793365457063020344327 true .nil .nil) .nil)) (.node 11265 true (.node 56546008661856279049513413796609181007545729512914772541082211178040921107 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 102856590568728787384358556736556866906425771139187903962657808 true .nil (.node 2327033429091097057722326366320603431882543057953687829750804892573541597936156466084634633956748916917324969377627820026560736999344946044955408691674052133129257 true .nil .nil)) .nil) (.node 3133039947406712048144704123748275716923022063199382820853377208314800489456564955423255538356952292429937691891450147796162793358548630558274154925094 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 51615617774595 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339782795420795859490662893370356889326992732336549018069201391932712286968130243091483 false (.node 2140166642261579021469987952807919700575629329204076409716617164130099753602690391419096402968 true .nil (.node 163645077433347 true .nil .nil)) (.node 11265 true (.node 17089982466867630711748824730543183051835918924262635760199821367321528886778008429406170652869657 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 1016542056878274539973766812715693346868002136694442887956252008289318581758261521573059960815633601929877374829809422070139088911053923120545096236640577055493358931895359586371144502498012723684302164525804287039680159418485156132613407091329040786032798942821676636624763351993416 true .nil .nil)) (.node 20588608357122250581531963390099029021432739551304893931940462027924649163746092967433765218221606973649230810887958238912458763803184635917530975478547214952070820855554491038516376663573773835147671452254093772692850917739806712121761696435593539989015617 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19513662513808122746264069363491145802318859 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 4332903483518917907849414663 false (.node 28023761533479094897543725102852504961845960702902023664499601991520587216900055049642451078270194004897390512368559789185044510763254681793383605700367875512331919803721145342346051671208722549438948729641022454363810024474872617201873084546992556248483519818299709905706216217365658658900583499 false (.node 147275873918758473078668944110330762700514999528628049073867944588543607357630230961270528537669847971705049092403819626010726878112201535409958018819207078733760686996779157283801247673814065 false (.node 4413739667628605632007935122874100185316948107399842119097338173698357890650350978574825119310385017341022744008002743272539822538075077721306664191548963787439943789996493946473511745811217268132892389328404487014526806588207756695700024176621450135663594408993510308621673193368071550257198646712429180515306404538601845131682254112675723945698191283338186292612471942014446929888938035680873792583041274820381864393249269081545703668627303810240332726963545136112309639439256946552067518640758937664300121002282331127144885460378779888112555164147065098262623075749297616262574225166683578303921520189568833508478028959 true .nil (.node 18499578882 true (.node 68786588675 true .nil .nil) .nil)) (.node 106599521876995 true (.node 68786588675 true .nil .nil) .nil)) (.node 11689742184439296765607158786017872612546151627138888107198734626891345799717780777640671445093618731796460941150082525734175487034995017899678314670841089148233934925705196125293133648213191650623262684708408026882154800519373315384074441493739773760419085498244406072612299899175607124310504583607881079829628084529228670124043695869699440983989533752176285719702313292671511830566054679553498587673086629021981605216237066826364078929092929231918254439152823010766048610826656700555740966161249407 false (.node 83157008359604523870249983511126033103865881695938338514064385641688861001523989414968483030672662498466215216072796203795772960126795424336818171300395629364016479368575975431623560254550917541374585714476216390777631829237590752783073634746257011214074970545125519808607526421161192428553291 true .nil (.node 148799421975555 true .nil .nil)) .nil)) .nil)) (.node 15982093484862934789427753108892440813149852788865538587196160905592150114839418579501126107965547891792162383512999138667688824336692007339522944691664178508466569879454020249174195331345059157328921754754149381857835323575280943146323462543563754263835515223564875812444399575850174614646794095840421704910153925632406579944262845360468660211581809169229470025797740386728506265992061331148190353875286141226123637055666797875466877497183514466552330051865824868914794394498889823050876 false (.node 275240150756928644072334606609093220364150893144994127105343585242625123309961908505147746597624358401515203014239045889726437372974966385195884515497023127928854716279501406504346933755711724153188186464069101606415584287446591268658260621876687742331609493667657714757 false (.node 4237542732837970571368574174384916193072166020701304994419579502078139113580079038349120700734928195677764652710251491088160462870480012472966128749483388256307560827031707110786146558216205027149631671061295266149949392603544111294468927208909152313397575661920206676646454051633451319847402962390897718966877379368139855282759388638824689270987426906 true .nil (.node 181377252957187 true .nil .nil)) (.node 15663797250 true (.node 1025 false (.node 67111938 true .nil (.node 65760912581630459303118796348698647564974968037672717071908578389595377552443793445110253547989379851409689628 true .nil .nil)) .nil) .nil)) (.node 55625101708823198765723772201247091156196236091309066695247151561393998880479509068431455559919196731787097036008971026221455254878132942224685106160633237688775812434351283508607844132558878793106236163792269721938836656299824320581182616442785958175654230266130759958229796574228669248860566008612371763547118175140053914485712238669719321781647922098244812214216488357521262776899253529273812755046176366641585725935709980056812994717546156576436575341239962727430920929332309437284531780240573295025573398389966030767640090003895298480592829583822398510181546267351328282454017923014604438286422097475739795190597860217197720854280296221122881582900417237427785058623816644030271480327022456172349691322690606930376078728954423538071012218195688830041902603866338298416800643282120 false (.node 4640942009348307017833590690537842324370888764307212076059553356302013207841392801921992284414774100940784280226483311266024028939696662777480419187981565303297238875756386289331189849879973412264810974093033138265745393296928085423165204182396803486432655594682804389078639279969111180224091798557497696353827408621106747353322159712130534540326745143854415798770552809376148525482972533083868027483645517931605297059548908109005375849852102581603042896655945410214065143572703006656572597393933250591585227334001872529118051399487330079345503321864654956235836533092013679962357062370411008624073311364600363777987959174949135098460034617707485215383531585021389623900680084153538944392151396697504596681465001200775222082675099347964145216328923174734407740619864632441883765869845994826563940519117 true .nil (.node 21805179906 true .nil .nil)) .nil))) .nil)) (.node 1146586726671530677278538950745591621792720925714003743450001698601722854589224704582820599266576107429414148834946698971167 false (.node 9998198185417563166136940191425754768174658240253045568596055785766015264120157249313590491210952398153518116718178602948073071196507305967140017524511571837492416053101269623339785645457537320846156764196277580799031 false (.node 147275873918758473078668944110330762700514999528628049073867944588543607357630230961270528537669847971705049092403819626010726878112201535409958018819207078733760686996779157283801247673476145 false (.node 275240150756928644072334606609093220364150893144994127105343585242625123309961908505147746597624358401515203014239045889726437372974966385195884515497023127928854716279501406504346933755711724153188186464069101606415584287446591268658260621876687742331609493667657692229 false (.node 4237542732837970571368574174384916193072166020701304994419579502078139113580079038349120700734928195677764652710251491088160462870480012472966128749483388256307560827031707110786146558216205027149631671061295266149949392603544111294468927208909152313397575661920206676646454051633451319847402962390897718966877379368139855282759388638824689270987426906 true .nil (.node 180277590303747 true .nil .nil)) (.node 15428893698 true (.node 1025 false (.node 67111938 true .nil (.node 65760912581630459303118796348698647564974968037672717071908578389595377552443793445110253547989379851409689628 true .nil .nil)) .nil) .nil)) (.node 89554323031043 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 3648110598102838840119079417911824244540743885843396256544326146054098241152177371267317193410408694687434599852593585386914278681892921179047638237184011375346750456124652926243564066828997218033989548630740114595464170133114455448280358350883487917009565863923895469380780713098201978333085167976568705896894685355365557770223289992169541156435749750948750526781021807875917179586160143878541814699537327346767696985195 false (.node 1239135985964604077789932243691772715804962541102444209367996240283382847927868208512194201807270385302099812270295563396748497488003901009810241629189187725842244615682601562613599900224073492607095624722185975175762650806271892082438970129881158638210221686141573187837116813974535241 false (.node 4640942009348307017833590690537842324370888764307212076059553356302013207841392801921992284414774100940784280226483311266024028939696662777480419187981565303297238875756386289331189849879973412264810974093033138265745393296928085423165204182396803486432655594682804389078639279969111180224091798557497696353827408621106747353322159712130534540326745143854415753855043956247220506760351325598725173352332630323634432450458032193217918804155398837960642827183812439558905730012794564429398260817848959042950802289510296639185903867243360537041702341060584602785579697710871354622746267530755985181048090892168727907904483076477617120952609730852896956697194810015196718363790939673738723941954974171324082024396763722193592726699641477804207032332018725009644108575018101575581252727728704737904932424909 true .nil (.node 21570276354 true .nil .nil)) (.node 123919212753923 true (.node 68786588675 true .nil .nil) .nil)) (.node 176334526119495029045888011866933693314582159830779713264150351500518607753500895864499567163338482906894011715791405486809546075238623264681700015480932182561205508974552697357694800183715998293013947470726190482630867440516133019276510818331639859505113600420366328230930827697484723947210010307656000603651664051486465023661890055742834696168949816648779934366097626653600941960305882328373868288245532545505116308174826977503558544978593460518241676848012959549480515978113120078155155427511675558119694063346524987194937333790402667645667451591568010372126816042374478052659725751804920789077962687560557324635032734 true .nil (.node 74062571501460843050103872441266026344929234203770467416120095863123383894877998503900990140914010759523775116834012167835980381572449690644418045826205515385161673184106106677066353561148389101051058566520058235266243598543017255141794664957421027953219257715646262927700240252224721663527581681587747506096968155379544583099136601672671943567717949306773392644357652097014974900132023199631473652217017683775973998399474918198938506918915307202299177793012501867819647742607784276745351723388611148173286980377500973118857669890727094854129400765789131607178230928 true (.node 309522793365457063020344327 true .nil .nil) .nil)))) .nil)) (.node 13979791382691905691410438 false (.node 27972409418755 false (.node 77531895053492391758854 false (.node 17571883055566145412221390723632302517999251364059339618724647231262947028595120284646479997213721 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339710694460409535361851555839587830221908251103597459746224394812891752383475934561307 false (.node 67111938 true .nil (.node 19513662513808122746264069467087131088075787 true (.node 309522793365457063020344327 true .nil (.node 1247115936465140740 true .nil .nil)) .nil)) (.node 11265 true (.node 56546008661856279049513413796609181007545729512914772541082211178040921107 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 102856590568728787384358556736556866906425771139187903962657808 true (.node 309522793365457063020344327 true (.node 12555736153409275745908594181379725358212216911434749398031 true .nil .nil) .nil) (.node 2327033429091097057722326366320603431882543057953687829750804892573541597936156466084634633956748916917324969377627820026560736999344946044955408691674052133129257 true .nil (.node 539665442882975662054580883371685047641997974038491111532147489681254976141153318293511985234591688076873235716899953958646250223439201600150017993317015308860520876761466184672584723756313270053938 true .nil (.node 1561730215524100758674156160969001523227779914518151036611657592555288748032039145455455535853766740011380070085858764303268701188686053363209844965297299022404907656628521953425715147792593257541582662617043926611106344219705 true .nil .nil)))) .nil) (.node 3133039947406712048144704123748275716923022063199382820853377208314800489456564955423255538356952292429937691891450147796162793358548630558274154925094 true .nil (.node 639540461641643591413838468618641051463540159195650382273052006472662518047703337131594425536026163458205363384737883271923362393713356254864502822552597015985345922541321301563680517167 true .nil (.node 1804351196283524695966826211480226622266003616688826945767777488274306807652060429269724671433872462738473463812336144416915562512400947770566856718482422193667336586359770996546926313203215807533322818474800591926 true .nil .nil)))) (.node 353818863547874132923793082962653811676069184509041586576529127705085930534889108128565532921134624660476975540012201119701797921 true .nil .nil)) .nil) .nil)) .nil)) .nil) (.node 37594679936003 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339782795420795859490662893370356889326992732336549018069201391932712286968130242393115 false (.node 31890968118035480699986039888976807900900085705579465772459166707547005319635426870294 false (.node 67111938 true .nil (.node 87881723225819877856360933140475545019894565126371838512143 true .nil .nil)) (.node 107286817319939 true (.node 1025 false (.node 67111938 true .nil (.node 4413140138956527391630534084846878635345823699978979054115723278406164627579524443325822801205167976132682080820661278 true .nil .nil)) .nil) .nil)) (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 31958759937027 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814769400842 true (.node 309522793365457063020344327 true .nil (.node 624402702203180036 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502847893772835788501066244812894965881190812736677088274 true (.node 309522793365457063020344327 true (.node 842601189939026222370728580026100015418067188975532077938450478097 true (.node 309522793365457063020344327 true (.node 12555736153409275745908594181379725358212216911434749398031 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil) .nil) (.node 353818863547874132923793082962653811676069183518735764563022706787157106939306227984682359107446314022346040106703571356890434593 true .nil .nil)) (.node 721806901091677575034889200164462351361289656717403451724084821166863222333645296987841336130584 true .nil (.node 2071183185484642665422942249488179091396584289737613669288286683388478798783382949384243753809424064179658104131217298306079 true .nil .nil))) .nil) (.node 944873185115933646741749375752526834650631155159236948986773780341002029796440882197 true .nil (.node 2555458613419435231930011575636740123097961761966296946936335462871082286440297420704302257579440942486701224988 true .nil .nil))) (.node 12836202763330164824159472278468846337472696389117174172687 false (.node 474138123816615360897820052654759319278277875882852685202105322126276326065172 false (.node 67111938 true .nil (.node 824742774787 false (.node 721806901091677575034889200164462351361289656717403451724084821166863222333645296987841336130584 true .nil (.node 2071183185484642665422942249488179091396584289737613669288286683388478798783382949384243753809424064179658104131217298306079 true .nil .nil)) .nil)) (.node 152648199287811 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 126579406800474245102705837063 false (.node 67111938 true .nil (.node 824742774787 false (.node 1501062975284804666818216243670024 true .nil (.node 4218667567309407726594878954374085876182207947967477422502927 true .nil (.node 74317039186262954612457971349063583890966625816482195499986421094538528018756283615922261601757410845499492049881964448821197872099819541406756 true .nil (.node 213251395542421463926545435490186636416933584933138094316026188575941662626635134623895806734628165900496866599770866802684237982923414129672201057532851018294339831870507 true .nil (.node 56443974413111279996489510214136677461001815203246487741346504793061812920669294982260427586665132491125522945412804946184954907973426209317615330620898296731258714611943297657940555084320707323784600418377524913881334071959392681305494396472382 true .nil (.node 12888469461365811481725410610851233985689786003457537990882711033871319038752062205775108440154960958892921198906981062929211764164735379532395583863494210361353447080008070055588789034551105291760944685011397239342061995501763642 true .nil (.node 164580837841742979074741444308116654888532919128176592317935868005665509534353648623736768379236364598382875758615501935284592179358977357151209120178086917721723367032335883067151516569371170061358981136724720736916861820534589147445516862292883142506177243272714572018757 true .nil (.node 38069366042251676516833431842262283137047813036344777274262175865403886478770846693329339162954802979390081938497487289471660742203314163299224578003095463482685474769492687952424122112469746230011463941093185682372743409517405000560158314126491029667329089 true .nil (.node 652565739397219099018853317502498462065911485799245129858131482931852166488851465105161877187750284464539973111265468790362797896959817423081635720048638628437234727527806644776192904662760093031805568511293255503787665214425993326078375030075668520414543445652539602805904276982030822244407295766518665819683765831647654136481895871263830 true .nil (.node 5556237077952163191004793875865890898855916799013513124410549013903046821165189426908646085679280302336202394033970587126411240071910350650748076051734829801290970439214076014530888493881303094763824733783371421804888752697633422637709728622587672993536368654698197423291530001811940979648737381154878852851393618806378935062216193918877870550243981766068118445843583197976931391435404260762706502400052688814297229975486039075613806 true .nil (.node 1924259263338794778212527286781391520623026171958218583899171621813005976908000715076495754524275564089541023124492237956104270482987334380119439662262933448972482680139923284903641964829926662346050398349762314753340092962369869904654834519187411935766789543916382869298025728635707377354145033946313085116768936023719164826554038704597542096568978108922560035959901 true .nil .nil))))))))))) (.node 4332903483518917907849414663 false (.node 247726157905439748 true .nil (.node 644003783946932395213670937439228222496584715 true .nil (.node 7345515928349994601641647612381134323947619178164322070949706995011292306316073695751831340150091873333824303283706384758294123173791009374823091727046969723287343553616956886061 true .nil .nil))) .nil))) .nil)) .nil)) .nil)
def atlas42Trie_8 : WordTrie := (.node 5576377330393421856934115460477764279206923 false (.node 11419375508384542399950108720167148216112908300 false (.node 880366802810139694085986910569564499706057513696791755407165271545071341006397996053 false (.node 2913043882536029917606882417020458635030016001158831869382445426610397643791211474892235492968838924602561529173200300490661957645346 false (.node 9883516593295109418684055471323788149085133833326763851883529847352108904232606531868493166842604704433829987655451364362484732604376309580418056930647608434581238152213420904193227333133831048574003 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339638597210798455856668239760692104431186693524849234757028126681593215856166515510299 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) (.node 75121303215107 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 119760165075853349704515841641003490292664539341972052414774881337192936167628688003712109556208759123386701099421408458489045169459033245424393614939264157151574484437161446385892274486118599373738939299534416019789416288931722629327324724794974332833326982180253391420521062288001745012395083 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 47766773349379 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339710694460409535361851555839587830221908251103597459746224394812891752383475934561307 false (.node 67111938 true .nil (.node 19513662513808122746264069467087131088399371 true (.node 309522793365457063020344327 true .nil .nil) .nil)) (.node 11265 true (.node 56546008661856279049513413796609181007545729512914772541082211178040921107 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 102856590568728787384358556736556866906425771139187903962657808 true (.node 309522793365457063020344327 true .nil .nil) (.node 2327033429091097057722326366320603431882543057953687829750804892573541597936156466084634633956748916917324969377627820026560736999344946044955408691674052133129257 true .nil (.node 539665442882975662054580883371685047641997974038491111532147489681254976141153318293511985234591688076873235716899953958646250223439201600150017993317015308860520876761466184672584723756313270053938 true .nil .nil))) .nil) (.node 3133039947406712048144704123748275716923022063199382820853377208314800489456564955423255538356952292429937691891450147796162793358548630558274154925094 true .nil (.node 639540461641643591413838468618641051463540159195650382273052006472662518047703337131594425536026163458205363384737883271923362393713356254864502822552597015985345922541321301563680517167 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 10493339187398203904000364709839101417213089999060676460793162309366559152925859958414272988694465891091695619966905155169199136 true .nil (.node 28179967940271313079364095428632417296932862612054561434869341197849927255120073189766254958690064913542504807984589205863201980039690009463654291731395623 true .nil (.node 573682204353622130875528739281818700879102621717596587313010059105378220502815262812591941406493130935360951932250292669885846627101940669502240304917954754746808279177353221888602303535 false (.node 474138123816615360897820052654759319278277875882852685202105322126276326065172 false (.node 67111938 true .nil (.node 6881405762081427456251959881027804602398561154171020783156945250033452852457742393172886337983556681677851 true .nil (.node 6006855088151705642348058302125294514407204321670628410916017453841856316192355640889756556181896067383212179051784430302131879825239537307741502528092900392 false (.node 83157008359604523870249983511126033103865881695938338514064385641688861001523989414968483030672662498466215216072796203795772960126795424336818171300395629364016479368575975431623560254550917541374585714476216390777631829237590752783073634746257011214074970545125519808607526421106758498395211 true (.node 68786588675 true .nil .nil) (.node 103163044656131 true (.node 68786588675 true .nil .nil) .nil)) .nil))) (.node 63712024335363 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 25633930610551271041328290063303686020622674223194898730981151663137215893820347289466756818535449 false (.node 67111938 true .nil (.node 6881405762081427456251959881027804602398561154171020783156945250033452852457742393172886337983556681677851 true .nil (.node 733258677752893755169440710708654115528223183797684132191896661845929726097699663194550360862047859787989767950657279089615707986479435706511413885287463 true (.node 309522793365457063020344327 true .nil .nil) .nil))) (.node 11265 true (.node 842601189939026222370728580026100015418067188975532077938450478097 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 7107456714694693930092533079611517010382067329775998897388949201412973987324962686424337154266400777684706792445918650772271141173633319495028546489921475714436635780385995474457360859909096635611971798099995232863270359666134074 true .nil (.node 19943309498218047277836010294871585739374119725988333073168107415468020729490630097252003738414340603974772046630592534017471836408477163060389552465734971641501183582247013495469723887793427682351940025122284804529718666436253460510800501692847497722999873 true .nil (.node 6045222068161331488218047506329622521967087374869219009201507913895303002874110067878363062786292093537699369890281366746194981880856499460153462439852542140608879800370320246514986859940832899280306164099710133167535625093943849110509152539334981909251172092072516794202213893191 false (.node 7055939278280423989645005986182758693929580762556526427589469706126354 false (.node 67111938 true .nil (.node 3363455525177943334415641370654527828890047609120173829846338014517191975530308264576683555103203207766089022624729874373797093247313301133674864642679180221046484928261368896664623888736764417480405994510966851162314257752850408286064599198824791109789277250 false (.node 10479528693903944729907412176938204187752934576939714048094034251374434351340654008254367740555226652419063138721414187017318569876858033187261797107827720837118458253786217218808047194414957171020927521275224948013884232238065189562375615482617723295206838039319658972582244069959970876175499677140318544048720232211434353541485747266417901679573119417562571356661424355842538593 true .nil (.node 145362944754691 true .nil .nil)) .nil)) (.node 87217508443139 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 25633930610551271041327668008905449787108278285546064044038611648225785432959749537681032809024537 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 77882376381557376164074330181034118645672132110670585265536329228662700225291557860016666641743698694604006259354384417592394465111148523845259216428160334537275234700972302542768809918641040186686951835856536748159434976714528162472933833089748212517214779555585753538429001670848306107794721184417017224179401669109724242 true .nil (.node 223168898591299968679843568258679158407298166798925036449881168096173841153809403185612733019163354999845449257060127455492512655484259783080063978547141158883758853864759964095344048385043772138615064639011795769297079008950396741849474102116910753699842956684571078569441246514706684927535496797262376335805907306029153132731145578832138610833110105 true .nil (.node 1007267333906879924723250073969238557323247761914110352072962617449287279210892244707222762854977658472221152183402247776309226948975070364867972283578061584681162137869449569898556195427776240188465002591348379299059429609954361805454259297150194797415654679809283129729405603786947966099510200163199863036410798569971737068844345042333102914978320418817020341462109 false (.node 7044986697102859184214341393709747159036533557759253116392854398176274 true .nil (.node 121582398166019 true (.node 68786588675 true .nil .nil) .nil)) (.node 13099108745908693712226571864071465415482463363737608772595691484277160079431787510620613800465342562158353000485683883233582439487639196951082825339963605049081167979513639998993376064902042183670990339914963524255172206306843166308934733315804331850202867592150302895482384705161746194227721117131905476106913083386827601075979312274281689107018712109716783329433311862039172579311866236999914934643370314856 true .nil (.node 38151237329870223213172898420990188403500745491295858543517608365967735756675033334559972324852811633857162024469210030324720932490627609520961285142858370447023715343985555712697332476135433163923883894945772111724545355835435595528926310182228198848481588960945976378509506827305333340835409170679095681322610818589634026065394825638594647796190806051249210475349214246151413605067174806224012021351757228160796625035293987242919343215 true .nil (.node 2564369425479541122536892377820725766437102408791042224838762087880256078869646058490246559174135653420771777649651939013265048094133670984195618637046852452825105529807651898466877658649299739239798853408327506306381259711209566457020945909242828543636423022218215610270604971601149361152812637359163038465676023812309919828651441023395300113765619163910703803318436314575280480842764926471881733071953994244456941591317819080652155444546026609 false (.node 104965880671206794793191818963316427179346699274899843601927184 true .nil (.node 171892606004227 true .nil .nil)) (.node 33556391653768133532439912405365643398853343198022779384856780962984983357457878089436904471264753884430026236669903076503206746481617367949580861068273425814550549295804619061110332242480343044205483974231763823810408560661619141889277298526709162554713462553611329931891297880679317916768182151991386869745972819279834272037796675813877622671780040642350230473617910773511095799670111931545233679585744346520978637576574350454487805891161954678525130283889405058623329575322473489319036 true .nil (.node 5448730660151184891110293109467468369724405397234771368319428818407988110768792344564548656577448948522579254193760723225509937125013657841617048032102085536235388191510901985794712802247548459447129436267060211309862208015832310908037267424091153316928 true .nil (.node 98863188106022679127545317475182883710927193405698568502313700890314555722245030471298750459223555361732099005840690109939418099017781847637216319671658326130357285200846661884789195108610267287964985183004818174170820413628396049254138374344003663432817630761150163687217682899585059566143440539069482423811221920927346125638819508717148887032454532480346984611585359689251992281613326211427087749583173779697842827389038741293553440248768951122165172506238971238158458744178962352841986523171908024998723388978307 true .nil (.node 16273483493557306925793412351516006522694468322428940513355479142796424132643832571725987334468580910589513730830038540404950948147004716105815165135890808552033568268346933616607103044590833364718279648349366282998980612021119235492062144348358656212831178234958124794544276911175 true .nil (.node 2397479485643830625646227285436605654580118115895440844125982413571121903356704941198780147414801233673407795402244489942119000641445713596859128764744366014868096190085762492499795030999059937481514759367922594831672251825307608050025977412202524679587847342136453761622512129626236787544178108833710287314490542609344434176013279248379498779698044251533619173693878408020319742400231342851827522610468714117326517090886078843550073147845193093450417335412 true .nil (.node 7136356942169173163740318656525360551555729905619814825093246023931035931147648168305050386485830935828564259101513279507029549780249349696790645471595996816552844354336195730142156855942746576807446508750397214088003621383612023029908259552377085613844669742697474510733909710584246151156537539838722174067337029481598109259602823708950169487869676670434224290407070354140282046412837254850627107676820547365639687232325241194988666653048154060428539684523962137466527101541544899707 true .nil .nil))))))))))))))))))) (.node 247726157905439748 true .nil (.node 644003783946932395213670937439228222496584715 true .nil (.node 109456716900318780565882438605742667972260999354188473089780017659236376081646578997776604172056785812503712970536678482406922857819558121390705582746192457145913509413931 false (.node 67111938 true .nil (.node 159855923313116141537395257074377777862343955468 false (.node 9883516593295109418684055471323788149085133833326763851883529847352108904232606531868493166842604704433829987655451364362484732604376309580418056930647608434581238152213420904193227333119947868468275 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 25633930610551271041328290063303686020622674223194898730981151663137215893820347289466756818535449 false (.node 67111938 true .nil (.node 733258677752893755169440710708654115528223183797684132191896661845929726097699663194550360862047859787989767950657279089615707986479435706511413886006311 true .nil .nil)) (.node 11265 true (.node 842601189939026222370728580026100015418067188975532077938450478097 true .nil .nil) .nil)) .nil)) .nil) (.node 64949125934083 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 119760165075853349704515841641003490292664539341972052414774881337192936167628688003712109556208759123386701099421408458489045169459033245424393614939264157151574484437161446385892274486118599373738939233585376285960429245990793467073706760753685087898640867835206343572426482449975882324905035 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) (.node 10493339187398203904000364709839101417213089999060676460793162309366559152925859958414272988694465891091695619966905155169199136 true .nil (.node 28179967940271313079364095428632417296932862612054561434869341197849927255120073189766254958690064913542504807984589205863201980039690009463654291731395623 true .nil (.node 573682204353622130875528739281818700879102621717596587313010059105378220502815262812591941406493130935360951932250292669885846627101940669502240304917954754746808279177353221888602192943 false (.node 1025 false (.node 11502148446113266239619418738136556585852469126185039858875828530140217585386522606936806373555803100758215483480299316526508131185489529737801263090205736351395238143835349204595320030299047176717709760770869243437434265186937119919058400691175054121999547782388155828090339573115327477944366861235775831674044692456673242264290895243920095664448401958885008132026173485157095766675336999962499870771558956136 true .nil (.node 33162992861164624399485324835789678003393181101067837328559949798801035479653492410152443648575921952349529448770764456657268035736860174228434120327691915832677789559635758213954921035918366021367517076650342913540449690734397723513944446006726548360333340705834337287612297311112957296500864024343001992203592724922441617340248856446161965305737398124523165394881839482788718020592761458236449113860015019515217485461195674036490744943 true .nil .nil)) (.node 474138123816615360897820052654759319278277875882852685202105322126276326065172 false (.node 67111938 true .nil (.node 824742774787 false (.node 721806901091677575034889200164462351361289656717403451724084821166863222333645296987841336130584 true .nil (.node 2071183185484642665422942249488179091396584289737613669288286683388478798783382949384243753809424064179658104131217298306079 true .nil .nil)) (.node 6006855088151705642348058302125294514407204321670628410916017453841856316192355640889756556181896067383212179051784430302131879825239537307741502528092695592 false (.node 83157008359604523870249983511126033103865881695938338514064385641688861001523989414968483030672662498466215216072796203795772960126795424336818171300395629364016479368575975431623560254550917541374585714476216390777631829237590752783073634746257011214074970545125519808607526421086552170007627 true (.node 1025 false (.node 67111938 true .nil (.node 979913958633399893389922325416703277128007013318444717582789270283307169426753373353671584339137137690 true .nil .nil)) .nil) (.node 88454610041859 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil))) .nil)) (.node 7107456714694693930092533079611517010382067329775998897388949201412973987324962686424337154266400777684706792445918650772271141173633319495028546489921475714436635780385995474457360859909096635611971798099995232863270359666134074 true .nil (.node 19943309498218047277836010294871585739374119725988333073168107415468020729490630097252003738414340603974772046630592534017471836408477163060389552465734971641501183582247013495469723887793427682351940025122284804529718666436253460510800501692847497722999873 true .nil (.node 6045222068161331488218047506329622521967087374869219009201507913895303002874110067878363062786292093537699369890281366746194981880856499460153462439852542140608879800370320246514986859940832899280306164099710133167535625093943849110509152539334981909251172092072516794202213735495 false (.node 1025 false (.node 41083637113736233696795977772688759726151981207127266184195534020188618864561237344080167009592829975797177265305816496672077529134605023068008174575669585123143016458174075692206406216468397706616375767170118266556781497842926046450555442471977329643836489123679780400901824699794790155864675142141309404019156594748395990536270977908356461304928722655045534716747064928154083748736645046963619669905094516383553394916157776274027735657953725346187612764710680808228962814572629943227723353687959209149077866777239459223545317177884801758307921219103055030005546847765300914591818573317639607370362377788685905295526433508661079086395881489215388992452397908700500267250663954293303671019361975279293066420 true .nil (.node 119226788195352202289202223823180585877521089786092693582232424200005407931361692712196512627766282486548792287932417357154803838823763914119185803895184210750117328738446829773868265052632700787895866349995977496802549326089181327350424830759418024174137271340856306046088671929996222580470534182306749771789714301050437084314117001858043699732628129934732830531029839571848752314350637371211581637905673236081506922643238385559479790828734112673629406942112072936968620436760088020444174721681049419139957783194520069470043241316509809881579873929871050102533677372117771572298367305702723672360069491529114828366603990658051701031838586316042263925681226606363288149856128103079023722500906219314710641460785510680892832201066951867 true .nil .nil)) (.node 7055939278280423989645005986182758693929580762556526427589469706126354 false (.node 67111938 true .nil (.node 3363455525177943334415641370654527828890047609120173829846338014517191975530308264576683555103203207766089022624729874373797093247313301133674864642679180221046484928261368896664623888736764417480405994510966851162314257752850408286064599198824791109788978242 false (.node 10479528693903944729907412176938204187752934576939714048094034251374434351340654008254367740555226652419063138721414187017318569876858033187261797107827720837118458253786217218808047194414957171020927521275224948013884232238065189562375615482617723295206838039319658972582244069959970876175499677140318544048720232211434353541485747266417901679573119417562571356661396039206411361 true .nil (.node 122819499764739 true (.node 68786588675 true .nil .nil) .nil)) .nil)) .nil)) (.node 77882376381557376164074330181034118645672132110670585265536329228662700225291557860016666641743698694604006259354384417592394465111148523845259216428160334537275234700972302542768809918641040186686951835856536748159434976714528162472933833089748212517214779555585753538429001670848306107794721184417017224179401669109724242 true .nil (.node 223168898591299968679843568258679158407298166798925036449881168096173841153809403185612733019163354999845449257060127455492512655484259783080063978547141158883758853864759964095344048385043772138615064639011795769297079008950396741849474102116910753699842956684571078569441246514706684927535496797262376335805907306029153132731145578832138610833110105 true .nil .nil)))))))))))) .nil)
def atlas42Trie_9 : WordTrie := (.node 5576377330393421856934115460477764279206923 false (.node 1007267333906879924723250073969238557323247761914110352072962617449287279210892244707222762854977658472221152183402247776309226948975070364867972283578061584681162137869449569898556195427776240188465002591348379299059429609954361805454259297150194797415654679809283129729405603786947966099510200163199863036410798569971737068844345042333102914978320418817020341236829 false (.node 1025 false (.node 494726650570307146180535528871781721845018740813637708622373790124309876558117122080229500585714568205314133859619076967535896728703812393656168765219522230503091837675217315508582949667141119222455242630682673895051435380816017574020281154009590611157363767494124176903634895940332203178792666729125942671972295479310078835041842118288476305447431375331042206740063358230247766894615896986547868586245565719645559921805775498029791128737390573830890378249591322324169526778540499156949755728902425678449907044425918484946463765801175117880636493706956243638172010830536888411282980255495240025002605649273642731172810115035963841308282363817053426137453720211769284185209174032267899124973249970490422224699203455998018066093603493590178978961906116381425258910596206096313128261990872267767087137053725072192116723396429655938136517382407752935607140112012373339121966627932028156011324288282988787721989370862269824033768990532935265923309541984339970763890855263427163796972794 true .nil (.node 1454960216008252523430440016168855359896360373368935722900735305791811837664597889200245761463290299908646702925586282946927384476339268461111693116811786699568636943060293716029692553167321764436459172856516961928051087568840552869231058644139381946871894712336640154809086583888084499970974429305897884673259920552143080909841986277814142896473530745713245058420031377995893938154700258136744217767465466245518022128798867274562279376340300941582950635664568356817555168322269195768663748785027878726024873165420931008380651505337116966295312109124524231173508547949244859005645996679917994426947571390300709634705666958738528438163836041470458421070634622887938174355132243968862275074901722302435184175855128717119679031684459440576947402975606445946935490256325697036117307355843178302684422957964486518529944290913526463822215901312439150156511427724723174979665142593538238709397044843375682807481166539202171660628219167796217826026338290706807176058409149696362431830260095259978826984544700974773505 true .nil .nil)) (.node 104978482382042097810124477650370406494088970985401468223226896 false (.node 67111938 true .nil (.node 15428161183879544324158898258422276175761659750144430111069618101592978719909876448108262797346158698101404820996708669849292793892618231036352473760669569192504939408124506721730945550233290348670466713948185622764018299045537721554847417338406759841595373407635318518646907083084501883406605143436730478557024886270934333664063597877679682721455570048975501837405 true .nil .nil)) .nil)) (.node 13099108745908693712226571864071465415482463363737608772595691484277160079431787510620613800465342562158353000485683883233582439487639196951082825339963605049081167979513639998993376064902042183670990339914963524255172206306843166308934733315804331850202867592150302895482384705161746194227721117131905476106913083386827601075979312274281689107018712109716783329433311862039172579311866236999914934643370314856 true .nil (.node 38151237329870223213172898420990188403500745491295858543517608365967735756675033334559972324852811633857162024469210030324720932490627609520961285142858370447023715343985555712697332476135433163923883894945772111724545355835435595528926310182228198848481588960945976378509506827305333340835409170679095681322610818589634026065394825638594647796190806051249210475349214246151413605067174806224012021351757228160796625035293987242919343215 true .nil (.node 2564369425479541122536892377820725766437102408791042224838762087880256078869646058490246559174135653420771777649651939013265048094133670984195618637046852452825105529807651898466877658649299739239798853408327506306381259711209566457020945909242828543636423022218215610270604971601149361152812637359163038465676023812309919828651441023395300113765619163910703803318436314575280480842764926471881733071953994244456941591317819080652155444545684593 false (.node 1025 false (.node 20001531471322091103464861423710195661870971952633240752917263927821817325822598528287073849882703656413871796221009834497560783634432715129993572985864690041980047656743446587364489402109252839800445758329585197692916110390603157760286843378690259151204753391004911436923057398524462896755839362908823523902656850080429992926681878965947783343730263921213557491800415696404595636750717345415059969151439325075471096017358579013161313118060462545033161314586858870849224392676267519933324195238462571049551894778531053366299730345265769466496271664540259857045410877641795803031495803145286738726814531555839451773005200093427341643108612397076331741837403745512884502463581646501749659909536963696124331131847133018388781444129673970817949437103181633681779000527488351775445848623470617331013068538755364135306588140729689822654495130888972482031190506792922038224373967546839620568302108883802232621149980217600560300264786639363575273664576196512947446000119831902722605896317271926383053300105967249628984653634765708950029206245255987246885704898945995309637463713826398067038800335446232596939346140451640043444042568254718476122017935310673608290265951806696487354855546158432645058859541983331183577458225029190804994671930 true .nil (.node 59424823304476200286643924791746601738077309592275979616642154240194510652274276484313700887481699088764770791134587578111024421826826154370570793143512673898574609325936296504085429742182655436151741719918954501972925359952366960221683613137834958839231954974279581572441454574884349053391610537797889617397004015895189826062195413846283873344738271503284652025641412841755362510626200500760973232547928519894124213977100560521281974166027513542307185079299499404608622223544764926276182934415146814461550292908347521278522477303357872791355778335662540611053997568966365250023539849207038137900365062878084870927025853660222242302161568234988044868386242328269590771953940297863738742740799323723060842451719556604883484868627965613240480821623989235941193990075939169260411182183922309229310253324546929645381779463235961404505616540727699767288369691640923414333817840087201689535092695130338228916471244327685188590552432360201451695711974552351755741954393970232461856553171713594023429899349044805556582611685000897914594775826177773211040783312969696328960698119467675868506627909467741604649099907993721246663122068557967039092995641902575233470127508525407272965963222752599146740080661644360674171841953653234796158819737984406127191602061897643329 true .nil .nil)) (.node 104965880671206794793191818963316427179346699274899843601927184 true .nil .nil)) (.node 33556391653768133532439912405365643398853343198022779384856780962984983357457878089436904471264753884430026236669903076503206746481617367949580861068273425814550549295804619061110332242480343044205483974231763823810408560661619141889277298526709162554713462553611329931891297880679317916768182151991386869745972819279834272037796675813877622671780040642350230473617910773511095799670111931545233679585744346520978637576574350454487805891161954678525130283889405058623329575322473489319036 true .nil (.node 5448730660151184891110293109467468369724405397234771368319428818407988110768792344564548656577448948522579254193760723225509937125013657841617048032102085536235388191510901985794712802247548459447129436267060211309862208015832310908037267424091153316928 true .nil (.node 98863188106022679127545317475182883710927193405698568502313700890314555722245030471298750459223555361732099005840690109939418099017781847637216319671658326130357285200846661884789195108610267287964985183004818174170820413628396049254138374344003663432817630761150163687217682899585059566143440539069482423811221920927346125638819508717148887032454532480346984611585359689251992281613326211427087749583173779697842827389038741293553440248768951122165172506238971238158458744178962352841986523171908024998723388978307 true .nil (.node 16273483493557306925793412351516006522694468322428940513355479142796424132643832571725987334468580910589513730830038540404950948147004716105815165135890808552033568268346933616607103044590833364718279648349366282998980612021119235492062144348358656212831178234958124794544276911175 true .nil (.node 2397479485643830625646227285436605654580118115895440844125982413571121903356704941198780147414801233673407795402244489942119000641445713596859128764744366014868096190085762492499795030999059937481514759367922594831672251825307608050025977412202524679587847342136453761622512129626236787544178108833710287314490542609344434176013279248379498779698044251533619173693878408020319742400231342851827522610468714117326517090886078843550073147845193093450417335412 true .nil (.node 7136356942169173163740318656525360551555729905619814825093246023931035931147648168305050386485830935828564259101513279507029549780249349696790645471595996816552844354336195730142156855942746576807446508750397214088003621383612023029908259552377085613844669742697474510733909710584246151156537539838722174067337029481598109259602823708950169487869676670434224290407070354140282046412837254850627107676820547365639687232325241194988666653048154060428539684523962137466527101541544899707 true .nil .nil)))))))))) (.node 6145 false (.node 9217 false (.node 2535610723249824260056460299272 true .nil (.node 15361 true (.node 309522793365457063020344327 true .nil (.node 11824354681775108 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 17409 false (.node 2535610723249824260056460299272 true .nil (.node 23553 true (.node 309522793365457063020344327 true .nil (.node 20833203489209348 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 19457 false (.node 2535610723249824260056460299272 true .nil (.node 29697 true (.node 309522793365457063020344327 true .nil (.node 27589840082199556 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 25601 false (.node 2535610723249824260056460299272 true .nil (.node 39937 true (.node 309522793365457063020344327 true .nil (.node 34346339152335876 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 27649 false (.node 2535610723249824260056460299272 true .nil (.node 46081 true (.node 309522793365457063020344327 true .nil (.node 39976800876676100 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 33793 false (.node 2535610723249824260056460299272 true .nil (.node 52225 true (.node 309522793365457063020344327 true .nil (.node 44481087799489540 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 44033 false (.node 2535610723249824260056460299272 true .nil (.node 66561 true (.node 309522793365457063020344327 true .nil (.node 54615286573372420 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 48129 false (.node 2535610723249824260056460299272 true .nil (.node 74753 true (.node 309522793365457063020344327 true .nil (.node 61371510748820484 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 56321 false (.node 2535610723249824260056460299272 true .nil (.node 84993 true (.node 309522793365457063020344327 true .nil (.node 67001835034209284 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 70657 false (.node 2535610723249824260056460299272 true .nil (.node 103425 true (.node 309522793365457063020344327 true .nil (.node 76009858989788164 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 76801 false (.node 2535610723249824260056460299272 true .nil (.node 113665 true (.node 309522793365457063020344327 true .nil (.node 82766083114902532 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 89089 false (.node 2535610723249824260056460299272 true .nil (.node 125953 true (.node 309522793365457063020344327 true .nil (.node 89522444762868740 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 107521 false (.node 2535610723249824260056460299272 true .nil (.node 142337 true (.node 309522793365457063020344327 true .nil (.node 96278394026857476 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 115713 false (.node 2535610723249824260056460299272 true .nil (.node 152577 true (.node 309522793365457063020344327 true .nil (.node 103034205818332164 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 154625 false (.node 2535610723249824260056460299272 true .nil (.node 189441 true (.node 309522793365457063020344327 true .nil (.node 118798728927943684 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 191489 false (.node 2535610723249824260056460299272 true .nil (.node 218113 true (.node 309522793365457063020344327 true .nil (.node 134563526898689028 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) .nil)))))))))))))))) (.node 137033898203213793223412651791353776705458623500 false (.node 77531895053492391824390 false (.node 261841461890431425157508115822558142513025572360446149389813054073794886895941500137077783 false (.node 487467804918993269078323767824100094233517806262439153188459389344210713971384029985477813239971917380058459694806719729050769643442351967209684934181494593798523558955 false (.node 7466520151505217929179758666495851697703977726973192695965260610531763273051037226260721950640720357715438128094510851003827914095618251035664446257106976884523232935389462947667547927148328426832353720054028359749466070780152413364569797891660448832 false (.node 67111938 true .nil (.node 1309539723781047431474341945953302756248324218141709 false (.node 47724949951588217103215227941025503032645333368567109419382388419682130082158982436529690957699438198334661442369857344527040101834616155967842722723024575875333571326857602713598658240855350584942093471864868471941320965224051305470120565242357398893255891070101160690535774238332221543167534291880401578191300105946757601584569714441922867280065127754450126066081504212849176561239187536217189 false (.node 67111938 true .nil (.node 36152444018331872392237335262703551940043056089477210641140335980399199848677134565844563096642583142359615380881791042591 true .nil .nil)) (.node 16519566338 true (.node 68786588675 true .nil .nil) .nil)) .nil)) (.node 80894527915011 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 26592098540024389153776871034760840773483216341206961095463835062273152516344344917558328026721643882153488857194398929899778357210234359958144090111979274531208933228813168136214525348255120662089283962484262094784325892855291099765237575075299598783734015132946217892508077127 true .nil (.node 11265 true (.node 42312747132841149731114050614945431909753849164970802306894729363258981327953331644338060523758610983702316105027925028375584 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 7139730434 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339710694460409535361851555839587830221908251103597459746224394812891752383475934561307 false (.node 67111938 true .nil (.node 19513662513808122746264069467087131088559115 true (.node 309522793365457063020344327 true (.node 42312747132841149731111670886156902627148031923258529329688680261135254524558362742161230572860382364638042236481361544219680 true .nil .nil) (.node 474759615734320850521882843149107428285114011356044581282328662157538512329748 true .nil .nil)) .nil)) (.node 11265 true (.node 56546008661856279049513413796609181007545729512914772541082211178040921107 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 102856590568728787384358556736556866906425771139187903962657808 true (.node 309522793365457063020344327 true .nil .nil) (.node 2327033429091097057722326366320603431882543057953687829750804892573541597936156466084634633956748916917324969377627820026560736999344946044955408691674052133129257 true .nil (.node 539665442882975662054580883371685047641997974038491111532147489681254976141153318293511985234591688076873235716899953958646250223439201600150017993317015308860520876761466184672584723756313270053938 true .nil .nil))) .nil) (.node 3133039947406712048144704123748275716923022063199382820853377208314800489456564955423255538356952292429937691891450147796162793358548630558274154925094 true .nil (.node 639540461641643591413838468618641051463540159195650382273052006472662518047703337131594425536026163458205363384737883271923362393713356254864502822552597015985345922541321301563680517167 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 43643051004931 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339782795420795859490662893370356889326992732336549018069201391932712286968130242726939 false (.node 2140166642261579021469987952807919700575629329204076409716617164130099753602690391419096402968 true .nil (.node 135465762817027 true (.node 68786588675 true .nil .nil) .nil)) (.node 11265 true (.node 17089982466867630711748824730543183051835918924262635760199821367321528886778008429406170652869657 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 1016542056878274539973766812715693346868002136694442887956252008289318581758261521573059960815633601929877374829809422070139088911053923120545096236640577055493358931895359586371144502498012723684302164525804287039680159418485156132613407091329040786032798942821676636624763351993416 true .nil .nil)) (.node 20588608357122250581531963390099029021432739551304893931940462027924649163746092967433765218221606973649230810887958238912458763803184635917530975478547214952070820855554491038516376663573773835147671452254093772692850917739806712121761696435593539989015617 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 34982953874435 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814769634314 true (.node 309522793365457063020344327 true (.node 42312747132841149731111670886156902627148031923258529329688680261135254524558362742161230572860382364638042236481361544219680 true .nil .nil) (.node 474759615734320850521882843149107428285114011356044581282328662157538510165012 true (.node 309522793365457063020344327 true (.node 42312747132841149731114050614945431909753849164970802306894729363258981327953331644338060523758610983702316105027925028375584 true .nil .nil) (.node 1177827603495043676571489009334161629711575001008415585934769931010266034372820056059890836240674183973915 true .nil (.node 1322563326646950916 true .nil .nil))) (.node 786554694794525700 true (.node 68786588675 true .nil .nil) .nil))) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502847893772835788501066244812894965881190812736677088274 true (.node 309522793365457063020344327 true (.node 842601189939026222370728580026100015418067188975532077938450478097 true (.node 309522793365457063020344327 true (.node 12555736153409275745908594181379725358212216911434749398031 true .nil .nil) .nil) .nil) (.node 353818863547874132923793082962653811676069184911234755670137099418880778431945756769376323818647884919641263493769728916092619809 true .nil .nil)) (.node 721806901091677575034889200164462351361289656717403451724084821166863222333645296987841336130584 true .nil (.node 2071183185484642665422942249488179091396584289737613669288286683388478798783382949384243753809424064179658104131217298306079 true .nil .nil))) .nil) (.node 944873185115933646741749375752526834650631155159236948986773780341002029796440882197 true .nil (.node 2555458613419435231930011575636740123097961761966296946936335462871082286440297420704302257579440942486701224988 true .nil (.node 1919250709997631841812676416084775740832843470505871538260937721375450887739919857752926341890206474288929787104643446848076973230194444352966998627002879436321833 true (.node 309522793365457063020344327 true (.node 42312747132841149731114050614945431909753849164970802306894729363258981327953331644338060523758610983702316105027925028375584 true .nil .nil) (.node 1177827603495043676571489009334161629711575001008415585934769931010266034372820056059890836240674183973915 true .nil .nil)) (.node 554874045907453052983551192057051490615732358530945130350406015302279819018448516898357793118373476966770356858671884756595887642112109980719081150417807396962579705333526702590915960995653065483253646659411495042742337987485246920068156 true .nil .nil))))) (.node 23781291773436978962924580116621872235927216345557374395021950092918167300430499237976795835666963479960238359143393139474876750918321187 false (.node 67111938 true .nil (.node 824742774787 false (.node 721806901091677575034889200164462351361289656717403451724084821166863222333645296987841336130584 true .nil (.node 2071183185484642665422942249488179091396584289737613669288286683388478798783382949384243753809424064179658104131217298306079 true .nil .nil)) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)))
def atlas42Trie_10 : WordTrie := (.node 17353036317709007629621006851997713547325850310932400822433751413873931447178696387348670133068251484446252719465810305599272508760446519022671559466888936158854428503703255437560740646660631800884794940910689457320325289017 true .nil (.node 4332903483518917907849414663 false (.node 1809396421587416254408215152409930158816126267183980618233761925064269751315 false (.node 77531895053492391879686 false (.node 261841461890431425157508115822558142513025572360446149389813054073794886895941500137157655 false (.node 32713410624687250311492635082875109146304330702044377439599487529023685991248510760067352543738674767277579483708265660581453388917796268261323517831483228014743748108551810093 false (.node 501011283608896052102799174277111990520485796592487266562856275989658144629720726860487721774942722241810750134758772102471651304859081799007553028525324310805228408424977875443476529965700210217927007988305676707554158497224804309845181798194239467985830978 false (.node 67111938 true .nil (.node 1309539723781047431474341945953302756248322876210189 false (.node 212968064012165743025670040077301535874798103821762173901952204981898428780102970678672377804256231990801878304254047184201186539784250336400915099909018503359240971066686955472831767472557237569053040117569527801825009691584959981090608114449346567945550757410793399411268270872684618069179116140095906636822786931841862325588797743075204221851049447822750947507038047909979081176785262946182130207783963853929 false (.node 67111938 true .nil (.node 36152444018331872392237335262703551940043056089477210641140335980399199848677134565844563096642583142359644637377649732639 true .nil .nil)) (.node 18784828418 true (.node 68786588675 true .nil .nil) .nil)) .nil)) (.node 1362945 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814771164170 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 8029041666 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339710694460409535361851555839587830221908251103597459746224394812891752383475934561307 false (.node 67111938 true .nil (.node 19513662513808122746264069467087131088899083 true (.node 309522793365457063020344327 true .nil .nil) .nil)) (.node 11265 true (.node 56546008661856279049513413796609181007545729512914772541082211178040921107 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 102856590568728787384358556736556866906425771139187903962657808 true .nil (.node 2327033429091097057722326366320603431882543057953687829750804892573541597936156466084634633956748916917324969377627820026560736999344946044955408691674052133129257 true .nil .nil)) .nil) (.node 3133039947406712048144704123748275716923022063199382820853377208314800489456564955423255538356952292429937691891450147796162793358548630558274154925094 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 48866385656835 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339782795420795859490662893370356889326992732336549018069201391932712286968130242970651 false (.node 2140166642261579021469987952807919700575629329204076409716617164130099753602690391419096402968 true .nil (.node 154022806957059 true .nil .nil)) (.node 11265 true (.node 18057088548901149374938612534746505120932594686686029654110745764985381648525924759089934157307004442956197858206621920472799452429935847093613498236088072027664544221449711558398274891344042107596740065037396220840751785923341385676319741200707705972720140553177922399177742167958396142307463182350591503820583098336938200313001526408283475077687029320138156232674398 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 38144502866947 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814769792010 true (.node 309522793365457063020344327 true .nil (.node 31860578485006798090037364744826781939217439712267213995067244265708468237041217506326 false (.node 79371590560334961372497154004029711328800886998590216457104254630257431874642908427616328240452669890681169251357 true .nil (.node 22509929474 true .nil .nil)) (.node 884524344190563332 true (.node 68786588675 true .nil .nil) .nil))) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502847893772835788501066244812894965881190812736677088274 true (.node 309522793365457063020344327 true (.node 842601189939026222370728580026100015418067188975532077938450478097 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil) (.node 721806901091677575034889200164462351361289656717403451724084821166863222333645296987841336130584 true .nil (.node 2071183185484642665422942249488179091396584289737613669288286683388478798783382949384243753809424064179658104131217298306079 true .nil .nil))) .nil) (.node 944873185115933646741749375752526834650631155159236948986773780341002029796440882197 true .nil (.node 2555458613419435231930011575636740123097961761966296946936335462871082286440297420704302257579440942486701224988 true .nil (.node 39647879295276780609693717500557117165174332899600769022516255303880311893208145291729054158378069650464757691684044910910890804477210081636428917376587741573192739245747694553674109861554227552706234932201859219126853596503020791352079086503251911966015044206341529668501611097361480 true .nil .nil)))) (.node 23781291773436978962924580116621872235927216345557375024871629994228764512599789340914566348634805828896098765004447859510250469794513955 false (.node 67111938 true .nil (.node 6881405762081427456251959881027804602398561154171020783156945250033452852457742393172886337983556681677851 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 2361219770602574599943274652938816491572742146082658021016003173319933863248079293379213863193536061280472703592327822165385975984737250316571563030299450590775555114 false (.node 144324818482967521729301516164683997493689043144519030838387187517130325804474046989818156538358015002 false (.node 43753673458526268313762227115718168640631553717808718495899019457578778524101327422417558418047948346650982649658511508198432 false (.node 2246844122460089686211596292169347510001524131188145078655608145227039496916720112550924762485293094653979665761466806905806642302847751253258456267326857821457135350858074609965517165224455890600838677269819370174573077712137945738077131169183967058259758533143631934788678 true .nil (.node 16318206978 true (.node 68786588675 true .nil .nil) .nil)) (.node 11569552386 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 41543446089725120676768619769766921 true .nil .nil) .nil)) .nil) .nil)) (.node 8331078658 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814770793482 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502847893772835788501066244812894965881190812736677088274 true .nil (.node 721806901091677575034889200164462351361289656717403451724084821166863222333645296987841336130584 true .nil .nil)) .nil) (.node 944873185115933646741749375752526834650631155159236948986773780341002029796440882197 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 1163038499246028782727223672933594269900770691494189573806019388700916485281362335175149942428664059332103584984423341636480684642261384227 false (.node 77531895053492392088582 false (.node 261841461890431425157508115822558142513025572360446149389813054073794886895941500137475095 false (.node 32713410624687250311492635082875109146304330702044377439599487529023685991248510760067352543738674767277579483708265660581453388917796268261323517831483228014743748108552283181 false (.node 501011283608896052102799174277111990520485796592487266562856275989658144629720726860487721774942722241810750134758772102471651304859081799007553028525324310805228408424977875443476529965700210217927007988305676707554158497224804309845181798194239467985830978 false (.node 67111938 true .nil (.node 1309539723781047431474341945953302756248322877037581 false (.node 14292044844135725194168639228422178258012946976832517968730459858630344118817616165271012302622450093823172502064735473934140376137011845167483260915340735115418845470542229825400322778195467388237271078036517451796893527191257023816452191629877633717124725184177926373188482457510153348896483896685901145447237800309952808314662347663540821896427905651212089442120955400016270401537842168259575895344465771647257807979 true .nil (.node 27141143554 true .nil .nil)) .nil)) (.node 1940481 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814772425738 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 11233963010 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339710694460409535361851555839587830221908251103597459746224394812891752383475934561307 false (.node 67111938 true .nil (.node 19513662513808122746264069467087131090160651 true .nil .nil)) (.node 11265 true (.node 56546008661856279049513413796609181007545729512914772541082211178040921107 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 66323733607427 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 14353365326583219957982509525665705220800807136009168548077124023711008283605954609945022880827915383655889727072240211008385848618414230363798690403314749034262689359811417807207227477713923927444531 true .nil (.node 11265 true (.node 18057088548901149374938612534746505120932594686686029654110745764985381648525924759089934157307004442956197858206621920472799452429935847093613498236088072027664544221449711558398274891344042107596740065037396220840751785923341385676319741200707705972720140553177922399177742167958396142307463182350591503820583098336938200313001526408283475077687029320138156232674398 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 49416208587779 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814770369546 true (.node 309522793365457063020344327 true .nil (.node 9807583678804300682416353328777090859053747197043742476041511559665332207611613888416627863005079442779560779078532649650668160898800848902762543061960968490711570603229099609351547440843492616571955 true .nil (.node 1268511746117415940 true .nil .nil))) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502847893772835788501066244812894965881190812736677088274 true (.node 309522793365457063020344327 true .nil .nil) (.node 721806901091677575034889200164462351361289656717403451724084821166863222333645296987841336130584 true .nil (.node 2071183185484642665422942249488179091396584289737613669288286683388478798783382949384243753809424064179658104131217298306079 true .nil .nil))) .nil) (.node 944873185115933646741749375752526834650631155159236948986773780341002029796440882197 true .nil (.node 2555458613419435231930011575636740123097961761966296946936335462871082286440297420704302257579440942486701224988 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 1445186667591214427200321378750930997091630801242609450604156092235957272442175144942404229440904296458866026787182041057979408265997757168321506948478786532409011484853790212761582558185720300919167066664266217476498977463614522 false (.node 144324818482967521729301516164683997493689043144519030838387187517130325804474046989818156538358492186 false (.node 2936259321628648980695778627845842841633207812557119667555571854512008017260036704210490479088834911074425650102292695293835976389666 true .nil (.node 16368546818 true (.node 68786588675 true .nil .nil) .nil)) (.node 11619890178 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814771850250 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 9239220510593521765842512121344824165906879977583017935393996312332123461158669861344023053263302155290 false (.node 144324818482967521729301516164683997493689043144519030838387187517130325804474046989818156538357685274 false (.node 43753673458526268313762227115718168640631553717808718495899019457578778524101327422417558418047948346650982649658511507721248 false (.node 274272964167491416773876500508953553466982926170427866046827166165410094838466810614126557920568004718503377168147803577368974890484344635407526399820173073908341717634042310786806294583063463208110190096413497335763315150407464079355118550925777228791474430315383899205 false (.node 2316164805917750438684100772730352368346878804293580296041034299474980512956090077793513218273234932521952932089918179942011055048648820028047289733616602486447731062261225219610457317442418006793975858136751002622377129341540412478157396240904383734076324347581774462755243533793238114268707764507432904415445152651102607956661650952421783691768586991309228850269 true .nil (.node 2356225 true (.node 68786588675 true .nil .nil) .nil)) (.node 11519212546 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 14353365326583219957982509525665705220800807136009168548077124023711008283605954609945022880827915388918961783581362654029719332620190640744862633490107174183773211033760822130705542734292506139167795 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 8280740866 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 41543446089725120676768619769766921 true (.node 309522793365457063020344327 true (.node 41543446089725120676771093989735433 true .nil .nil) .nil) .nil) .nil)) .nil) .nil)) (.node 6116156418 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814770082826 true (.node 309522793365457063020344327 true .nil (.node 31860578485006798090037364744826781939217439712267213995067244265708468237041218042902 false (.node 79371590560334961372497154004029711328800886998590216457104254630257431874642908427616328240452669890681169251357 true .nil (.node 27862674434 true .nil .nil)) (.node 1091718243870305284 true .nil .nil))) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502847893772835788501066244812894965881190812736677088274 true (.node 309522793365457063020344327 true (.node 842601189939026222370728580026100015418067188975532077938450478097 true .nil .nil) .nil) (.node 721806901091677575034889200164462351361289656717403451724084821166863222333645296987841336130584 true .nil (.node 2071183185484642665422942249488179091396584289737613669288286683388478798783382949384243753809424064179658104131217298306079 true .nil .nil))) .nil) (.node 944873185115933646741749375752526834650631155159236948986773780341002029796440882197 true .nil (.node 2555458613419435231930011575636740123097961761966296946936335462871082286440297420704302257579440942486701224988 true .nil (.node 39647879295276780609693717500557117165174332899600769022516255303880311893208145291729054158378069650464757691684044910910890804477210081636428917376587741573192739245747694553674109861554227552706234932201859219126853596503020791352079086503251911966015044206341529668501611097361480 true .nil .nil)))) (.node 1595935475367901033793766689303481363306215475632586965967916391078651632518357374632039440636811967467003556267351868804918833446427301733469221 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 660261811148621425817566306281069302262070515051379124406691228346411204766962852131151550972589655150641765993040342087442304956011785597675633068503250507515308943740726342122047328030038830879665203 false (.node 77531895053492392406022 false (.node 261841461890431425157508115822558142513025572360446149389813054073794886895941500137948183 false (.node 32713410624687250311492635082875109146304330702044377439599487529023685991248510760067352543738674767277579483708265660581453388917796268261323517831483228014743748108552981549 false (.node 33622298094174834350703663805875006884608570537456891393498469276936433834448258616861617494264469754715452744531508109831764111273210659614473211164094109729721803749928294446145206136660100072286273941014119248595219795224703769856014166350292662040493480667515972 true .nil (.node 2767873 true (.node 68786588675 true .nil .nil) .nil)) (.node 15965836290 true (.node 1025 false (.node 67111938 true .nil (.node 4413140138956527391630534084846878635345823699978979054115723278406164627579524443325822801205167976132682080820661278 true .nil .nil)) .nil) .nil)) (.node 92578449835011 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 66873556538371 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814771196938 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 799190700758697105411555994080543062308961147215032396013433233501583653909724295520327164537066299460907334901173968304131784109996070963943786449768992551681659347101507032196801056770346334410798570681840059297524188664758944742726369878852365879805527035194762591995215316456537788613706 false (.node 9685474615398153732148740263289579990780318854675659985945131746429596704688139410969316051863458548326618140 true .nil (.node 16418884610 true (.node 68786588675 true .nil .nil) .nil)) (.node 346411003693427706274332663640339764069415406609350816250387260333179176517595703903610262336327583558994245146367903601015296104516014203576794563043534853825232644489741983990648644966876698211381345427447340611499913999269506894697614093231706940150839713580099 false (.node 77531895053492392879110 false (.node 261841461890431425157508115822558142513025572360446149389813054073794886895941500138646551 false (.node 32713410624687250311492635082875109146304330702044377439599487529023685991248510760067352543738674767277579483708265660581453388917796268261323517831483228014743748108554001453 false (.node 33622298094174834350703663805875006884608570537456891393498469276936433834448258616861617494264469754715452744531508109831764111273210659614473211164094109729721803749928294446145206136660100072286273941014119248595219795224703769856014166350292662040493480667515972 true .nil (.node 4029441 true .nil .nil)) (.node 22744851458 true .nil .nil)) (.node 131341956572163 true (.node 68786588675 true .nil .nil) .nil)) (.node 93128272765955 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814772458506 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 16769364571139 false (.node 2535610723249824260056460299272 true .nil (.node 340993 true (.node 309522793365457063020344327 true .nil (.node 204377293454736388 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 7695160512841828855588887492787696893640435290618701472526061990424223732481792442550018966028548434817547893769894788366416030368066653970752734504971946460390566165115967216963984254307688430262481348649681882520469920364962934988411127175671632208372657577473088866610685630349710212697652726994640655470018269633397974275187169214626530031360648190265390037860133970944694338498088335229887965448595624971641187436812521910953301482446001567017140208507003225566378839082280528077948 true (.node 309522793365457063020344327 true (.node 42312747132841149731111670886156902627148031923258529329688680261135254524558362742161230572860382364638042236481361544219680 true .nil .nil) (.node 42577914908924420332491873638679561 false (.node 345562272391623691002899076085997397026193928748825436471691067652689395177598719683025984826637096238326036850602292632757252191615405857251663316352994269900835882 true .nil (.node 19513662513808122746264069363491145805982731 true (.node 309522793365457063020344327 true .nil .nil) .nil)) (.node 1175047208244343812 true .nil .nil))) (.node 4178211984393059260348157622038065269550226638462552074670021139347039251561424709970236236945098582357563860125811762166524997228508633956427670078178390810004409178858459826317854344732544307899248825234853702219699879466844574255111646064033777202855128449041338255146585864001748123873979564054392894513799030286509689036084209136855650568880901630470556857671417984453987752450310471011631452762963940456 true (.node 309522793365457063020344327 true (.node 42312747132841149731111670886156902627148031923258529329688680261135254524558362742161230572860382364638042236481361544219680 true .nil .nil) (.node 42577914908924420332491873638679561 false (.node 1122581694080727394086196443474770138771117415246861 false (.node 79371590560334961372497154004029711328800886998590216457104254630257431874642908427616328240452669890681169251357 true .nil (.node 24909431810 true .nil .nil)) (.node 19513662513808122746264069363491145804854283 true (.node 309522793365457063020344327 true (.node 42312747132841149731114050614945431909753849164970802306894729363258981327953331644338060523758610983702316105027925028375584 true .nil .nil) (.node 1177827603495043676571489009334161629711575001008415585934769931010266034372820056059890836240674183973915 true .nil .nil)) .nil)) (.node 828219589323570180 true (.node 68786588675 true .nil .nil) .nil))) (.node 36175188376339239590336033350545666722205071285610345379919234129486984301258963556686206135520201463827962898028393061550178455969902574306880719551659782755882147456401084109227503992973127045627051909060322429478059615045103552430440069029345184399318966275105970732609059322738512603248081599674515448746619428190174290 true (.node 309522793365457063020344327 true .nil .nil) .nil)))))))))))) .nil))
def atlas42Trie_11 : WordTrie := (.node 4332903483518917907849414663 false (.node 36175188376339239590336033350545666722205071285610345379919234129486984301258963556686206135520201463827962898028393061550178455969902574306880719551659782755882147456401084109227503992973127045627051909060322429478059615045103552430440069029345184399318966275105970732609059322738512603248081599674515448746619428190174290 false (.node 1897369202515667509293115063327977657607146713163050334694725638326723171953148949 false (.node 22768661732906506843536047325304952804578123491078317453031478028797209291660559381 true .nil (.node 48313488277890559767012453300038048902233640378974643521427350271036434 true .nil .nil)) (.node 42577914908924420332491873638679561 false (.node 1122581694080727394086196443474770138771117414495245 false (.node 79371590560334961372497154004029711328800886998590216457104254630257431874642908427616328240452669890681169251357 true .nil (.node 17392110594 true (.node 68786588675 true .nil .nil) .nil)) (.node 19513662513808122746264069363491145804102667 true (.node 309522793365457063020344327 true (.node 42312747132841149731114050614945431909753849164970802306894729363258981327953331644338060523758610983702316105027925028375584 true .nil .nil) (.node 1177827603495043676571489009334161629711575001008415585934769931010266034372820056059890836240674183973915 true .nil (.node 1168290846596379652 true .nil .nil))) .nil)) (.node 598501643421172740 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil))) (.node 4596266474802645546877559056373386819341210974126387908009658279532513348930351642918035501079625570191084818286441416910341177341608671714315623905793870082477591324576094317447983827584954373286603543427142890932667743271033914 true (.node 309522793365457063020344327 true (.node 1532682635914218230701996359481552227528357614268187662 false (.node 41415954425076973791030554503422450224348946887545603118326613236413458 false (.node 261841461890431425157508115822558142513025572360446149389813054073794886895941500138783767 false (.node 936876223726036121381400846619818917263594544831046872455548909067475662087564348308156018311574497723230979306842569869938022669793044631863663805008193861955749527463433698321689075814240322132328437047783955235564750843825932099663218448074574435498219966785520460634992308702717384387883140002727079515487964802858610030391394355096412841988060529142772080117502830863864661310228628973358952508150025866462690978396376173 true .nil (.node 24171121666 true .nil .nil)) (.node 139177101167619 true (.node 68786588675 true .nil .nil) .nil)) (.node 48313488277890559767012453300038048902233640378974643521427350271036434 true .nil .nil)) .nil) (.node 42577914908924420332491873638679561 false (.node 1122581694080727394086196443474770138771117413983245 false (.node 79371590560334961372497154004029711328800886998590216457104254630257431874642908427616328240452669890681169251357 true .nil (.node 12223976450 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814772075530 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 19513662513808122746264069363491145803590667 true (.node 309522793365457063020344327 true (.node 42312747132841149731114050614945431909753849164970802306894729363258981327953331644338060523758610983702316105027925028375584 true .nil .nil) (.node 1177827603495043676571489009334161629711575001008415585934769931010266034372820056059890836240674183973915 true .nil (.node 821463227675606020 true (.node 68786588675 true .nil .nil) .nil))) .nil)) (.node 441978050885940228 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 42312747132841149731111670886156902627148031923258529329688680261135254524558362742161230572860382364638042236481361544219680 true .nil .nil) .nil)) .nil) .nil))) (.node 9012465302284607104319615778557241541882865719481896534164347663699392651153666613684289687280273026224722796474980827367236640 true (.node 309522793365457063020344327 true (.node 1532682635914218230701996359481552227528357614268187662 false (.node 41415954425076973791030554503422450224348946887545603118326613235919890 false (.node 261841461890431425157508115822558142513025572360446149389813054073794886895941500138052631 false (.node 487467804918993269078323767824100094233517806262439153188459389344210713971384029985477813239971917380058459694806719729050769643442351967209684934181494593798524986411 false (.node 501069685400623065299686055902691468145385353538473120279326023036733069171376922276068017927362815347956688038709107846540150966446528204670264473503501145194613343901372255988060591056479080223626376598999861846569992616599622207754696985218927790617791554 true .nil (.node 197597465758723 true .nil .nil)) (.node 16922274818 true (.node 1025 false (.node 67111938 true .nil (.node 4413140138956527391630534084846878635345823699978979054115723278406164627579524443325822801205167976132682080820661278 true .nil .nil)) .nil) .nil)) (.node 98489180589059 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 48313488277890559767012453300038048902233640378974643521427350271036434 true .nil .nil)) .nil) (.node 42577914908924420332491873638679561 false (.node 1122581694080727394086196443474770138771117413633037 false (.node 79371590560334961372497154004029711328800886998590216457104254630257431874642908427616328240452669890681169251357 true .nil (.node 8800912386 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814770947082 true (.node 309522793365457063020344327 true (.node 42312747132841149731111670886156902627148031923258529329688680261135254524558362742161230572860382364638042236481361544219680 true .nil .nil) (.node 474759615734320850521882843149107428285114011356044581282328662157538512538644 true .nil .nil)) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502847893772835788501066244812894965881190812736677088274 true .nil (.node 721806901091677575034889200164462351361289656717403451724084821166863222333645296987841336130584 true .nil .nil)) .nil) (.node 944873185115933646741749375752526834650631155159236948986773780341002029796440882197 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19513662513808122746264069363491145803240459 true (.node 309522793365457063020344327 true (.node 42312747132841149731114050614945431909753849164970802306894729363258981327953331644338060523758610983702316105027925028375584 true .nil .nil) (.node 1177827603495043676571489009334161629711575001008415585934769931010266034372820056059890836240674183973915 true .nil (.node 591745281773208580 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 42312747132841149731114050614945431909753849164970802306894729363258981327953331644338060523758610983702316105027925028375584 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 336127514391747588 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 42312747132841149731111670886156902627148031923258529329688680261135254524558362742161230572860382364638042236481361544219680 true .nil .nil) .nil)) .nil) .nil))) (.node 240970621042242564 true (.node 309522793365457063020344327 true (.node 1532682635914218230701996359481552227528357614268187662 false (.node 41415954425076973791030554503422450224348946887545603118326613235573778 false (.node 261841461890431425157508115822558142513025572360446149389813054073794886895941500137559063 false (.node 487467804918993269078323767824100094233517806262439153188459389344210713971384029985477813239971917380058459694806719729050769643442351967209684934181494593798524255275 false (.node 7466520151505217929179758666495851697703977726973192695965260610531763273051037226260721950640720357715438128094510851003827914095618251035664446257106976884523232935389462947667547927148328426832353720054028359749466070780152413364569797891660448832 false (.node 67111938 true .nil (.node 1309539723781047431474341945953302756248324219390989 false (.node 3202767175707940245582144694623280503549383237265832020898451668451622990913915978711459662442281350928445821222042594233266278516565406103048745652609165931075441592808386407872923306468040966077199398678667284661397924635569588587816777076452489721721260111022233259023311360494940642358300188009138173776225324793166547125705073465001837598787940569616018904951518679135522442360188307838487700180071 true .nil (.node 28886244354 true .nil .nil)) .nil)) (.node 138214911038467 true (.node 68786588675 true .nil .nil) .nil)) (.node 11955487746 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339710694460409535361851555839587830221908251103597459746224394812891752383475934561307 false (.node 67111938 true .nil (.node 19513662513808122746264069467087131090428939 true .nil .nil)) (.node 11265 true (.node 56546008661856279049513413796609181007545729512914772541082211178040921107 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 70585029118979 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 14353365326583219957982509525665705220800807136009168548077124023711008283605954609945022880827915385142536704073193628355320956112422502127281037963545076917403648404076346950533050293695536435301427 true .nil (.node 11265 true (.node 17089982466867630711748824730543183051835918924262635760199821367321528886778008429406170652869657 false (.node 309522793365457063053888519 true .nil (.node 20588608357122250581531963390099029021432739551304893931940462027924649163746092967433765218221606973649230810887958238912458763803184635917530975478547214952070820855554491038516376663573773835147671452254093772692850917739806712121761696435593539989015617 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 48313488277890559767012453300038048902233640378974643521427350271036434 true .nil .nil)) .nil) (.node 42577914908924420332491873638679561 false (.node 1122581694080727394086196443474770138771117413395469 false (.node 79371590560334961372497154004029711328800886998590216457104254630257431874642908427616328240452669890681169251357 true .nil (.node 6468529154 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814770195466 true (.node 309522793365457063020344327 true (.node 42312747132841149731111670886156902627148031923258529329688680261135254524558362742161230572860382364638042236481361544219680 true .nil .nil) (.node 474759615734320850521882843149107428285114011356044581282328662157538511162388 true (.node 309522793365457063020344327 true (.node 42312747132841149731114050614945431909753849164970802306894729363258981327953331644338060523758610983702316105027925028375584 true .nil .nil) (.node 1177827603495043676571489009334161629711575001008415585934769931010266034372820056059890836240674183973915 true .nil .nil)) (.node 1160408585058345988 true .nil .nil))) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502847893772835788501066244812894965881190812736677088274 true (.node 309522793365457063020344327 true (.node 842601189939026222370728580026100015418067188975532077938450478097 true .nil .nil) .nil) (.node 721806901091677575034889200164462351361289656717403451724084821166863222333645296987841336130584 true .nil (.node 2071183185484642665422942249488179091396584289737613669288286683388478798783382949384243753809424064179658104131217298306079 true .nil (.node 116450939846190463290853524898621749882766104150323747914884164372804300275366889905927321467788202888169763781969354655722911813223684769026717636157525872309620079067158441080713795138182552545496125097292156555307308414358704360507 true .nil .nil)))) .nil) (.node 944873185115933646741749375752526834650631155159236948986773780341002029796440882197 true .nil (.node 2555458613419435231930011575636740123097961761966296946936335462871082286440297420704302257579440942486701224988 true .nil (.node 1919250709997631841812676416084775740832843470505871538260937721375450887739919857752926341890206474288929787104643446848076973230194444352966998627002879436321833 true (.node 309522793365457063020344327 true .nil .nil) (.node 554874045907453052983551192057051490615732358530945130350406015302279819018448516898357793118373476966770356858671884756595887642112109980719081150417807396962579705333526702590915960995653065483253646659411495042742337987485246920068156 true .nil (.node 482415495646381297936432106352697332606751017405725488987269647949863577828560586482896383269136694435159878667985342593042508602310169880159372364633004942652486763104401144926724789683876241122303552296232251262047361546065262337368721820279878380036619766850 true .nil .nil)))))) (.node 1595935475367901033793766689303481363306215475632586994486420059761456840276597012363333695357369478790111065173318159766257030133141188301032485 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19513662513808122746264069363491145803002891 true (.node 309522793365457063020344327 true (.node 42312747132841149731114050614945431909753849164970802306894729363258981327953331644338060523758610983702316105027925028375584 true .nil .nil) (.node 1177827603495043676571489009334161629711575001008415585934769931010266034372820056059890836240674183973915 true .nil (.node 435221689237976068 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 42312747132841149731114050614945431909753849164970802306894729363258981327953331644338060523758610983702316105027925028375584 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 277570959492938756 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 1532682635914218230701996359481552227528357614268187662 false (.node 22768661732906506843536047325304952804578123491078317453031478028825361050627136533 true .nil (.node 48313488277890559767012453300038048902233640378974643521427350271036434 true .nil .nil)) .nil) .nil)) .nil) .nil))) (.node 880366802810139694085986910569564499706057513696791755407165271545071341006397930517 false (.node 2913043882536029917606882417020458635030016001158831869382445426610397643791211474892235492968838924602561529173200300490661957499938 false (.node 147275873918758473078668944110330762700514999528628049073867944588543607357630230961270528537669847971705049092403819626010726878112201535409958018819207078733760686996779157283801247673025585 false (.node 3013231254501681608325285181760676277637533933510875450289454157487618369267658696383746701631940352743082059754021085833529667186895920646644118072174816838633841999405978773859858968812387820512361004129375913915300447289 false (.node 9196189237909318812354121264945316976812993852752043022 false (.node 4237055445845769582123825650424021535033113643583666225852214013395943046244315942847743158002408721448377960590042091171949211630021572651470603720136043249476359792747608955348392656054073477146764616363407154436195644117032576309296434525012134190419132366791574456123768555210081560700929454214030662226117296788284659611566387970103965549347210330 false (.node 67111938 true .nil (.node 833754394640044912719144783516765461937661820276949214352516166427644133405023830476407184943565438182826132655007148635222303941978381098462479307621587972123343330760755346580814057301635001156740499912463960043923456005977280792769808806996541534690378456894770508175870126586554310118092283913599625587603732182167998685941142153980115156919050244311718705596454117499752769940096601291506252004320751258100754445565796842195601423903946986247098915769321481828624314725029933541494419986102627715945080728922495225263807757403549376045365251416751645019411874517708185194876123020401260560474690194865563277677869324544584458839044597276603029292333513191311107218351894872634708611487688522039064259489456597515553566184640033561028248452165222534740450356278565253900662738120 true .nil .nil)) (.node 2233345 true (.node 68786588675 true .nil .nil) .nil)) (.node 159855923313116141537395256225719466420416062476 false (.node 63144307327836313417085620379223170773270219872911348855787210197421001100243315672116290043814900453057358454320601986172206146575212664499374162398031178955846441194887565237077274295929149197781557903607119115441283473425270785308911311759191040894353027074340085337258190686009098885169669425351883753640612652423081625741115043145786066008 false (.node 67111938 true .nil (.node 185130665162357413482206954461865114222632171587112729216898758017349842709414493685839350188519034242157464443813618933992138680273060979622474621657883829577716426701445132539490796035844385973946401399240271678502725551251133477864711815788787559078630778184523195996845579081162686757643452783758420458428866723148467320205730925454555106307176940298411014288144752801043975501139003119452452511795602496526825259833950420339243597943925529512504540488701725087209512303908934285340495513805472256135928996359351506203507899736906067363123465005045963655412889785492753893408776563152731052241936565318022380912983208296122042543035291616851129854877847710058929313501608594004913838765563594861565536550349459634241221518758972586760439552034462938488877285903556 true .nil .nil)) (.node 150036557134851 true .nil .nil)) .nil)) (.node 10864806914 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 25633930610551271041328290063303686020622674223194898730981151663137215893820347289466756818535449 false (.node 67111938 true .nil (.node 733258677752893755169440710708654115528223183797684132191896661845929726097699663194550360862047859787989767950657279089615707986479435706511413885981735 true .nil .nil)) (.node 11265 true (.node 842601189939026222370728580026100015418067188975532077938450478097 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 64536741954563 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 119760165075853349704515841641003490292664539341972052414774881337192936167628688003712109556208759123386701099421408458489045169459033245424393614939264157151574484437161446385892274486118599373738939232566858297793186202856570622869017680227950891065672742517136118895235832568307529233206347 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 41581097550851 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 19181584157976286486218619271905431695365484037619347639395392395755703052562900697860181045328586191150706083823183551042520201107662565823703985190 true (.node 309522793365457063020344327 true (.node 42312747132841149731111670886156902627148031923258529329688680261135254524558362742161230572860382364638042236481361544219680 true .nil .nil) (.node 474759615734320850521882843149107428285114011356044581282328662157538512008212 true .nil (.node 1230225650887621636 true .nil .nil))) (.node 11265 true (.node 56546008661856279049513413796609181007545729512914772541082211178040921107 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 102856590568728787384358556736556866906425771139187903962657808 true (.node 309522793365457063020344327 true (.node 12555736153409275745908594181379725358212216911434749398031 true .nil .nil) .nil) (.node 539665442882975662054580883371685047641997974038491111532147489681254976141153318293511985234591688076873235716899953958646250223439201600150017993317015308860520876761466184672584723756313270053938 true .nil (.node 1561730215524100758674156160969001523227779914518151036611657592555288748032039145455455535853766740011380070085858764303268701188686053363209844965297299022404907656628521953425715147792593257541582662617043926611106344219705 true .nil .nil))) .nil) (.node 639540461641643591413838468618641051463540159195650382273052006472662518047703337131594425536026163458205363384737883271923362393713356254864502822552597015985345922541321301563680517167 true .nil (.node 1804351196283524695966826211480226622266003616688826945767777488274306807652060429269724671433872462738473463812336144416915562512400947770566856718482422193667336586359770996546926313203215807533322818474800591926 true .nil .nil))) (.node 353818863547874132923793082962653811676069184448333183694475094238852745946654142295990319200755264621357837735671442207039032353 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 1374143539312646902941046053458055296390616401369245509621322856571678309990801207370171702810950443359123262995768142485311608662688243776192960050076796670910649630741782190484812122947924313741947982997105960415080069236563289934513131818037148465334482917367778129933552398235391990780340295532911310905238423585884208486321081035304634324909147990225328903855777172767266199131355195029014587487037820845737913713417729084751000049980560786034838016618613418253757492389533553977889239253658280499518003109522050582952547992003019329792273428269829553996295650308921299732222481045468148257259445690090118114034262756567570361321210482827786501449025715193931301350434605729962854645604102998386455547024905658019085747502927049355651894759859348943695146566577580624782680257517161454334741707941780815639468325284465683716146803519727371055206095996981089432776768490950828425389064016231379895926728074569004012765492764059284544593918710468285125221653434828404066332198017192179171651749156857607459338455236917551371867727641248215478238583151553915382604042444740941390483063075995809253359894152882030266850644330852379224580415583203862316935521999499736950202266573831377938126853507931347534359031527355524902926143136604783810928407036194184505256868783724541816186103806294866196480733109963282921174820967661134180651872720458556149544743417335670073260771565954318906654581065119031171051134848915174971637565212476638325130553981983566456869844424253129135222706612673153518855136788133624234502072044933 true .nil .nil)))))) .nil)
def atlas42Trie_12 : WordTrie := (.node 4332903483518917907849414663 false (.node 573682204353622130875528739281818700879102621717596587313010059105378220502815262812591941406493130935360951932250292669885846627101940669502240304917954754746808279177353221888602190895 false (.node 1627431141477509221912575959975413401407094481827540699548804407564606524905287372261604037465378286092304803065264747050449212889956028175522623760678432870261018323576277667932005536002332753727033167402120818563434689331183970473020 false (.node 1239135985964604077789932243691772715804962541102444209367996240283382847927868208512194201807270385302099812270295563396748497488003901009810241629189187725842244615682601562613599900224073492607095624722185975175762650806271892082438970129881158638210221686141573187837116813973873737 false (.node 25483151221318963687964984736990901856932096552820706880620984857638387192287804545484409212717464755195959680224979547255183582327120548784150058945886199811670911168750754841129503526206498818803040651549996346467490661909712071360144795911995927076090497741264893090206461771590115543694874446491580027587199501393 false (.node 75335182236953139710804961402432036674052045665252940981263 true .nil (.node 318714938689425029017840598341038098708814223698132539377780457138380658202833730421817510411827802806467521246373314522219623799189568205462106267357388461758222755604488982942655018331415287450015945841997336833487697554135750050197059919397670177931777864027928663672446353277369513690033065111565348476830012728180159022272281527506118008732035737144776876275903973398103538589901141633317514594710597210080323308040591258060498285840785504013635016941633972410131104249665021807740 true .nil .nil)) (.node 15059739650 true (.node 1025 false (.node 67111938 true .nil (.node 979913958633399893389922325416703277128007013318444717582789270283307169426753373353671584339137137690 true .nil .nil)) .nil) .nil)) (.node 88042226062339 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 54502305618947 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 10740463066117112861660530564057009567787012938994801591685480411747494737849049834446550197112932853615970456766005908599588477770526416715106995178553387290926140215398195533982908499422944464728818816708330709749250589807106522711447429376387849280 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 842601189939026222370728580026100015418067188975532077938450478097 true (.node 309522793365457063020344327 true (.node 12555736153409275745908594181379725358212216911434749398031 true .nil .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 6045222068161331488218047506329622521967087374869219009201507913895303002874110067878363062786292093537699369890281366746194981880856499460153462439852542140608879800370320246514986859940832899280306164099710133167535625093943849110509152539334981909251172092072516794202213733447 false (.node 13560981215926879735073167827778634736588048542914537817990185765674432109324056483367889106919564881308259006976515181385061567324620803188678557033083435926552752469351890739404494978496256882897266223815411982155563986800170148998146186561311716434950548835319612433623256074195620109195171444071158297028266240876037199574100 false (.node 10479528693903944729907412176938204187752934576939714048094034251374434351340654008254367740555226652419063138721414187017318569876858033187261797107827720837118458253786217218808047194414957171020927521275224948013884232238065189562375615482617723295206838039319658972582244069959970876175499677140318544048720232211434353541485747266417901679573119417562571356661395489366701153 true .nil (.node 122407115785219 true (.node 68786588675 true .nil .nil) .nil)) (.node 73609189473283 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 89615194800833990591080793012231370042104000007463770280472314481170616423083147975925829045468615067555072444502248956310417337456976740737447816229288941608354672916124096964632473065960927066036895973993927795878687890634216103007690720603624450790457472490063421642829329094902804326275024661803793004819873652165299088899387872405676962904 true .nil (.node 11265 true (.node 12555736153409275745908594181379725358212216911434749398031 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 28023761533479094897543725102852504961845960702902023664499601991520587216900055049642451078270194004897390512368559789185044510763254681793383605700367875512331919803721145342346051671208722549438948729641022454363810024474872617201873084546992556248483519818299709905706216217365658658900362315 false (.node 147275873918758473078668944110330762700514999528628049073867944588543607357630230961270528537669847971705049092403819626010726878112201535409958018819207078733760686996779157283801247673494577 false (.node 151314873094031125977126578400650347222956709998968366339778284218939280614944469508525288868466162000318801125498537526095138675650513260942804806125122498535687068307944619023637985576788519480539719039581013821907967782312265324232496533914239487759147207980250743672231444575304 true .nil (.node 15563123714 true (.node 68786588675 true .nil .nil) .nil)) (.node 90653985670147 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 1007267333906879924723250073969238557323247761914110352072962617449287279210892244707222762854977658472221152183402247776309226948975070364867972283578061584681162137869449569898556195427776240188465002591348379299059429609954361805454259297150194797415654679809283129729405603786947966099510200163199863036410798569971737068844345042333102914978320418817020341234781 false (.node 925475759235965603293910511019985991900424055489111771812531517317729130683351932978350932544150145489583862959475898866549420994821899363924848541848725205515406613757245119860803493754523497334615626697529927034022550407748416897710986465464441822719295940110682352857570497200004966154351677030456968946309965838623497830088540057235575135004220823301897307547972812830116537610551027810268595552856616112009326519838612589 true .nil (.node 101650930914307 true (.node 68786588675 true .nil .nil) .nil)) (.node 11689742184439296765607158786017872612546151627138888107198734626891345799717780777640671445093618731796460941150082525734175487034995017899678314670841089148233934925705196125293133648213191650623262684708408026882154800519373315384074441493739773760419085498244406072612299899175607124310504583607881079829628084529228670124043695869699440983989533752176285719702313292671511830566054679553498587673086629021981605216237066826364078929092929231918254439152823010766048610826656700555740966160934015 false (.node 83157008359604523870249983511126033103865881695938338514064385641688861001523989414968483030672662498466215216072796203795772960126795424336818171300395629364016479368575975431623560254550917541374585714476216390777631829237590752783073634746257011214074970545125519808607526421131638707616843 true .nil (.node 125018875393027 true (.node 68786588675 true .nil .nil) .nil)) (.node 1409777000614008094513034408475096693482481828705324704440007941193008361324841787943796749648568499265255079946884969452154866143253919530181672308813353638991515015458895113531846666640869620907041789056904291026322082120566719044511174690199415387834079461740635829963383048084728993556815761391758471186184773223064108528696302461280714863197236955927979046348224031354828517791594224308809818511852034572353893557106205503161061630237702239651374228596 true .nil (.node 611208100724866347572695524064354346991574474332908994674509272053633824616449668221775385777163366828515404707811051001661278125944603365768735278985999087355696971326695283447264495609241576788642481466421816923407524881924347580039282493262290515281485536820186995102707925572510244615268233123808657401845081349149032080740769962899891616259830600568779935970257554878670659529283451421249991959352736724925009116734446541953471125348201721650285443395196543186178521022551796581971825642584154938860837807783920656113734651516082002915622654401437776223785504140372589147724807275567629241007634448668811642886184063196985692350985316096116149657379642343479772692299102863744416184598284307634 true .nil (.node 3643186167796462206783808246313696280198243512716251222630886404919258153397729964003587649911849717319654764261498528664508991108656384955900634829429338462539908850423899668601688872930825136945836598420880035451392702974073863387589294619567023507723220696651889305812746193579307820974907884333562957 false (.node 17571883055566145412221390723632302517999251364059339618724647231262947028595120284791774482639897 true .nil (.node 156497110832131 true .nil .nil)) (.node 6642161133372418602396123619973546151579574695529629874609663107061738168966324105666818857739821204932447354658563740632292428691891939572560849115111253078143230798489358513715865529642474177734043141922181902769797168362397269195677862720739971611608274646692555574174938887383431192716607126246949874678870030593536869888178220722744592542148176289672083098796143611762452862943842134278007492196530846512627845220295871457831185846538465090549719765905046484552276325207395085962111719716200967464136539305618001888389 false (.node 75335182236953139710804961402432036674052044657284314543119 true .nil (.node 19513662513808122746264069363491144899410955 true (.node 309522793365457063020344327 true .nil .nil) .nil)) (.node 1617884144014705830633504313265936239308160622480485861442744991761625139018939288701823445288042387291410414002457345156954960929518940470011078213920072250451873702941485667322442828398639482923697904337502195859771270923710398785276233830814544137808370068674816013364649006057682386504066648428335491446877266120387009263001259830091766903638041224836832356253856685354151621745778534421265060731917557969849377898 true .nil (.node 234103832527126141331341093059104334618320271382783330235096885869903669390524869506564446962581783390616766539808531860830286169473704311312337296360714697614785583718060828175981997759679957868863002762194480427184255018321014315792998024407116623787973649479634221463088557132929559654678994664001284098743912297088690045531219187526175979476179409218337152053626468827586178137438880838592816554051679766321890961229443070164639217758810096910862581178976588046029961038615430040790754578295360768541302952335898463246360996131497873614881541367559615812098126693799870715800809362299065380853237440942447908702618742905446545371472683322532 true .nil .nil))))))))))) (.node 1809396421587416254408215152409930158816126267183980618233761925064269712403 false (.node 77531895053492391812102 false (.node 261841461890431425157508115822558142513025572360446149389813054073794886895941500137049111 false (.node 32713410624687250311492635082875109146304330702044377439599487529023685991248510760067352543738674767277579483708265660581453388917796268261323517831483228014743748108551644205 false (.node 501011283608896052102799174277111990520485796592487266562856275989658144629720726860487721774942722241810750134758772102471651304859081799007553028525324310805228408424977875443476529965700210217927007988305676707554158497224804309845181798194239467985830978 false (.node 67111938 true .nil (.node 1309539723781047431474341945953302756248322875880461 false (.node 212968064012165743025670040077301535874798103821762173901952204981898428780102970678672377804256231990801878304254047184201186539784250336400915099909018503359240971066686955472831767472557237569053040117569527801825009691584959981090608114449346567945550757410793399411268270872684618069179116140095906636822786931841862325588797743075204221851049447822750947507038047909979081176785262946182130207783963853929 false (.node 67111938 true .nil (.node 36152444018331872392237335262703551940043056089477210641140335980399199848677134565844563096642583142359644637373052075039 true .nil .nil)) (.node 15764470786 true (.node 68786588675 true .nil .nil) .nil)) .nil)) (.node 1137665 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814770705418 true (.node 309522793365457063020344327 true (.node 42312747132841149731111670886156902627148031923258529329688680261135254524558362742161230572860382364638042236481361544219680 true .nil .nil) (.node 474759615734320850521882843149107428285114011356044581282328662157538512071700 true .nil .nil)) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502847893772835788501066244812894965881190812736677088274 true .nil (.node 721806901091677575034889200164462351361289656717403451724084821166863222333645296987841336130584 true .nil .nil)) .nil) (.node 944873185115933646741749375752526834650631155159236948986773780341002029796440882197 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 6787361794 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339710694460409535361851555839587830221908251103597459746224394812891752383475934561307 false (.node 67111938 true .nil (.node 19513662513808122746264069467087131088440331 true (.node 309522793365457063020344327 true .nil .nil) .nil)) (.node 11265 true (.node 56546008661856279049513413796609181007545729512914772541082211178040921107 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 102856590568728787384358556736556866906425771139187903962657808 true (.node 309522793365457063020344327 true .nil .nil) (.node 2327033429091097057722326366320603431882543057953687829750804892573541597936156466084634633956748916917324969377627820026560736999344946044955408691674052133129257 true .nil (.node 539665442882975662054580883371685047641997974038491111532147489681254976141153318293511985234591688076873235716899953958646250223439201600150017993317015308860520876761466184672584723756313270053938 true .nil .nil))) .nil) (.node 3133039947406712048144704123748275716923022063199382820853377208314800489456564955423255538356952292429937691891450147796162793358548630558274154925094 true .nil (.node 639540461641643591413838468618641051463540159195650382273052006472662518047703337131594425536026163458205363384737883271923362393713356254864502822552597015985345922541321301563680517167 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 42130987592707 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339782795420795859490662893370356889326992732336549018069201391932712286968130242640923 false (.node 2140166642261579021469987952807919700575629329204076409716617164130099753602690391419096402968 true .nil (.node 129280036674563 true (.node 68786588675 true .nil .nil) .nil)) (.node 11265 true (.node 18057088548901149374938612534746505120932594686686029654110745764985381648525924759089934157307004442956197858206621920472799452429935847093613498236088072027664544221449711558398274891344042107596740065037396220840751785923341385676319741200707705972720140553177922399177742167958396142307463182350591503820583098336938200313001526408283475077687029320138156232674398 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 34570536328195 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814769566730 true (.node 309522793365457063020344327 true (.node 23261678737852224724244968983034782196256931694228398744888960161547446869028825600184526574665611574464480441238249394067215558507258915 true .nil .nil) (.node 31860578485006798090037364744826781939217439712267213995067244265708468237041217137686 false (.node 79371590560334961372497154004029711328800886998590216457104254630257431874642908427616328240452669890681169251357 true .nil (.node 18751271938 true (.node 68786588675 true .nil .nil) .nil)) (.node 748268324770739204 true (.node 68786588675 true .nil .nil) .nil))) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502847893772835788501066244812894965881190812736677088274 true (.node 309522793365457063020344327 true (.node 842601189939026222370728580026100015418067188975532077938450478097 true (.node 309522793365457063020344327 true (.node 12555736153409275745908594181379725358212216911434749398031 true .nil .nil) .nil) .nil) (.node 353818863547874132923793082962653811676069184550778613557941275713121244939300647138460992353895434687371382780496472872157449249 true .nil .nil)) (.node 721806901091677575034889200164462351361289656717403451724084821166863222333645296987841336130584 true .nil (.node 2071183185484642665422942249488179091396584289737613669288286683388478798783382949384243753809424064179658104131217298306079 true .nil .nil))) .nil) (.node 944873185115933646741749375752526834650631155159236948986773780341002029796440882197 true .nil (.node 2555458613419435231930011575636740123097961761966296946936335462871082286440297420704302257579440942486701224988 true .nil (.node 39647879295276780609693717500557117165174332899600769022516255303880311893208145291729054158378069650464757691684044910910890804477210081636428917376587741573192739245747694553674109861554227552706234932201859219126853596503020791352079086503251911966015044206341529668501611097361480 true .nil .nil)))) (.node 12836202763330164824159472278468846337472696389117174537231 false (.node 474138123816615360897820052654759319278277875882852685202105322126276326065172 false (.node 67111938 true .nil (.node 824742774787 false (.node 721806901091677575034889200164462351361289656717403451724084821166863222333645296987841336130584 true .nil (.node 2071183185484642665422942249488179091396584289737613669288286683388478798783382949384243753809424064179658104131217298306079 true .nil .nil)) .nil)) (.node 183164211053571 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 2361219770602574599943274652938816491572742146082658021016003173319933863248079293379213863193536061280472703592327822165385975984737250316571563030299450590775438378 false (.node 144324818482967521729301516164683997493689043144519030838387187517130325804474046989818156538357838874 false (.node 43753673458526268313762227115718168640631553717808718495899019457578778524101327422417558418047948346650982649658511507946528 false (.node 274272964167491416773876500508953553466982926170427866046827166165410094838466810614126557920568004718503377168147803577368974890484344635407526399820173073908341717634042310786806294583063463208110190096413497335763315150407464079355118550925777228791474430315384276037 false (.node 2316164805917750438684100772730352368346878804293580296041034299474980512956090077793513218273234932521952932089918179942011055048648820028047289733616602486447731062261225219610457317442418006793975858136751002622377129341540412478157396240904383734076324347581774462755243533793238114268707764507432904415445152651102607956661650952421783691768586991313943966813 true .nil (.node 2837505 true (.node 68786588675 true .nil .nil) .nil)) (.node 13583143938 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 9723806722 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 41543446089725120676768619769766921 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil) .nil)) (.node 7072611330 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814770416650 true (.node 309522793365457063020344327 true .nil (.node 9807583678804300682416353328777090859053747197043742476041511559665332207611613916786072324409104475620469651181934589308080435633922449825533794118880643968703210821500803126490808821615645637479475 true .nil (.node 1298916129598530564 true .nil .nil))) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502847893772835788501066244812894965881190812736677088274 true (.node 309522793365457063020344327 true .nil .nil) (.node 721806901091677575034889200164462351361289656717403451724084821166863222333645296987841336130584 true .nil (.node 2071183185484642665422942249488179091396584289737613669288286683388478798783382949384243753809424064179658104131217298306079 true .nil .nil))) .nil) (.node 944873185115933646741749375752526834650631155159236948986773780341002029796440882197 true .nil (.node 2555458613419435231930011575636740123097961761966296946936335462871082286440297420704302257579440942486701224988 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 87133708722936152680188549144431573834316740618457216124993017162768015408509765084782166740258740972267142644637756552911974153203347468042531354497713443425287026014696758312479317918745848988228646334763959118516573822257836338793645505672037657195937853662293399695525601237248384072035889905182362089900196927548030156122547094644529090406123332923885488863752326920516518756565014879688812365735287313142799061215952784068759605420520537737271284828835783012021385990857595474452838081435166702792139603216604946830879915513889001240307795767315141381803424626194172060019598944346490345840401656217352187106429454820610852374021350080570480403862614536801930956838887360695370927 false (.node 67111938 true .nil (.node 70768932644998956197977113554267667889616019911932582938849518617880468268924490735416252778399219121930014929952556950064010999600621694691975977098121761690610991417216836719491060541873078729592996626371494557805972678841658224543446876242966009926623430538332456421768483048142332185562993745161552723354253385570371313129797922891662355614073932727958055452755697427872396664624512417632809849173885487174513770328235456086928299677359258823411092232490493692349560 true .nil .nil)) .nil))))
def atlas42Trie_13 : WordTrie := (.node 1163038499246028782727223672933594269900770691494189573806019388700916485281362335175149942428664059332103584984423341636480684642261316643 false (.node 77531895053492391980038 false (.node 261841461890431425157508115822558142513025572360446149389813054073794886895941500137309207 false (.node 32713410624687250311492635082875109146304330702044377439599487529023685991248510760067352543738674767277579483708265660581453388917796268261323517831483228014743748108552035373 false (.node 25159190382317679167402946767793895939028522118323484554601814848193313766120343777430526384229528771374214553890491139830116677337476420371310165150416665016423182538237468251922116365199477470922510083683838639283004816193425568181214631393006062107081000783549246031887814002130758677777098496907195444277007240273 true .nil (.node 1610753 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814771725322 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 9388221442 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339710694460409535361851555839587830221908251103597459746224394812891752383475934561307 false (.node 67111938 true .nil (.node 19513662513808122746264069467087131089460235 true (.node 309522793365457063020344327 true .nil .nil) .nil)) (.node 11265 true (.node 56546008661856279049513413796609181007545729512914772541082211178040921107 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 56151891870723 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339782795420795859490662893370356889326992732336549018069201391932712286968130243339291 false (.node 2140166642261579021469987952807919700575629329204076409716617164130099753602690391419096402968 true .nil (.node 184813730192387 true .nil .nil)) (.node 11265 true (.node 18057088548901149374938612534746505120932594686686029654110745764985381648525924759089934157307004442956197858206621920472799452429935847093613498236088072027664544221449711558398274891344042107596740065037396220840751785923341385676319741200707705972720140553177922399177742167958396142307463182350591503820583098336938200313001526408283475077687029320138156232674398 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 42680810523651 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814770039818 true (.node 309522793365457063020344327 true .nil (.node 31860578485006798090037364744826781939217439712267213995067244265708468237041217965078 false (.node 79371590560334961372497154004029711328800886998590216457104254630257431874642908427616328240452669890681169251357 true .nil (.node 27107587074 true .nil .nil)) (.node 1065818971962508292 true .nil .nil))) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502847893772835788501066244812894965881190812736677088274 true (.node 309522793365457063020344327 true (.node 842601189939026222370728580026100015418067188975532077938450478097 true .nil .nil) .nil) (.node 721806901091677575034889200164462351361289656717403451724084821166863222333645296987841336130584 true .nil (.node 2071183185484642665422942249488179091396584289737613669288286683388478798783382949384243753809424064179658104131217298306079 true .nil .nil))) .nil) (.node 944873185115933646741749375752526834650631155159236948986773780341002029796440882197 true .nil (.node 2555458613419435231930011575636740123097961761966296946936335462871082286440297420704302257579440942486701224988 true .nil (.node 39647879295276780609693717500557117165174332899600769022516255303880311893208145291729054158378069650464757691684044910910890804477210081636428917376587741573192739245747694553674109861554227552706234932201859219126853596503020791352079086503251911966015044206341529668501611097361480 true .nil .nil)))) (.node 1595935475367901033793766689303481363306215475632586954509589024197167397258350377329287284722302253096112146439061841186524022277658329451858981 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 1445186667591214427200321378750930997091630801242609450604156092235957272442175144942404229440904296458866026787182041057979408265997757168321506948478786532409011484853790212761582558185720300919167066664266217476498977463438394 false (.node 144324818482967521729301516164683997493689043144519030838387187517130325804474046989818156538358240282 false (.node 43753673458526268313762227115718168640631553717808718495899019457578778524101327422417558418047948346650982649658511508532256 false (.node 2246844122460089686211596292169347510001524131188145078655608145227039496916720112550924762485293094653979665761466806905806642302847751253258456267326857821457135350858074609965517165224455890600838677269819370174573077712137945738077131169183967058259758533143636649905222 true .nil (.node 19405696002 true (.node 68786588675 true .nil .nil) .nil)) (.node 13633483778 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 9774144514 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814771274762 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 9239220510593521765842512121344824165906879977583017935393996312332123461158669861344023053263302083610 false (.node 144324818482967521729301516164683997493689043144519030838387187517130325804474046989818156538357568538 false (.node 43753673458526268313762227115718168640631553717808718495899019457578778524101327422417558418047948346650982649658511507545120 false (.node 274272964167491416773876500508953553466982926170427866046827166165410094838466810614126557920568004718503377168147803577368974890484344635407526399820173073908341717634042310786806294583063463208110190096413497335763315150407464079355118550925777228791474430315383565381 false (.node 282734961659881645347180270108685591839218604039743688481571569760129457147960214574403469027494498598871207530507590324952521368243264163579991422560620420708951545686184719190729653008107666844967756120208862624801895671574757382587572783313523405038613811960665827973052189183744886995691865784598743214776019610730298822834674188528049767061595091712070748 false (.node 538101153868469805945380012036839783028567516992435873981044095827029229996072016775834150287517008574915064973019851131964475648784223913765359123944565441651567985278298315792750962535479347651386911890478160945864912265416440215183439938149457523855730875092967806650334518179002471854477786466679208557369998646457985508472600668657765833288684725727325382654785794607315096754470950041193923162844456599707154046605719512224308617026044139199673896091864847137148429840553286778513444570056073030371843620559142521531149447 true .nil (.node 2814977 true (.node 68786588675 true .nil .nil) .nil)) (.node 1979393 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814772503562 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 9673466882 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 14353365326583219957982509525665705220800807136009168548077124023711008283605954609945022880827915384117262926831156788805710537151037487117982867232351747342823676649410878575825586282673734705744947 true .nil (.node 11265 true (.node 18057088548901149374938612534746505120932594686686029654110745764985381648525924759089934157307004442956197858206621920472799452429935847093613498236088072027664544221449711558398274891344042107596740065037396220840751785923341385676319741200707705972720140553177922399177742167958396142307463182350591503820583098336938200313001526408283475077687029320138156232674398 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 7022273538 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 5797278087422117190874040877999265906064404784138055129436051086112755768787735098232488342359958830290949777021297130522778375645578451651259339342721428290384016801944620 true .nil (.node 11265 true (.node 41543446089725120676768619769766921 true (.node 309522793365457063020344327 true (.node 41543446089725120676771093989735433 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 5277178882 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814769830922 true (.node 309522793365457063020344327 true .nil (.node 31860578485006798090037364744826781939217439712267213995067244265708468237041217561622 false (.node 79371590560334961372497154004029711328800886998590216457104254630257431874642908427616328240452669890681169251357 true .nil (.node 23147557890 true .nil .nil)) (.node 908171266344297476 true (.node 68786588675 true .nil .nil) .nil))) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502847893772835788501066244812894965881190812736677088274 true (.node 309522793365457063020344327 true (.node 842601189939026222370728580026100015418067188975532077938450478097 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil) (.node 721806901091677575034889200164462351361289656717403451724084821166863222333645296987841336130584 true .nil (.node 2071183185484642665422942249488179091396584289737613669288286683388478798783382949384243753809424064179658104131217298306079 true .nil .nil))) .nil) (.node 944873185115933646741749375752526834650631155159236948986773780341002029796440882197 true .nil (.node 2555458613419435231930011575636740123097961761966296946936335462871082286440297420704302257579440942486701224988 true .nil (.node 39647879295276780609693717500557117165174332899600769022516255303880311893208145291729054158378069650464757691684044910910890804477210081636428917376587741573192739245747694553674109861554227552706234932201859219126853596503020791352079086503251911966015044206341529668501611097361480 true .nil .nil)))) (.node 23781291773436978962924580116621872235927216345557375169054086839107093994903602737972610201000938414797078857912400144819552887368582179 false (.node 67111938 true .nil (.node 6881405762081427456251959881027804602398561154171020783156945250033452852457742393172886337983556681677851 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 660261811148621425817566306281069302262070515051379124406691228346411204766962852131151550972589655150641765993040342087442304956011785597675633068503250507515308943740726342122047328030038830879556659 false (.node 77531895053492392240134 false (.node 261841461890431425157508115822558142513025572360446149389813054073794886895941500137700375 false (.node 32713410624687250311492635082875109146304330702044377439599487529023685991248510760067352543738674767277579483708265660581453388917796268261323517831483228014743748108552612909 false (.node 501011283608896052102799174277111990520485796592487266562856275989658144629720726860487721774942722241810750134758772102471651304859081799007553028525324310805228408424977875443476529965700210217927007988305676707554158497224804309845181798194239467985830978 false (.node 67111938 true .nil (.node 70768932644998956197977113554267667889616019967049290106743693949692417105179259922041986407000906216428792360612630103889959043366754279509431697115081645765281584802044843102464446094584926051046729078742273649537029365658142715967084859949484169565766568604123477348704077807358691487307739558655468561128771512730921891982757723651883209684000439810298432302604385139368958649391386446013790919432982414025313847240816165609354855115101522669778427498773148451474552 true .nil .nil)) (.node 2309121 true (.node 68786588675 true .nil .nil) .nil)) (.node 13264335874 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 115444960345719855281593630793889176892901686849027305514417130643789171836854847424980658057424362339745906297885 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 77458134580227 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 14353365326583219957982509525665705220800807136009168548077124023711008283605954609945022880827915388337973309810875111618273428542072465572927003409097620758177893706117056718371313128046818492419123 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 56701714801667 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814770738186 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502847893772835788501066244812894965881190812736677088274 true .nil (.node 721806901091677575034889200164462351361289656717403451724084821166863222333645296987841336130584 true .nil .nil)) .nil) (.node 944873185115933646741749375752526834650631155159236948986773780341002029796440882197 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 799190700758697105411555994080543062308961147215032396013433233501583653909724295520327164537066299460907334901173968304131784109996070963943786449768992551681659347101507032196801056770346334410798570681840059297524188664758944742726369878852365879805527035194762591995215316456537788361802 false (.node 144324818482967521729301516164683997493689043144519030838387187517130325804474046989818156538358826010 false (.node 2936259321628648980695778627845842841633207812557119667555571854512008017260036704210490479088834911074425650102292695326138845572130 true .nil (.node 19456035842 true (.node 68786588675 true .nil .nil) .nil)) (.node 13683821570 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814772569098 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 346411003693427706274332663640339764069415406609350816250387260333179176517595703903610262336327583558994245146367903601015296104516014203576794563043534853825232644489741983990648644966876698211381345427447340611499913999269506894697614093231706940150839713414211 false (.node 77531895053492392631302 false (.node 261841461890431425157508115822558142513025572360446149389813054073794886895941500138277911 false (.node 32713410624687250311492635082875109146304330702044377439599487529023685991248510760067352543738674767277579483708265660581453388917796268261323517831483228014743748108553440301 false (.node 33622298094174834350703663805875006884608570537456891393498469276936433834448258616861617494264469754715452744531508109831764111273210659614473211164094109729721803749928294446145206136660100072286273941014119248595219795224703769856014166350292662040493480667515972 true .nil (.node 3329025 true .nil .nil)) (.node 18986193922 true (.node 68786588675 true .nil .nil) .nil)) (.node 109211264705539 true (.node 68786588675 true .nil .nil) .nil)) (.node 78007957511171 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814771758090 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 16769364540419 false (.node 2535610723249824260056460299272 true .nil (.node 306177 true (.node 309522793365457063020344327 true .nil (.node 186361245526801412 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 7695160512841828855588887492787696893640435290618701472526061990424223732481792442550018966028548434817547893769894788366416030368066653970752734504971946460390566165115967216963984254307688430262481348649681882520469920364962934988411127175671632208372657577473088866610685630349710212697652726994640655470018269633397974275187169214626530031360648190265390037860133970944694338498088335229887965448595624971641187436812521910953301482446001567017140208507003225566378839082280527791228 true (.node 309522793365457063020344327 true (.node 42312747132841149731111670886156902627148031923258529329688680261135254524558362742161230572860382364638042236481361544219680 true .nil .nil) (.node 42577914908924420332491873638679561 false (.node 1122581694080727394086196443474770138771117415756813 false (.node 79371590560334961372497154004029711328800886998590216457104254630257431874642908427616328240452669890681169251357 true .nil (.node 29976908802 true .nil .nil)) (.node 19513662513808122746264069363491145805364235 true (.node 309522793365457063020344327 true (.node 42312747132841149731114050614945431909753849164970802306894729363258981327953331644338060523758610983702316105027925028375584 true .nil .nil) (.node 1177827603495043676571489009334161629711575001008415585934769931010266034372820056059890836240674183973915 true .nil .nil)) .nil)) (.node 985868669364896772 true (.node 68786588675 true .nil .nil) .nil))) (.node 4178211984393059260348157622038065269550226638462552074670021139347039251561424709970236236945098582357563860125811762166524997228508633956427670078178390810004409178858459826317854344732544307899248825234853702219699879466844574255111646064033777202855128449041338255146585864001748123873979564054392894513799030286509689036084209136855650568880901630470556857671417984453987752450310471011631452762963747944 true (.node 309522793365457063020344327 true (.node 42312747132841149731111670886156902627148031923258529329688680261135254524558362742161230572860382364638042236481361544219680 true .nil .nil) (.node 42577914908924420332491873638679561 false (.node 1122581694080727394086196443474770138771117414839309 false (.node 79371590560334961372497154004029711328800886998590216457104254630257431874642908427616328240452669890681169251357 true .nil (.node 20731286530 true (.node 68786588675 true .nil .nil) .nil)) (.node 19513662513808122746264069363491145804446731 true (.node 309522793365457063020344327 true (.node 42312747132841149731114050614945431909753849164970802306894729363258981327953331644338060523758610983702316105027925028375584 true .nil .nil) (.node 1177827603495043676571489009334161629711575001008415585934769931010266034372820056059890836240674183973915 true .nil (.node 1392379155424953348 true .nil .nil))) .nil)) (.node 704351355298415620 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil))) (.node 36175188376339239590336033350545666722205071285610345379919234129486984301258963556686206135520201463827962898028393061550178455969902574306880719551659782755882147456401084109227503992973127045627051909060322429478059615045103552430440069029345184399318966275105970732609059322738512603248081599674515448746619428190047314 true (.node 309522793365457063020344327 true (.node 1532682635914218230701996359481552227528357614268187662 false (.node 41415954425076973791030554503422450224348946887545603118326613236755474 false (.node 17571883055566145412221390723632302517999251364059339618724647231262947028595120284802908665508889 true .nil (.node 165294563007491 true .nil .nil)) (.node 48313488277890559767012453300038048902233640378974643521427350271036434 true .nil .nil)) .nil) (.node 42577914908924420332491873638679561 false (.node 1122581694080727394086196443474770138771117414208525 false (.node 79371590560334961372497154004029711328800886998590216457104254630257431874642908427616328240452669890681169251357 true .nil (.node 14573130754 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814772833290 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 19513662513808122746264069363491145803815947 true (.node 309522793365457063020344327 true (.node 42312747132841149731114050614945431909753849164970802306894729363258981327953331644338060523758610983702316105027925028375584 true .nil .nil) (.node 1177827603495043676571489009334161629711575001008415585934769931010266034372820056059890836240674183973915 true .nil (.node 979112307716932612 true (.node 68786588675 true .nil .nil) .nil))) .nil)) (.node 511794429486883844 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil))) (.node 114522451007012091424034657287 false (.node 2535610723249824260056460299272 true .nil (.node 414721 true (.node 309522793365457063020344327 true .nil (.node 238157864542641156 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) .nil)) (.node 4596266474802645546877559056373386819341210974126387908009658279532513348930351642918035501079625570191084818286441416910341177341608671714315623905793870082477591324576094317447983827584954373286603543427142890932667743270951994 true (.node 309522793365457063020344327 true (.node 1532682635914218230701996359481552227528357614268187662 false (.node 41415954425076973791030554503422450224348946887545603118326613236149266 false (.node 261841461890431425157508115822558142513025572360446149389813054073794886895941500138394647 false (.node 936876223726036121381400846619818917263594544831046872455548909067475662087564348308156018311574497723230979306842569869938022669793044631863663805008193861955748385994148587617673566189925821816722659056037958199752781886896354693675974719666002499276743914199609785895005318554017535432071164264277665021571376880305611426970244866748577508788811591864491099027259809877566912862237481686882287256443169074950157207980739693 true .nil (.node 20110441474 true (.node 68786588675 true .nil .nil) .nil)) (.node 116221607771139 true (.node 68786588675 true .nil .nil) .nil)) (.node 48313488277890559767012453300038048902233640378974643521427350271036434 true .nil .nil)) .nil) (.node 42577914908924420332491873638679561 false (.node 1122581694080727394086196443474770138771117413790733 false (.node 79371590560334961372497154004029711328800886998590216457104254630257431874642908427616328240452669890681169251357 true .nil (.node 10378195970 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814771457034 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19513662513808122746264069363491145803398155 true (.node 309522793365457063020344327 true (.node 42312747132841149731114050614945431909753849164970802306894729363258981327953331644338060523758610983702316105027925028375584 true .nil .nil) .nil) .nil)) .nil)) .nil))))))))))))
def atlas42Trie_14 : WordTrie := (.node 4596266474802645546877559056373386819341210974126387908009658279532513348930351642918035501079625570191084818286441416910341177341608671714315623905793870082477591324576094317447983827584954373286603543427142890932667743270951994 false (.node 474759615734320850521882843149107428285114011356044581282328662157538509224980 false (.node 1177827603495043676571489009334161629711575001008415585934769931010266034372820056059890836240674183973915 true .nil (.node 697594993650451460 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 381170933409285124 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 42312747132841149731111670886156902627148031923258529329688680261135254524558362742161230572860382364638042236481361544219680 true .nil .nil) .nil)) .nil) .nil)) (.node 9012465302284607104319615778557241541882865719481896534164347663699392651153666613684289687280273026224722796474980827367193632 true (.node 309522793365457063020344327 true (.node 1532682635914218230701996359481552227528357614268187662 false (.node 41415954425076973791030554503422450224348946887545603118326613235733522 false (.node 261841461890431425157508115822558142513025572360446149389813054073794886895941500137788439 false (.node 487467804918993269078323767824100094233517806262439153188459389344210713971384029985477813239971917380058459694806719729050769643442351967209684934181494593798524597291 false (.node 7466520151505217929179758666495851697703977726973192695965260610531763273051037226260721950640720357715438128094510851003827914095618251035664446257106976884523232935389462947667547927148328426832353720054028359749466070780152413364569797891660448832 false (.node 67111938 true .nil (.node 15713859690124944145756450087751436381825718704661083070662041799871664378863813943350747072968984315369506591896055279428834984627406736545094671394642050449046807942760488729385573922975675968148914451731035234386805168309936643611583451676048399070639778463503130912572983052709733925830380081997088922102618340232401437899306469310611174357721135380899727737732771448888160184310848654180433537899566416781469036539448998245471811398137071745623919732 true .nil .nil)) (.node 164332372878339 true .nil .nil)) (.node 14120090626 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 115444960345719855281593630793889176892901686849027305514417130643789171836854847424980658057424362339745906297885 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 83093853197315 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 14353365326583219957982509525665705220800807136009168548077124023711008283605954609945022880827915390098026627409705019511771314425783408005555529830979503194540178551626110761619126346967578128157747 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 48313488277890559767012453300038048902233640378974643521427350271036434 true .nil .nil)) .nil) (.node 42577914908924420332491873638679561 false (.node 1122581694080727394086196443474770138771117413506061 false (.node 79371590560334961372497154004029711328800886998590216457104254630257431874642908427616328240452669890681169251357 true .nil (.node 7508874242 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814770539530 true (.node 309522793365457063020344327 true (.node 42312747132841149731111670886156902627148031923258529329688680261135254524558362742161230572860382364638042236481361544219680 true .nil .nil) (.node 474759615734320850521882843149107428285114011356044581282328662157538511780884 true (.node 309522793365457063020344327 true .nil .nil) (.node 1384496893886919684 true .nil .nil))) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502847893772835788501066244812894965881190812736677088274 true (.node 309522793365457063020344327 true .nil .nil) (.node 721806901091677575034889200164462351361289656717403451724084821166863222333645296987841336130584 true .nil (.node 2071183185484642665422942249488179091396584289737613669288286683388478798783382949384243753809424064179658104131217298306079 true .nil (.node 116450939846190463290853524898621749882766104150323747914884164372804300275366889905927321467788202888169763781969354655722911813223684769026717636157525872309620079067158441080713795138182552545496125097292156555307308414358704360507 true .nil .nil)))) .nil) (.node 944873185115933646741749375752526834650631155159236948986773780341002029796440882197 true .nil (.node 2555458613419435231930011575636740123097961761966296946936335462871082286440297420704302257579440942486701224988 true .nil (.node 1919250709997631841812676416084775740832843470505871538260937721375450887739919857752926341890206474288929787104643446848076973230194444352966998627002879436321833 true .nil .nil)))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19513662513808122746264069363491145803113483 true (.node 309522793365457063020344327 true (.node 42312747132841149731114050614945431909753849164970802306894729363258981327953331644338060523758610983702316105027925028375584 true .nil .nil) (.node 1177827603495043676571489009334161629711575001008415585934769931010266034372820056059890836240674183973915 true .nil (.node 505038067838919684 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 42312747132841149731114050614945431909753849164970802306894729363258981327953331644338060523758610983702316105027925028375584 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 301219118815390724 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 42312747132841149731111670886156902627148031923258529329688680261135254524558362742161230572860382364638042236481361544219680 true .nil .nil) .nil)) .nil) .nil))) (.node 240970621042220036 true (.node 309522793365457063020344327 true (.node 1532682635914218230701996359481552227528357614268187662 false (.node 41415954425076973791030554503422450224348946887545603118326613235450898 false (.node 261841461890431425157508115822558142513025572360446149389813054073794886895941500137372695 false (.node 487467804918993269078323767824100094233517806262439153188459389344210713971384029985477813239971917380058459694806719729050769643442351967209684934181494593798523991083 false (.node 7466520151505217929179758666495851697703977726973192695965260610531763273051037226260721950640720357715438128094510851003827914095618251035664446257106976884523232935389462947667547927148328426832353720054028359749466070780152413364569797891660448832 false (.node 67111938 true .nil (.node 1309539723781047431474341945953302756248324218895373 false (.node 3202767175707940245582144694623280503549383237265832020898451668451622990913915978711459662442281350928445821222042594233266278516565406103048745652609165931075441592808386407872923306468040966077199398678667284661397924635569588587816777076452489721721260111022233259023311360494940642358300188009138173776225324793166547125705073465001837598787940569616018904951518679135522442360188307838487700180071 true .nil (.node 24020104194 true .nil .nil)) .nil)) (.node 115259417641987 true (.node 1025 false (.node 67111938 true .nil (.node 1016542056878274539973766812715693346868002136694442887956252008289318581758261521573059960815633601929877374829809422070139088911053923120545096236640577055493358931895359586371144502498012723684302164525804287039680159418485156132613407091329040786032798942821676636624763351993416 true .nil .nil)) .nil) .nil)) (.node 10076175362 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339710694460409535361851555839587830221908251103597459746224394812891752383475934561307 false (.node 67111938 true .nil (.node 19513662513808122746264069467087131089681419 true (.node 309522793365457063020344327 true .nil .nil) .nil)) (.node 11265 true (.node 56546008661856279049513413796609181007545729512914772541082211178040921107 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 59863263792131 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 1720263963128922213339782795420795859490662893370356889326992732336549018069201391932712286968130243480603 false (.node 2140166642261579021469987952807919700575629329204076409716617164130099753602690391419096402968 true .nil (.node 196910170313731 true .nil .nil)) (.node 11265 true (.node 17089982466867630711748824730543183051835918924262635760199821367321528886778008429406170652869657 false (.node 4612249037108675589 false (.node 67111938 true .nil (.node 1016542056878274539973766812715693346868002136694442887956252008289318581758261521573059960815633601929877374829809422070139088911053923120545096236640577055493358931895359586371144502498012723684302164525804287039680159418485156132613407091329040786032798942821676636624763351993416 true .nil .nil)) (.node 20588608357122250581531963390099029021432739551304893931940462027924649163746092967433765218221606973649230810887958238912458763803184635917530975478547214952070820855554491038516376663573773835147671452254093772692850917739806712121761696435593539989015617 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 48313488277890559767012453300038048902233640378974643521427350271036434 true .nil .nil)) .nil) (.node 42577914908924420332491873638679561 false (.node 1122581694080727394086196443474770138771117413313549 false (.node 79371590560334961372497154004029711328800886998590216457104254630257431874642908427616328240452669890681169251357 true .nil (.node 5562432514 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814769908746 true (.node 309522793365457063020344327 true (.node 42312747132841149731111670886156902627148031923258529329688680261135254524558362742161230572860382364638042236481361544219680 true .nil .nil) (.node 474759615734320850521882843149107428285114011356044581282328662157538510652436 true (.node 309522793365457063020344327 true (.node 42312747132841149731114050614945431909753849164970802306894729363258981327953331644338060523758610983702316105027925028375584 true .nil .nil) (.node 1177827603495043676571489009334161629711575001008415585934769931010266034372820056059890836240674183973915 true .nil .nil)) (.node 971230046178898948 true (.node 68786588675 true .nil .nil) .nil))) (.node 11265 true (.node 3794738405031335018280096036721784656617322774861428028535220705829814394482500629 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 6902588947980502847893772835788501066244812894965881190812736677088274 true (.node 309522793365457063020344327 true (.node 842601189939026222370728580026100015418067188975532077938450478097 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil) (.node 721806901091677575034889200164462351361289656717403451724084821166863222333645296987841336130584 true .nil (.node 2071183185484642665422942249488179091396584289737613669288286683388478798783382949384243753809424064179658104131217298306079 true .nil (.node 116450939846190463290853524898621749882766104150323747914884164372804300275366889905927321467788202888169763781969354655722911813223684769026717636157525872309620079067158441080713795138182552545496125097292156555307308414358704360507 true .nil .nil)))) .nil) (.node 944873185115933646741749375752526834650631155159236948986773780341002029796440882197 true .nil (.node 2555458613419435231930011575636740123097961761966296946936335462871082286440297420704302257579440942486701224988 true .nil (.node 1919250709997631841812676416084775740832843470505871538260937721375450887739919857752926341890206474288929787104643446848076973230194444352966998627002879436321833 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 5165130265239398191470900848085360735949455256804272677206465697010688829405511525951055616832753456478535426430096903199 true .nil (.node 3009188762521867763563548058641184805718668597994002410854451481678438158129746283260775916430918354558593310463628177417461568511846251332771722848744816658802556931613807021827670139958371026669892270335595779531768821879441908723435881828853130139663669651473374365773290996544085516675585337325633698398837641202154528067288862411585981012912690746771120189077934725903176764374626404630557969409379431 true .nil .nil)) .nil) (.node 3268829440572394380543754627563923489946778041541271111296695064856680646463267876825875119742942299051373266799924147696414772335519322146119222369552634285501331034437245147804987815868568758682408229215426004490078882093960339153657241120921226899989918977831496999088864356558643467456509107822485233985766639291232959112170113584405365124808577343589809007653187392855598584124714361293924 true .nil .nil)) (.node 1177827603495043676571489009334161629711575001008415585934769931010266034372820056059890836240674183973915 true .nil .nil)) (.node 554874045907453052983551192057051490615732358530945130350406015302279819018448516898357793118373476966770356858671884756595887642112109980719081150417807396962579705333526702590915960995653065483253646659411495042742337987485246920068156 true .nil (.node 482415495646381297936432106352697332606751017405725488987269647949863577828560586482896383269136694435159878667985342593042508602310169880159372364633004942652486763104401144926724789683876241122303552296232251262047361546065262337368721820279878380036619766850 true .nil .nil)))))) (.node 23781291773436978962924580116621872235927216345557375514333128230789409334104840083558978373772466449454689080402496407007619203138061347 false (.node 67111938 true .nil (.node 6881405762081427456251959881027804602398561154171020783156945250033452852457742393172886337983556681677851 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19513662513808122746264069363491145802920971 true (.node 309522793365457063020344327 true (.node 42312747132841149731114050614945431909753849164970802306894729363258981327953331644338060523758610983702316105027925028375584 true .nil .nil) (.node 1177827603495043676571489009334161629711575001008415585934769931010266034372820056059890836240674183973915 true .nil (.node 374414571761320964 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 42312747132841149731114050614945431909753849164970802306894729363258981327953331644338060523758610983702316105027925028375584 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 258427774338415620 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true (.node 1532682635914218230701996359481552227528357614268187662 false (.node 41415954425076973791030554503422450224348946887545603118326613236788242 false (.node 17571883055566145412221390723632302517999251364059339618724647231262947028595120284806895032777753 true .nil (.node 168593584507907 true .nil .nil)) (.node 48313488277890559767012453300038048902233640378974643521427350271036434 true .nil .nil)) .nil) .nil)) .nil) .nil))) (.node 880366802810139694085986910569564499706057513696791755407165271545071341006397883413 false (.node 2913043882536029917606882417020458635030016001158831869382445426610397643791211474892235492968838924602561529173200300490661957387298 false (.node 147275873918758473078668944110330762700514999528628049073867944588543607357630230961270528537669847971705049092403819626010726878112201535409958018819207078733760686996779157283801247672867889 false (.node 3013231254501681608325285181760676277637533933510875450289454157487618369267658696383746701631940352743082059754021085833529667186895920646644118072174816838633841999405978773859858968812387820512361004129375913915300447289 false (.node 9196189237909318812354121264945316976812993852751721486 false (.node 4237055445845769582123825650424021535033113643583666225852214013395943046244315942847743158002408721448377960590042091171949211630021572651470603720136043249476359792747608955348392656054073477146764616363407154436195644117032576309296434525012134190419132366791574456123768555210081560700929454214030662226117296788284659611566387970103965549347210330 false (.node 67111938 true .nil (.node 49208156882138772622115293611010412662023817803125787942224014981872486942247777410168885708242092584003274170792218053035064359528362289625018388710137092680745 false (.node 4569387647645513890433215672890870447895472254881469186497690615917020692545169363948265911397867523925026930391083530090365141763323599842730693507558616659221557566124279684607058132051631741953431059285534691744466354654127902442753247500904593395753704785739966769655699652503299262605761206811891426882451163272454637554006561060585594290179084921514120258562835942281940008611155687399264092163512611810256808940289649034100311227544876224506401002741995706060244482348910582958253138447940117435462751734646371300919516909560494549231125492074284684610799106178603563414728077456437107476526661553331527600748629151 true .nil (.node 26134342658 true .nil .nil)) .nil)) (.node 1868801 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 510465093827497420315978519814772257802 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 159855923313116141537395256225719466420415740940 false (.node 63144307327836313417085620379223170773270219872911348855787210197421001100243315672116290043814900453057358454320601986172206146575212664499374162398031178955846441194887565237077274295929149197781557903607119115441283473425270785308911311759191040894353027074340085337258190686009098885169669425351883753640612652423081625741115043145786066008 false (.node 67111938 true .nil (.node 49208156882138772622115293611010412662023817803125787942224014981872486942247777410168885708242092584003274170792218053035064359528362289625018388710138988508201 false (.node 1027581751827365373149294074371692558020886563709587142951336575891204742968785825914671872360872873268217405065978536195994255103839984372820073962778345578762108790106113406346498015860721205286258579713217350605860732623105526553496125336077628611867077790584900844711056053729693162598951264097181799832431089300404804624445444959368534794525059636379980043417745741976878749205941994936896524070893087285338233222334342736248935300841952944561966207365606216300311089355809016710917547740121407271355352367970845346977162945520941717901097799896129879077655033271854300730393831684298184048144979856539 true .nil (.node 26151123970 true .nil .nil)) .nil)) (.node 125568731888643 true (.node 68786588675 true .nil .nil) .nil)) .nil)) (.node 9102963714 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 25633930610551271041328290063303686020622674223194898730981151663137215893820347289466756818535449 false (.node 67111938 true .nil (.node 733258677752893755169440710708654115528223183797684132191896661845929726097699663194550360862047859787989767950657279089615707986479435706511413885320231 true (.node 309522793365457063020344327 true .nil .nil) .nil)) (.node 11265 true (.node 842601189939026222370728580026100015418067188975532077938450478097 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 54777284197379 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 963238041643988892842414679111512469725564562413595403287352747521521205535186885330510904713022783219068304552525144555059447089280611202422839810670300240701242093272776781579710432341989147866677343552565 false (.node 31818870868424401194802723810081082110178528126831240783262898576248468792326007819286 true .nil (.node 179315299488771 true .nil .nil)) (.node 11265 true (.node 1532682635914218230701996359481552227528357614268187662 false (.node 147469710065030807670077162609000385988129204389500493715306259774620559034898468972482191321989690330717570778028650551422146112208432074166090433090947872800819100548800146098143750040663381629920276763188848907950287094385589255838828321711931857096810136185060336729175810460374490054578022619193504674208925656613424271600111614962752765706224123697777610214560772936240684641727148740637935836086668392 true .nil (.node 19513662513808122746264069363491145802318859 false (.node 309522793365457063053888519 true .nil (.node 228553078266745026449459219603049680908641331211168787865973926870345798815396457772496785683807356296553467107789202213822797298924363303945864832966544691345639526372753063913543806616567439616656177964768431447982505899631810023737068819913874016234219618582494151555650988209449550499066398834058967532531949431187114655365443470745133669194665049 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 37182295952387 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 19181584157976286486218619271905431695365484037619347639395392395755703052562900697860181045328586191150706083823183551042520201107662565823703663654 true (.node 309522793365457063020344327 true (.node 42312747132841149731111670886156902627148031923258529329688680261135254524558362742161230572860382364638042236481361544219680 true .nil .nil) (.node 42577914908924420332491873638679561 false (.node 345562272391623691002899076085997397026193928606347782065528630821088386175479412163857647624634041087025007900849762707023338620741419079587808359196227456951389226 true .nil (.node 19513662513808122746264069363491145805519883 true (.node 309522793365457063020344327 true .nil .nil) .nil)) (.node 1029785226470024196 true .nil .nil))) (.node 11265 true (.node 56546008661856279049513413796609181007545729512914772541082211178040921107 true (.node 309522793365457063020344327 true (.node 842601189939026222370728580026100015418067188975532077938450478097 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil))))
def atlas42Trie_15 : WordTrie := (.node 60174466485043155776648377240626252381778896307522126405219999703132506573341268021081823797220717797857353644121416499880505917090810249833235306708742471272560507802204876577311790 false (.node 1025 false (.node 309522793365457269254260743 false (.node 12788243126929134455263875372692121340057544720187356949411546489448898504457671812713012128383674292949711712729257653450053774984814419621580196902 true (.node 309522793365457063020344327 true .nil .nil) (.node 539665442882975662054580883371685047641997974038491111532147489681254976141153318293511985234591688076873235716899953958646250223439201600150017993317015308860520876761466184672584723756313270053938 true .nil (.node 1561730215524100758674156160969001523227779914518151036611657592555288748032039145455455535853766740011380070085858764303268701188686053363209844965297299022404907656628521953425715147792593257541582662617043926611106344219705 true .nil .nil))) (.node 639540461641643591413838468618641051463540159195650382273052006472662518047703337131594425536026163458205363384737883271923362393713356254864502822552597015985345922541321301563680517167 true .nil (.node 1804351196283524695966826211480226622266003616688826945767777488274306807652060429269724671433872462738473463812336144416915562512400947770566856718482422193667336586359770996546926313203215807533322818474800591926 true .nil (.node 1354111961559572863301356707865590466885648208854170659346097501133810062451108248039443195043428278097901064161435736118806590969680617257155154573431804135090499790038923879392233266296204055990731202388123462444039323861182910063362081603170105479350610744480835 true .nil .nil)))) (.node 353818863547874132923793082962653811676069183446644536140583542046005200240777206058499292814495823975892063964048920148103400481 true .nil .nil)) (.node 573682204353622130875528739281818700879102621717596587313010059105378220502815262812591941406493130935360951932250292669885846627101940669502240304917954754746808279177353221888602104879 false (.node 1627431141477509221912575959975413401407094481827540699548804407564606524905287372261604037465378286092304803065264747050449212889956028175522623760678432870261018323576277667932005536002332753727033167402120818563434689331183970313276 false (.node 1239135985964604077789932243691772715804962541102444209367996240283382847927868208512194201807270385302099812270295563396748497488003901009810241629189187725842244615682601562613599900224073492607095624722185975175762650806271892082438970129881158638210221686141573187837116813973648457 false (.node 25483151221318963687964984736990901856932096552820706880620984857638387192287804545484409212717464755195959680224979547255183582327120548784150058945886199811670911168750754841129503526206498818803040651549996346467490661909712071360144795911995927076090497741264893090206461771590115543694874446491580027587199501393 false (.node 9196189237909318812354121264945316976812993855621254158 false (.node 36050948809092962584271018615526900920750186860208675465699226149580291466262805374826133326480933257594680726474307311127730535705091435273070457656309263209243236431415300344534451083234845893216544052835247067679198589357337435063704096728268528665347034985453898460323265678444918676707487049504239934475128337378410218138239666664560188307007945427578790376872654535032464618513451535756750833485004115263830226317614603674477157784079043698 true .nil (.node 2618369 true (.node 68786588675 true .nil .nil) .nil)) (.node 159855923313116141537395256225719466423285273612 false (.node 537261584181449878275072894169463567526587458824504379325836961907649523288624127165629340330582658363393685576441563003258961941276168919104116254161119448044975866117261774235092390878503523132608410509574709544667467417740863921672847014780035479920580454628341229689470541264166783736039966149760559852875340601390443355795578317353895854403673467599083698217421746471498314245269845217324951584397094749196160322463655479641160813680 true .nil (.node 175878939726851 true .nil .nil)) .nil)) (.node 12526027778 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 25633930610551271041327668008905449787108278285546064044038611648225785432959749537681032809024537 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 73884168051715 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 14889878222123422311726753088159046847040395023146011996059382194497987587235582697567022320678012554675022929507976513090449535115267538842903087498519576466427160630065499680825579025566321365899536262472504554358762327731422683353730663783232203798332977180924957697258067971296467058493880375225162732290808506867572010613077016374787171932066148645416812684328198806972664929 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 46942038944771 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 10740463066117112861660530564057009567787012938994801591685480411747494737849049834446550197112932853615970456766005908599588477770526416715106995178553387290926140215398195533982908499422944464728818816708330709749250589807106522711447429376387406912 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 842601189939026222370728580026100015418067188975532077938450478097 true (.node 1025 false (.node 37783544111994295563270 true (.node 2049 false (.node 1532682635914218237015334964392526007506022506680372238 true (.node 309522793365457063020344327 true .nil .nil) (.node 6169420278969185016689786361751626646857874213008439996042271908182918381660336178156304885332288197373738656262248758342716653557333616528212678311077735618371739115307700793640930409017178622063968345662193188902602607340841877458533611816460370645728514971253328466482904322830241714840650 true .nil .nil)) .nil) (.node 7002412086873719798457086225824661288672397424901265299663586368296753447794477949054157034075186007440386767818508268202304380643806180909793266321033089969385121955831069168880455870933368878745328551357473695605836112730748779058050612960999612614762743671559652889375038678087 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 6045222068161331488218047506329622521967087374869219009201507913895303002874110067878363062786292093537699369890281366746194981880856499460153462439852542140608879800370320246514986859940832899280306164099710133167535625093943849110509152539334981909251172092072516794202213602375 false (.node 13560981215926879735073167827778634736588048542914537817990185765674432109324056483367889106919564881308259006976515181385061567324620803188678557033083435926552752469351890739404494978496256882897266223815411982155563986800170148998146186561311716434950548835319612433623256074195620109195171444071158297028266240876037199346772 false (.node 156157146303414474873355212464007797654761889233286888123959813287473236789415091399168487497497002071426259558221909210343935636831194656897512035188491952972389135566148418468356835758908944890214912910390271961895886543960350596344107620159055639731985897411698981711003841012119812908403570609395482302438024166396772169194903183973102296584444037341513802955469079647 false (.node 3230959840289784092287018782619187261969286562017877609805720832354048500484173364651333118468300651136401610913554302856726557718156658994318677551455239816663751678432846065282716372352072884651930130957527893378919498746879732663148955756941200452744635886713007769294890151714381404898490161261034217995589644212348641996960591188532252673282460325838591979849362488147493227818929026429552097756263 false (.node 9196189237909318812354121264945316976812993859816479758 false (.node 68681856945209827507358587395534308287144564930404258431300606089593659016715525067434099226927146546013327971290285546928691211671582280164949289902356202388220856683030920501937786017228001832286586759873346036645681483586692139041920928808252374346877001289816380019776946267099549138776258280079115781180695448333888975802026722007186771154759596052324009274559055850278746499766062684266628134075069617345127308290367915290549033166827764486951114570526269301868956431580005901245002603692161313026958946117043647155334 true .nil (.node 3738625 true .nil .nil)) (.node 590474697951866607892678660685769414998453346039715348808828532100917845165088884903093820629461646299853081770616786498281068604154314538449268242050416582557828989355906606281364456117181905866662511657245506191802184803925687049254531173897461655453514645943456316161642227201799029312624821035690260156138523273599973830931747712850395260576684297937517215335933480576218608052986774909486231195313080005042323966002465265907782551333899032147147686735488581510522419352677621972176271456848013756530687094393758786369930231487413800939137809324415433113078928 true .nil .nil)) (.node 17677382658 true (.node 68786588675 true .nil .nil) .nil)) (.node 101925909492739 true (.node 68786588675 true .nil .nil) .nil)) (.node 62887289930755 true (.node 1025 false (.node 67111938 true .nil (.node 14337 false (.node 89615194800833990591080793012231370042104000007463770280472314481170616423083147975925829045468615067555072444502248956310417337456976740737447816229288941608354672916124096964632473065960927066036895973993927795878687890634216103007690720603624450790457472490063421642829329094902804326275024661803793004819873652165299088899387872405676321880 true (.node 309522793365457063020344327 true .nil .nil) (.node 11265 true (.node 12555736153409275745908594181379725358212216911434749398031 true (.node 309522793365457063020344327 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 28023761533479094897543725102852504961845960702902023664499601991520587216900055049642451078270194004897390512368559789185044510763254681793383605700367875512331919803721145342346051671208722549438948729641022454363810024474872617201873084546992556248483519818299709905706216217365658658900202571 false (.node 147275873918758473078668944110330762700514999528628049073867944588543607357630230961270528537669847971705049092403819626010726878112201535409958018819207078733760686996779157283801247673257009 false (.node 275240150756928644072334606609093220364150893144994127105343585242625123309961908505147746597624358401515203014239045889726437372974966385195884515497023127928854716279501406504346933755711724153188186464069101606415584287446591268658260621876687742331609493667657346117 false (.node 6679795322953143187035759925834717588748244971032365375337773961511729478265297413799574488931850192928998677349348779161283772500770499934998781834880448399059049889511638552440389306010689922942998831458483183824487368058741859624621545297286432527896170572208448890957641560947842280889064618149576643199466003291159259657790888269194824525226277005271638712435779747324664871044617000553248112265382876718787341131711315490964472800139742011873764715380684769919045340068790950354068359644777418872458907135479700339802878456186027123099596436248028884552689684429113192411638985681124762797165465210947369040812478194599045860860325015960866668407661019542266504832988474363112937844416311601431292391215610751324960298138341578656192365798577347159701509234389914599029680135978820683464316399332374739998302814242799979156008604454829453985657207510819345825172519631717837127865810952517815964945735568097355621478501599815408104426769416172638172479793902531582541771897658505254896015175732349135055881090552449010454594909336217171053783050172382431229977521283393403946772492343021053110167376235804 true .nil (.node 151136186223619 true .nil .nil)) (.node 12945519618 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 75808632218627 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 1007267333906879924723250073969238557323247761914110352072962617449287279210892244707222762854977658472221152183402247776309226948975070364867972283578061584681162137869449569898556195427776240188465002591348379299059429609954361805454259297150194797415654679809283129729405603786947966099510200163199863036410798569971737068844345042333102914978320418817020341038173 false (.node 1683430599288777745266835174370473381532836457134384130427009071932350945068450406285321028088492576879769081569021907610566669963776620286671183824816990100799387826113607152111951097603238844994149306689960079955240053837312037826834032722152991159817785847027484765672071256994977313578331954032286319391114313182012661545902192405693449718463345240346638652314091473872606980167895067661936255813737472839093354 false (.node 19799001449169249401429207244994827169191201066572214286957059936014613216608984859454760373514428863518862000424851314574396206618679321789776497961056202237130044521239116860135103486691540242220865818120226892784114332623378907074459501732584577474304230533993296029162856278687889305536446528968249791760899198189659506043453321592466310948406736985308022028181813840594381062816580978191205564226119812946017512779411282197846755938718790024826780683381 true .nil (.node 144125809591299 true .nil .nil)) (.node 86392774038531 true (.node 1025 false (.node 67111938 true .nil (.node 117451778 true .nil .nil)) .nil) .nil)) (.node 11689742184439296765607158786017872612546151627138888107198734626891345799717780777640671445093618731796460941150082525734175487034995017899678314670841089148233934925705196125293133648213191650623262684708408026882154800519373315384074441493739773760419085498244406072612299899175607124310504583607881079829628084529228670124043695869699440983989533752176285719702313292671511830566054679553498587673086629021981605216237066826364078929092929231918254439152823010766048610826656700555740966160706687 false (.node 83157008359604523870249983511126033103865881695938338514064385641688861001523989414968483030672662498466215216072796203795772960126795424336818171300395629364016479368575975431623560254550917541374585714476216390777631829237590752783073634746257011214074970545125519808607526421107858161034315 true (.node 68786588675 true .nil .nil) (.node 103850373659651 true (.node 68786588675 true .nil .nil) .nil)) (.node 2564369425479541122536892377820725766437102408791042224838762087880256078869646058490246559174135653420771777649651939013265048094133670984195618637046852452825105529807651898466877658649299739239798853408327506306381259711209566457020945909242828543636423022218215610270604971601149361152812637359163038465676023812309919828651441023395300113765619163910703803318436314575280480842764926471881733071953994244456941591317819080652155444545391729 false (.node 1714398524568750333365736444338254574349936491725227488036626254418089693976515649160016799493382052897854580757850981561771852033129589574086914096972725066400747935137951656133201306094339299252031133065190263356175233423143463309254332243106504263741325777005982970829598653985403155556496269394637308417487192062268724447971488846276032991145063843382389109882253686078748636294957068995373466229475833102997351061100019728291160251394518367503038135508316830911745531067533365756647191711101753748609 true .nil (.node 120757663761411 true (.node 68786588675 true .nil .nil) .nil)) (.node 1111781058579920404686518893985256630897446437907836288422021010871747102312746698265573988059556298737362166698969396751019809245816947378932555291587048645589124082701701415221149537700042086341713877966725371012958066570580463267177551630561157281193091943023659032592527956826434537315923504363688439119587349249102830218800172520604776975705736914403641887420703924142200156946789232135870392011116085495677924185173554254931279729768360487742548581800650105262645449370305498781766483521249310686218155402064295514926442868301968706720113285703405883803107834210773197169555364372295351569860275865119204614322705425724026449372077542823019302263455105900865915268330541700823645359 false (.node 10479528693903944729907412176938204187752934576939714048094034251374434351340654008254367740555226652419063138721414187017318569876858033187261797107827720837118458253786217218808047194414957171020927521275224948013884232238065189562375615482617723295206838039319658972582244069959970876175499677140318544048720232211434353541485747266417901679573119417562571356661425455505177697 true .nil (.node 146050273758211 true .nil .nil)) (.node 3643186167796462206783808246313696280198243512716251222630886404919258153397729964003587649911849717319654764261498528664508991108656384955900634829429338462539908850423899668601688872930825136945836598420880035451392702974073863387589294619567023507723220696651889305812746193579307820974907884333233229 false (.node 261841461890431425157508115822558142513025572360446149389813054073794886895941500138652695 false (.node 267988259837437954551747666598912894126525077111147539985199001837762035640307800146471752038307223693537931130538112291483266162014587029596762258075510603896780784505274450680878 true .nil (.node 22811968514 true .nil .nil)) (.node 131754323772419 true (.node 68786588675 true .nil .nil) .nil)) (.node 6642161133372418602396123619973546151579574695529629874609663107061738168966324105666818857739821204932447354658563740632292428691891939572560849115111253078143230798489358513715865529642474177734043141922181902769797168362397269195677862720739971611608274646692555574174938887383431192716607126246949874678870030593536869888178220722744592542148176289672083098796143611762452862943842134278007492196530846512627845220295871457831185846538465090549719765905046484552276325207395085962111719716200967464136539305618001888389 false (.node 75335182236953139710804961402432036674052044623056897317903 true .nil (.node 19513662513808122746264069363491144898901003 true (.node 309522793365457063020344327 true (.node 284298095959929306530525026133233347807140675348253925190741096236510497793808389415784050600532378091876627647233323953460804040494169648300089948383010408726889300470602880174785128264781503186142338092856816650466368945725457893103462609569124895381009933841274891453305397237510300331161101388733834371620718016725603660611631705046593919951912416486634939476472738365636656590944255624482983745961224600198515772578422125824147636847695046135282897932291119607276813611547485974136979065103112914238057834330226737838652800442623908735592838876782319672155894457720065611360899613259902806935894107963644486505500891228333217 true .nil .nil) .nil) .nil)) (.node 1617884144014705830633504313265936239308160622480485861442744991761625139018939288701823445288042387291410414002457345156954960929518940470011078213920072250451873702941485667322442828398639482923697904337502195859771270923710398785276233830814544137808370068674816013364649006057682386504066648428335491446877266120387009263001259830091766903638041224836832356253856685354151621745778534421265060731917525666963418218 true .nil (.node 234103832527126141331341093059104334618320271382783330235096885869903669390524869506564446962581783390616766539808531860830286169473704311312337296360714697614785583718060828175981997759679957868863002762194480427184255018321014315792998024407116623787973649479634221463088557132929559654678994664001284098743912297088690045531219187526175979476179409218337152053626468827586178137438880838592816554051679766321890961229443070164639217758810096910862581178976588046029961038615430040790754578295360768541302952335898463246360996131497873614881541367559615812098126693799870715800809362299065380853237440942447908702618742905446545371472682568868 true (.node 309522793365457063020344327 true .nil .nil) .nil))))))))))))

def atlas42Trie : Fin 16 → WordTrie
  | ⟨0, _⟩ => atlas42Trie_0
  | ⟨1, _⟩ => atlas42Trie_1
  | ⟨2, _⟩ => atlas42Trie_2
  | ⟨3, _⟩ => atlas42Trie_3
  | ⟨4, _⟩ => atlas42Trie_4
  | ⟨5, _⟩ => atlas42Trie_5
  | ⟨6, _⟩ => atlas42Trie_6
  | ⟨7, _⟩ => atlas42Trie_7
  | ⟨8, _⟩ => atlas42Trie_8
  | ⟨9, _⟩ => atlas42Trie_9
  | ⟨10, _⟩ => atlas42Trie_10
  | ⟨11, _⟩ => atlas42Trie_11
  | ⟨12, _⟩ => atlas42Trie_12
  | ⟨13, _⟩ => atlas42Trie_13
  | ⟨14, _⟩ => atlas42Trie_14
  | ⟨15, _⟩ => atlas42Trie_15
  | ⟨_ + 16, h⟩ => False.elim (by omega)

def W_Atlas42 (w : Word) : Prop := ∃ (c : Fin 16) (ns : List Nat), TrieMem ns (atlas42Trie c) ∧ w = decWord ns
def B_Atlas42 (w : Word) : Prop := ∃ (c : Fin 16) (ns : List Nat), TrieMem ns (atlas42Trie c) ∧ w = invWord (decWord ns)

theorem Atlas42_inv_iff (w : Word) : B_Atlas42 w ↔ W_Atlas42 (invWord w) := by
  constructor
  · rintro ⟨c, ns, hm, rfl⟩; rw [invWord_invWord]; exact ⟨c, ns, hm, rfl⟩
  · rintro ⟨c, ns, hm, hw⟩; exact ⟨c, ns, hm, by rw [← hw, invWord_invWord]⟩

def atlas42ObsU : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 152, .neg 108, .neg 122, .pos 1, .pos 108, .neg 121, .neg 169, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 171, .neg 108, .neg 122, .neg 137, .neg 154, .pos 1, .pos 137, .pos 122, .pos 108, .neg 153, .neg 183, .pos 1, .pos 153, .neg 108, .neg 122, .neg 137, .pos 1, .pos 122, .pos 108, .neg 152, .neg 170, .neg 211, .neg 217, .neg 227, .neg 241, .neg 1, .pos 7, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 152, .neg 108, .neg 122, .pos 1, .pos 108, .neg 121, .neg 169, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas42ObsV : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 16, .neg 27, .neg 41]
  | ⟨1, _⟩ => [.pos 1249, .pos 1046, .pos 879, .pos 738, .pos 169, .pos 121, .neg 108, .neg 1, .pos 122, .pos 108, .neg 152, .neg 1, .pos 170, .pos 152, .neg 108, .neg 122, .neg 1, .pos 137, .pos 122, .pos 108, .neg 153, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 183, .pos 153, .neg 108, .neg 122, .neg 137, .neg 1, .pos 154, .pos 137, .pos 122, .pos 108, .neg 171, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 194, .pos 171, .neg 108, .neg 122, .neg 137, .neg 154, .neg 1, .pos 172, .pos 154, .pos 137, .pos 122, .pos 108, .neg 184, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 213, .pos 184, .neg 108, .neg 122, .neg 137, .neg 154, .neg 172, .neg 1, .pos 185, .pos 172, .pos 154, .pos 137, .pos 122, .pos 108, .neg 204, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 214, .pos 204, .neg 205, .neg 628]
  | ⟨2, _⟩ => [.pos 225, .pos 216, .pos 210, .pos 202, .pos 169, .pos 121, .neg 108, .neg 1, .pos 122, .pos 108, .neg 152, .neg 1, .pos 170, .pos 152, .neg 108, .neg 122, .neg 1, .pos 137, .pos 122, .pos 108, .neg 153, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas42ObsM1 : Word := [.pos 1]
def atlas42ObsM2 : Word := [.pos 121]
def atlas42ObsM3 : Word := [.neg 108]
def atlas42ObsPre : Word := [.pos 3, .neg 5]
def atlas42ObsTail : Word := [.neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
def atlas42ObsP1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 43, .neg 63, .neg 82, .pos 1, .pos 63, .neg 81, .neg 127, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 16, .neg 27, .neg 41, .pos 1, .pos 27, .neg 43, .neg 61, .neg 96, .neg 109, .neg 123, .neg 138, .neg 1, .pos 7, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 43, .neg 63, .neg 82, .pos 1, .pos 63, .neg 81, .neg 236, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas42ObsQ1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 16, .neg 27, .neg 41]
  | ⟨1, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 81, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 81, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 155, .pos 139, .pos 124, .pos 111, .pos 82, .pos 63, .neg 43, .neg 1, .pos 61, .pos 43, .neg 27, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas42ObsP2 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 169]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 153, .neg 108, .neg 122, .neg 137, .pos 1, .pos 122, .pos 108, .neg 152, .neg 170, .pos 1, .pos 152, .neg 108, .neg 122, .pos 1, .pos 108, .neg 121, .neg 169, .neg 202, .pos 1, .pos 169]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 108, .neg 121, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 169]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas42ObsQ2 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 108, .neg 1, .pos 122, .pos 108, .neg 152, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 170, .pos 152, .neg 108, .neg 122, .neg 1, .pos 137, .pos 122, .pos 108, .neg 153, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 183, .pos 153, .neg 108, .neg 122, .neg 137, .neg 1, .pos 154, .pos 137, .pos 122, .pos 108, .neg 171, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 194, .pos 171, .neg 108, .neg 122, .neg 137, .neg 154, .neg 1, .pos 172, .pos 154, .pos 137, .pos 122, .pos 108, .neg 184, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 213, .pos 184, .neg 108, .neg 122, .neg 137, .neg 154, .neg 172, .neg 1, .pos 185, .pos 172, .pos 154, .pos 137, .pos 122, .pos 108, .neg 204, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 214, .pos 204, .neg 205, .neg 737]
  | ⟨1, _⟩ => [.neg 108, .neg 1, .pos 122, .pos 108, .neg 152, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.neg 108, .neg 1, .pos 122, .pos 108, .neg 152, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 241, .pos 227, .pos 217, .pos 211, .pos 170, .pos 152, .neg 108, .neg 122, .neg 1, .pos 137, .pos 122, .pos 108, .neg 153, .neg 1, .pos 183, .pos 153, .neg 108, .neg 122, .neg 137, .neg 1, .pos 154, .pos 137, .pos 122, .pos 108, .neg 171, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas42ObsP3 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 169, .pos 121]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 153, .neg 108, .neg 122, .neg 137, .pos 1, .pos 122, .pos 108, .neg 152, .neg 170, .pos 1, .pos 152, .neg 108, .neg 122, .pos 1, .pos 108, .neg 121, .neg 169, .neg 202, .pos 1, .pos 169, .pos 121]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 108, .neg 121, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 169, .pos 121]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas42ObsQ3 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 1, .pos 122, .pos 108, .neg 152, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 170, .pos 152, .neg 108, .neg 122, .neg 1, .pos 137, .pos 122, .pos 108, .neg 153, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 183, .pos 153, .neg 108, .neg 122, .neg 137, .neg 1, .pos 154, .pos 137, .pos 122, .pos 108, .neg 171, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 194, .pos 171, .neg 108, .neg 122, .neg 137, .neg 154, .neg 1, .pos 172, .pos 154, .pos 137, .pos 122, .pos 108, .neg 184, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 213, .pos 184, .neg 108, .neg 122, .neg 137, .neg 154, .neg 172, .neg 1, .pos 185, .pos 172, .pos 154, .pos 137, .pos 122, .pos 108, .neg 204, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 214, .pos 204, .neg 205, .neg 737]
  | ⟨1, _⟩ => [.neg 1, .pos 122, .pos 108, .neg 152, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.neg 1, .pos 122, .pos 108, .neg 152, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 241, .pos 227, .pos 217, .pos 211, .pos 170, .pos 152, .neg 108, .neg 122, .neg 1, .pos 137, .pos 122, .pos 108, .neg 153, .neg 1, .pos 183, .pos 153, .neg 108, .neg 122, .neg 137, .neg 1, .pos 154, .pos 137, .pos 122, .pos 108, .neg 171, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private theorem atlas42Trie_0_ok : checkTrieNfa4 m4_1 atlas42Signed atlas42Trie_0 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas42Trie_1_ok : checkTrieNfa4 m4_1 atlas42Signed atlas42Trie_1 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas42Trie_2_ok : checkTrieNfa4 m4_1 atlas42Signed atlas42Trie_2 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas42Trie_3_ok : checkTrieNfa4 m4_1 atlas42Signed atlas42Trie_3 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas42Trie_4_ok : checkTrieNfa4 m4_1 atlas42Signed atlas42Trie_4 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas42Trie_5_ok : checkTrieNfa4 m4_1 atlas42Signed atlas42Trie_5 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas42Trie_6_ok : checkTrieNfa4 m4_1 atlas42Signed atlas42Trie_6 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas42Trie_7_ok : checkTrieNfa4 m4_1 atlas42Signed atlas42Trie_7 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas42Trie_8_ok : checkTrieNfa4 m4_1 atlas42Signed atlas42Trie_8 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas42Trie_9_ok : checkTrieNfa4 m4_1 atlas42Signed atlas42Trie_9 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas42Trie_10_ok : checkTrieNfa4 m4_1 atlas42Signed atlas42Trie_10 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas42Trie_11_ok : checkTrieNfa4 m4_1 atlas42Signed atlas42Trie_11 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas42Trie_12_ok : checkTrieNfa4 m4_1 atlas42Signed atlas42Trie_12 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas42Trie_13_ok : checkTrieNfa4 m4_1 atlas42Signed atlas42Trie_13 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas42Trie_14_ok : checkTrieNfa4 m4_1 atlas42Signed atlas42Trie_14 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas42Trie_15_ok : checkTrieNfa4 m4_1 atlas42Signed atlas42Trie_15 true [0] m4_1 false [] = true := Eq.refl true

private theorem atlas42Trie_all_ok : ∀ c : Fin 16, checkTrieNfa4 m4_1 atlas42Signed (atlas42Trie c) true [0] m4_1 false [] = true
  | ⟨n, hn⟩ => by
    match n, hn with
    | 0, _ => exact atlas42Trie_0_ok
    | 1, _ => exact atlas42Trie_1_ok
    | 2, _ => exact atlas42Trie_2_ok
    | 3, _ => exact atlas42Trie_3_ok
    | 4, _ => exact atlas42Trie_4_ok
    | 5, _ => exact atlas42Trie_5_ok
    | 6, _ => exact atlas42Trie_6_ok
    | 7, _ => exact atlas42Trie_7_ok
    | 8, _ => exact atlas42Trie_8_ok
    | 9, _ => exact atlas42Trie_9_ok
    | 10, _ => exact atlas42Trie_10_ok
    | 11, _ => exact atlas42Trie_11_ok
    | 12, _ => exact atlas42Trie_12_ok
    | 13, _ => exact atlas42Trie_13_ok
    | 14, _ => exact atlas42Trie_14_ok
    | 15, _ => exact atlas42Trie_15_ok
    | _ + 16, h => exact False.elim (by omega)

private theorem atlas42_obs_diag : ∀ i : Fin 3, W_Atlas42 (atlas42ObsU i ++ atlas42ObsV i)
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨4, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas42_obs_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas42 (atlas42ObsU i ++ atlas42ObsV j) :=
  fin3_lt_cases
    ⟨⟨15, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))), by rfl⟩

private theorem atlas42_obs_ann : ∀ i : Fin 3, B_Atlas42 (atlas42ObsU i ++ ((List.replicate (4 + 1) atlas42ObsM1 ++ [atlas42ObsM2, atlas42ObsM3]).flatten ++ atlas42ObsTail))
  | ⟨0, _⟩ => ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas42_obs_pre : W_Atlas42 (atlas42ObsPre ++ atlas42ObsTail) :=
  ⟨⟨9, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))), by rfl⟩

private theorem atlas42_obs_p1_diag : ∀ i : Fin 3, W_Atlas42 ((atlas42ObsP1 i ++ atlas42ObsM1) ++ atlas42ObsQ1 i)
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas42_obs_p1_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas42 ((atlas42ObsP1 i ++ atlas42ObsM1) ++ atlas42ObsQ1 j) :=
  fin3_lt_cases
    ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))), by rfl⟩
    ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))), by rfl⟩
    ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))), by rfl⟩

private theorem atlas42_obs_p2_diag : ∀ i : Fin 3, W_Atlas42 ((atlas42ObsP2 i ++ atlas42ObsM2) ++ atlas42ObsQ2 i)
  | ⟨0, _⟩ => ⟨⟨13, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas42_obs_p2_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas42 ((atlas42ObsP2 i ++ atlas42ObsM2) ++ atlas42ObsQ2 j) :=
  fin3_lt_cases
    ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))), by rfl⟩
    ⟨⟨4, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))), by rfl⟩
    ⟨⟨4, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))), by rfl⟩

private theorem atlas42_obs_p3_diag : ∀ i : Fin 3, W_Atlas42 ((atlas42ObsP3 i ++ atlas42ObsM3) ++ atlas42ObsQ3 i)
  | ⟨0, _⟩ => ⟨⟨13, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas42_obs_p3_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas42 ((atlas42ObsP3 i ++ atlas42ObsM3) ++ atlas42ObsQ3 j) :=
  fin3_lt_cases
    ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))), by rfl⟩
    ⟨⟨4, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))), by rfl⟩
    ⟨⟨4, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))), by rfl⟩
end

/-- Concrete `EmThreeFactorObsSchema 4` (`1^5`, 3-way coupled active `e4`) instantiation on `Cpl_3way_R5L7R5_zc6e4(10604)`! -/
def atlas42ObsE4Schema : EmThreeFactorObsSchema 4 W_Atlas42 B_Atlas42 where
  u := atlas42ObsU; v := atlas42ObsV; hdiag := atlas42_obs_diag; hupper := atlas42_obs_upper
  m1 := atlas42ObsM1; m2 := atlas42ObsM2; m3 := atlas42ObsM3; pre := atlas42ObsPre; tail := atlas42ObsTail
  hann := atlas42_obs_ann; hpre := atlas42_obs_pre
  p1 := atlas42ObsP1; q1 := atlas42ObsQ1; hdiag1 := atlas42_obs_p1_diag; hupper1 := atlas42_obs_p1_upper
  p2 := atlas42ObsP2; q2 := atlas42ObsQ2; hdiag2 := atlas42_obs_p2_diag; hupper2 := atlas42_obs_p2_upper
  p3 := atlas42ObsP3; q3 := atlas42ObsQ3; hdiag3 := atlas42_obs_p3_diag; hupper3 := atlas42_obs_p3_upper

theorem atlas42NFA4_certifies : NFAPromiseCertifies atlas42NFA4 W_Atlas42 B_Atlas42 := by
  constructor
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_1 atlas42Signed rfl (atlas42Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact (evalNfa4Nat_iff m4_1 atlas42Nfa4OpNat ns hpd.1).mp hc.2.1
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_1 atlas42Signed rfl (atlas42Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    intro hacc
    rw [← decWord_invWordNat hpd.1] at hacc
    have ht := (evalNfa4Nat_iff m4_1 (signedOpAt atlas42Signed) (invWordNat ns) (invWordNat_ge_one hpd.1)).mpr hacc
    rw [hc.2.2] at ht; cases ht

/-- Concrete `ActiveEmSideBSchema 4` instantiation for `Cpl_3way_R5L7R5_zc6e4(10604)`! -/
def atlas42SideBSchema : ActiveEmSideBSchema 4 W_Atlas42 B_Atlas42 where
  obs := atlas42ObsE4Schema
  A4 := atlas42NFA4Dec
  hA4 := atlas42NFA4_certifies

/-- `[机证]` 42ND ATLAS FAMILY `Cpl_3way_R5L7R5_zc6e4(10604)` (`58`c / `66` AST, `4,384` UNFILTERED WORDS):
    Direct instantiation of `theorem_general_em_3factor_obs_forces_rK_ge_4_every_field` at `m = 4` (`1^5`)
    proves `4 <= r_K` over EVERY `[FieldK K]` (char 0 AND every finite characteristic), 100% constructively! -/
theorem theorem_Atlas42_Cpl3wayR5L7R5Zc6E4_rK_ge_4_every_field (K : Type) [FieldK K] :
    utCpl3wayR5L7R5Zc6E4.isClosed 0 = true ∧
    utCpl3wayR5L7R5Zc6E4.astSize = 66 ∧
    (∀ w, B_Atlas42 w ↔ W_Atlas42 (invWord w)) ∧
    (∀ w, W_Atlas42 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas42 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas42 B_Atlas42) := by
  refine ⟨utCpl3wayR5L7R5Zc6E4_isClosed, utCpl3wayR5L7R5Zc6E4_astSize, Atlas42_inv_iff, ?_, ?_,
    theorem_general_em_3factor_obs_forces_rK_ge_4_every_field K 4 W_Atlas42 B_Atlas42 atlas42ObsE4Schema⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_1 atlas42Signed rfl (atlas42Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_1 atlas42Signed rfl (atlas42Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩

/-- `[机证]` 42ND ATLAS FAMILY CROWN JEWEL (`Cpl_3way_R5L7R5_zc6e4(10604)`, `58`c / `66` AST, `4,384` UNFILTERED WORDS):
    Direct instantiation of `theorem_universal_dormant_vs_active_em_dichotomy` at `m = 4` proves
    EXACT Side-B `4 = r_K = r_+ = r_NFA` over EVERY `[OrderedFieldK K]` (pushing cumulative Atlas
    to `42 / 42` and `78,230 > 78,000` unfiltered words via FIRST `T4096` engine!), 100% constructively! -/
theorem theorem_Atlas42_Cpl3wayR5L7R5Zc6E4_exact_rK_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utCpl3wayR5L7R5Zc6E4.isClosed 0 = true ∧
    utCpl3wayR5L7R5Zc6E4.astSize = 66 ∧
    (∀ w, B_Atlas42 w ↔ W_Atlas42 (invWord w)) ∧
    (∀ w, W_Atlas42 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas42 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas42 B_Atlas42) ∧
    SignedPromiseCertifies (decNfaToNonNeg K atlas42NFA4Dec).rep W_Atlas42 B_Atlas42 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_Atlas42 B_Atlas42) ∧
    NonNegPromiseCertifies (decNfaToNonNeg K atlas42NFA4Dec) W_Atlas42 B_Atlas42 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_Atlas42 B_Atlas42) ∧
    NFAPromiseCertifies atlas42NFA4 W_Atlas42 B_Atlas42 := by
  have hbase := theorem_Atlas42_Cpl3wayR5L7R5Zc6E4_rK_ge_4_every_field K
  have hdich := (theorem_universal_dormant_vs_active_em_dichotomy K).2 4 W_Atlas42 B_Atlas42 atlas42SideBSchema
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1,
    hdich.1, hdich.2.1, hdich.2.2.1, hdich.2.2.2.1, hdich.2.2.2.2.1, hdich.2.2.2.2.2⟩

end Track73G1Atlas42SideB
