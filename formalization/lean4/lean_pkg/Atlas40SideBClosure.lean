/-!
# Sprint 72C1 Pillar 2 (40th Atlas Family -- HISTORIC FIRST `4,096`w (`2^12`) Single Family & SMASHING `70,000+` Words (`72,180` Total!)):
# `Cpl_3way_R5L7R2_zc6e4(9876)` (`52`c / `60` AST, `4,096` Unfiltered Words)
# Exact Side-B Closure `omega = 3 < 4 = r_K = r_+ = r_NFA` Over Every `[OrderedFieldK K]` -- Pure-Kernel Constructive Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  100% constructive foundations (strictly `[propext, Quot.sound]` only!).
* **MAXIMAL `K_4`-FREE 3-WAY COUPLED ACTIVE-`e4` SIDE-B CLOSURE**:
  `utCpl3wayR5L7R2Zc6E4 = (lam x. ((R_5 x)(L_7 x))(R_2 x)) zc6_e4` (`52`c / `60` AST, zero Church numerals!)
  activates `EmThreeFactorObsSchema 4` (`1^5`, `mid = [1, 1, 1, 1, 1, 95, -86]`) at step `9,876`
  (`2,048` pos + `2,048` neg = `4,096` = `2^12` unfiltered words, strictly `K_4`-free `omega = 3`, setting a
  historic first `4,000+`-word single-family record and lifting the cumulative Pure-Kernel Atlas to
  `40 / 40` families & `72,180 > 70,000` unfiltered words!).
* Verified via strict-WHNF compressed weight-balanced Radix Prefix Trie (`WordTrie`, `16` chunks) +
  zero-check signed-pair `T2048` NFA4 engine (`137` custom matrices, `init = 1, acc = 1`, `1,400` full, `1,272` zero, `±1 = I_4`).
-/

namespace Track72C1Atlas40SideB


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
-- SECTION 6: 40TH ATLAS FAMILY `Cpl_3way_R5L7R2_zc6e4(9876)` (`52`c / `60` AST, `4,096` WORDS)
--   3-WAY COUPLED ACTIVE-`e4` `1^5` OBSTRUCTION SIDE-B CLOSURE (`4 = r_K = r_+ = r_NFA`)
--   COMPLETES `40 / 40` GLOBAL UNFILTERED ATLAS (`72,180 > 70,000` UNFILTERED WORDS!)
-- ============================================================================

def utZc6E4Body : UTerm := (.lam (.lam (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 5)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.app (.var 5) (.app (.var 6) (.var 0))))))) (.app (.var 1) (.var 0)))))))))))
def utDriver3wayR5L7R2 : UTerm :=
  (.lam (.app (.app (.app (.var 0) (.app (.var 0) (.app (.var 0) (.app (.var 0) (.var 0))))) (.app (.app (.app (.app (.app (.app (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.app (.var 0) (.var 0))))

/-- `52`-cell / `60`-AST zero-Church closed UTLC term `utCpl3wayR5L7R2Zc6E4` (3-way coupled active-`e4` Side-B family). -/
def utCpl3wayR5L7R2Zc6E4 : UTerm := .app utDriver3wayR5L7R2 utZc6E4Body

theorem utCpl3wayR5L7R2Zc6E4_isClosed : utCpl3wayR5L7R2Zc6E4.isClosed 0 = true := rfl
theorem utCpl3wayR5L7R2Zc6E4_astSize : utCpl3wayR5L7R2Zc6E4.astSize = 60 := rfl

private def a40_d8 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_0_0_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨(.mat m4_0 m4_1 m4_0 m4_1), .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_0_0_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_0_0_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_0_0_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a40_8_0_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_5 m4_4 m4_0 m4_0), (.mat m4_3 m4_6 m4_2 m4_1)⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_0_0_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_0_0_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_0_1_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_7 m4_12 m4_10 m4_5)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a40_8_0_1_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a40_8_0_1_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_0 m4_10 m4_1), (.mat m4_12 m4_1 m4_2 m4_6)⟩
private def a40_8_0_1_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_0 m4_0 m4_2), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_0_1_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a40_8_0_1_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_4 m4_5 m4_0 m4_6), .full⟩
private def a40_8_0_1_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_2 m4_0 m4_4 m4_1), (.mat m4_11 m4_6 m4_7 m4_6)⟩
private def a40_8_0_2_0 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_8 m4_8 m4_5 m4_6), (.mat m4_10 m4_8 m4_0 m4_3)⟩ ⟨(.mat m4_1 m4_2 m4_14 m4_0), (.mat m4_11 m4_5 m4_2 m4_7)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_0_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_1 m4_8 m4_2), (.mat m4_5 m4_12 m4_8 m4_2)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_0_2_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_1 m4_8 m4_5 m4_1), (.mat m4_9 m4_8 m4_8 m4_2)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_0_2_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨(.mat m4_4 m4_1 m4_2 m4_0), (.mat m4_11 m4_3 m4_5 m4_1)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_0_2_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_1 m4_4 m4_1 m4_9), (.mat m4_9 m4_7 m4_4 m4_4)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_0_2_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_0 m4_2 m4_4), (.mat m4_4 m4_13 m4_3 m4_14)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_0_2_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_0_2_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_0_3_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_0_3_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a40_8_0_3_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_0_3_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_0_3_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a40_8_0_3_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_0_3_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_0_3_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_0_4_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_0_4_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_0_4_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_0_4_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_0 m4_1 m4_0 m4_10), (.mat m4_6 m4_10 m4_7 m4_9)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, .id⟩
private def a40_8_0_4_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_0_4_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_4 m4_9 m4_0 m4_1), .full⟩ ⟨.id, .full⟩ ⟨.id, .id⟩
private def a40_8_0_4_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_0_5_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_0_5_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_0_5_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a40_8_0_5_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨(.mat m4_0 m4_6 m4_0 m4_14), (.mat m4_6 m4_10 m4_7 m4_9)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_0_5_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a40_8_0_5_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_0 m4_9 m4_0 m4_1), .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a40_8_0_5_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩
private def a40_8_0_5_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a40_8_0_6_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨.id, .id⟩
private def a40_8_0_6_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, (.mat m4_1 m4_3 m4_1 m4_2)⟩ ⟨.id, (.mat m4_1 m4_3 m4_1 m4_13)⟩ ⟨.id, .id⟩ ⟨(.mat m4_0 m4_5 m4_0 m4_12), (.mat m4_0 m4_1 m4_7 m4_9)⟩ ⟨(.mat m4_0 m4_15 m4_13 m4_14), (.mat m4_14 m4_11 m4_14 m4_1)⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, (.mat m4_2 m4_15 m4_2 m4_3)⟩
private def a40_8_0_6_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨.id, (.mat m4_5 m4_3 m4_7 m4_5)⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩
private def a40_8_0_6_6 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.full, .id⟩ ⟨(.mat m4_10 m4_11 m4_7 m4_15), .id⟩ ⟨(.mat m4_14 m4_11 m4_13 m4_10), .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.full, .id⟩
private def a40_8_0_6_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_7 m4_0 m4_0 m4_15), .full⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_1), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_0_7_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.id, .full⟩ ⟨(.mat m4_0 m4_0 m4_6 m4_13), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_0_7_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨(.mat m4_11 m4_15 m4_9 m4_8), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_0_7_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_8 m4_8 m4_0 m4_1)⟩
private def a40_8_0_7_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨(.mat m4_0 m4_11 m4_4 m4_13), .id⟩ ⟨(.mat m4_8 m4_8 m4_8 m4_11), (.mat m4_0 m4_0 m4_8 m4_9)⟩ ⟨.id, (.mat m4_10 m4_1 m4_1 m4_15)⟩ ⟨.id, (.mat m4_1 m4_0 m4_1 m4_4)⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_11 m4_7 m4_15), (.mat m4_13 m4_4 m4_1 m4_12)⟩ ⟨.full, .id⟩
private def a40_8_0_7_4 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_6 m4_1 m4_11), (.mat m4_9 m4_7 m4_3 m4_2)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_8 m4_4), (.mat m4_11 m4_0 m4_8 m4_4)⟩ ⟨.full, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a40_8_0_7_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.id, .id⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩
private def a40_8_0_7_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, .id⟩
private def a40_8_1_0_0 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_4 m4_5 m4_0 m4_0), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, .full⟩
private def a40_8_1_0_1 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_8 m4_8 m4_15 m4_7), .full⟩ ⟨.id, .id⟩ ⟨(.mat m4_4 m4_15 m4_5 m4_9), .full⟩ ⟨(.mat m4_0 m4_10 m4_10 m4_7), .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_2 m4_3), .full⟩
private def a40_8_1_0_2 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_2 m4_11 m4_4 m4_4), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_2 m4_0 m4_2 m4_6), .full⟩
private def a40_8_1_0_3 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_14 m4_0 m4_0), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩
private def a40_8_1_0_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨(.mat m4_13 m4_1 m4_15 m4_4), .id⟩ ⟨.zero, .full⟩
private def a40_8_1_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_0 m4_0 m4_11 m4_8)⟩
private def a40_8_1_0_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, (.mat m4_10 m4_9 m4_2 m4_8)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_13 m4_4 m4_4), .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_5 m4_7 m4_15 m4_3), (.mat m4_10 m4_1 m4_15 m4_8)⟩ ⟨.id, (.mat m4_9 m4_0 m4_9 m4_8)⟩ ⟨.id, .id⟩
private def a40_8_1_0_7 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨(.mat m4_0 m4_13 m4_15 m4_11), (.mat m4_3 m4_14 m4_11 m4_5)⟩ ⟨.id, (.mat m4_2 m4_1 m4_1 m4_14)⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, .full⟩ ⟨.id, .full⟩ ⟨.full, .id⟩
private def a40_8_1_1_0 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_14 m4_1 m4_11 m4_7), (.mat m4_10 m4_7 m4_0 m4_0)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩
private def a40_8_1_1_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_7 m4_3 m4_15), (.mat m4_8 m4_0 m4_11 m4_8)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_1_1_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_12 m4_9 m4_15), .id⟩ ⟨(.mat m4_0 m4_14 m4_15 m4_15), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_1_1_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_5 m4_5 m4_4 m4_3)⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_4 m4_4 m4_0 m4_2)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_1_1_6 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨(.mat m4_3 m4_10 m4_14 m4_12), .id⟩ ⟨.id, .full⟩ ⟨.full, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.full, .full⟩ ⟨.id, .full⟩
private def a40_8_1_1_7 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_11 m4_15 m4_3 m4_4), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_1_2_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_1_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩
private def a40_8_1_2_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_1_2_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_7 m4_10 m4_13 m4_9)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_1_2_4 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_8 m4_15 m4_14 m4_14), .id⟩ ⟨(.mat m4_11 m4_4 m4_0 m4_12), (.mat m4_2 m4_3 m4_15 m4_3)⟩ ⟨(.mat m4_11 m4_9 m4_7 m4_15), (.mat m4_3 m4_4 m4_3 m4_4)⟩ ⟨.id, (.mat m4_4 m4_9 m4_6 m4_8)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨(.mat m4_0 m4_8 m4_12 m4_3), (.mat m4_12 m4_3 m4_12 m4_13)⟩
private def a40_8_1_2_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_2 m4_7 m4_14 m4_10), (.mat m4_15 m4_10 m4_7 m4_9)⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_1_2_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_1_2_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, (.mat m4_11 m4_1 m4_9 m4_11)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_1_3_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨(.mat m4_13 m4_13 m4_14 m4_1), (.mat m4_5 m4_1 m4_1 m4_4)⟩ ⟨.id, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_1_3_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩
private def a40_8_1_3_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_1_3_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_15 m4_15 m4_10), .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨(.mat m4_4 m4_15 m4_9 m4_15), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_1_3_6 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_12 m4_12 m4_15 m4_15), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_1_3_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩
private def a40_8_1_4_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩
private def a40_8_1_4_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_11 m4_0 m4_0 m4_2)⟩
private def a40_8_1_4_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_7 m4_11 m4_15), .id⟩ ⟨.id, .id⟩
private def a40_8_1_4_5 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_4 m4_4 m4_2 m4_15), (.mat m4_11 m4_0 m4_12 m4_1)⟩ ⟨.full, (.mat m4_0 m4_0 m4_10 m4_3)⟩ ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨.id, (.mat m4_14 m4_14 m4_9 m4_7)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩
private def a40_8_1_4_6 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_8 m4_13 m4_0 m4_1), .full⟩ ⟨(.mat m4_0 m4_2 m4_15 m4_15), .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_1_5_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_1_5_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_9 m4_0 m4_3 m4_11)⟩
private def a40_8_1_5_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, (.mat m4_8 m4_8 m4_8 m4_0)⟩
private def a40_8_1_5_3 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_8 m4_14 m4_14 m4_15), (.mat m4_9 m4_11 m4_8 m4_15)⟩ ⟨.id, (.mat m4_1 m4_1 m4_0 m4_0)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_1_5_4 : T8 Nfa4SignedOp := T8.mk ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_1_5_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_12 m4_10 m4_0 m4_3)⟩ ⟨.zero, .full⟩
private def a40_8_1_6_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_2 m4_3 m4_3 m4_11), .full⟩
private def a40_8_1_6_2 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_2 m4_8 m4_2), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_1_6_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨(.mat m4_0 m4_8 m4_4 m4_0), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_1_6_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_3 m4_0 m4_0 m4_0)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_1_7_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_10 m4_15 m4_3 m4_0), (.mat m4_6 m4_4 m4_14 m4_1)⟩
private def a40_8_1_7_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨(.mat m4_0 m4_15 m4_15 m4_7), (.mat m4_10 m4_7 m4_9 m4_8)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_1_7_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_1_7_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_5 m4_15 m4_12), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_1_7_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a40_8_1_7_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_0 m4_0 m4_11 m4_3)⟩ ⟨(.mat m4_0 m4_5 m4_13 m4_6), (.mat m4_9 m4_0 m4_2 m4_3)⟩
private def a40_8_2_0_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_2_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_2_1_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_2_1_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_2_2_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_2 m4_6 m4_0 m4_4)⟩ ⟨(.mat m4_0 m4_14 m4_15 m4_15), (.mat m4_3 m4_3 m4_3 m4_3)⟩ ⟨.full, .id⟩ ⟨(.mat m4_4 m4_14 m4_0 m4_15), (.mat m4_3 m4_0 m4_0 m4_9)⟩
private def a40_8_2_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_2_2_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_2_2_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a40_8_2_2_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_15 m4_15 m4_3), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_2_2_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_2_2_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_2_3_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_2_3_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a40_8_2_3_2 : T8 Nfa4SignedOp := T8.mk ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_2_3_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_2_3_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩
private def a40_8_2_4_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_2_5_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_2_5_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_2_5_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a40_8_2_5_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a40_8_2_5_6 : T8 Nfa4SignedOp := T8.mk ⟨.full, (.mat m4_2 m4_8 m4_2 m4_6)⟩ ⟨(.mat m4_2 m4_7 m4_13 m4_13), (.mat m4_2 m4_3 m4_3 m4_1)⟩ ⟨.full, .zero⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_2_5_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_2_6_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a40_8_2_6_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_2_6_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a40_8_2_6_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_2_6_5 : T8 Nfa4SignedOp := T8.mk ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_2_6_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a40_8_2_7_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_2_7_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_2_7_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a40_8_2_7_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_2_7_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, (.mat m4_12 m4_4 m4_0 m4_5)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a40_8_3_0_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_3_0_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_3_0_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_3_0_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a40_8_3_0_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_3_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_3_0_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_3_1_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a40_8_3_1_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_3_1_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_3_1_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_3_1_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_3_2_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a40_8_3_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_3_2_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_8_3_2_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a40_8_3_2_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_3_2_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a40_8_3_2_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a40_8_3_3_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a40_8_3_3_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_3_3_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a40_8_3_3_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a40_8_3_3_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_3_3_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_3_3_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_3_4_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a40_8_3_4_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_3_4_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_3_4_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a40_8_3_4_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a40_8_3_5_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a40_8_3_5_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_3_5_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a40_8_3_5_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_3_5_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_3_5_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a40_8_3_6_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a40_8_3_6_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a40_8_3_6_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a40_8_3_6_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_3_6_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a40_8_3_7_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a40_8_3_7_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a40_8_3_7_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a40_8_3_7_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a40_8_3_7_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a40_d64 : T64 Nfa4SignedOp := T64.mk a40_d8 a40_d8 a40_d8 a40_d8 a40_d8 a40_d8 a40_d8 a40_d8
private def a40_64_0_0 : T64 Nfa4SignedOp := T64.mk a40_8_0_0_0 a40_8_0_0_1 a40_8_0_0_2 a40_8_0_0_3 a40_8_0_0_1 a40_8_0_0_5 a40_8_0_0_6 a40_8_0_0_7
private def a40_64_0_1 : T64 Nfa4SignedOp := T64.mk a40_8_0_1_0 a40_8_0_0_1 a40_8_0_1_2 a40_8_0_1_3 a40_8_0_1_4 a40_8_0_1_5 a40_8_0_1_6 a40_8_0_1_7
private def a40_64_0_2 : T64 Nfa4SignedOp := T64.mk a40_8_0_2_0 a40_8_0_2_1 a40_8_0_2_2 a40_8_0_2_3 a40_8_0_2_4 a40_8_0_2_5 a40_8_0_2_6 a40_8_0_2_7
private def a40_64_0_3 : T64 Nfa4SignedOp := T64.mk a40_8_0_3_0 a40_8_0_3_1 a40_8_0_3_2 a40_8_0_3_3 a40_8_0_3_4 a40_8_0_3_5 a40_8_0_3_6 a40_8_0_3_7
private def a40_64_0_4 : T64 Nfa4SignedOp := T64.mk a40_8_0_4_0 a40_8_0_4_1 a40_8_0_4_2 a40_8_0_3_2 a40_8_0_4_4 a40_8_0_4_5 a40_8_0_4_6 a40_8_0_4_7
private def a40_64_0_5 : T64 Nfa4SignedOp := T64.mk a40_8_0_5_0 a40_8_0_5_1 a40_8_0_5_2 a40_8_0_5_3 a40_8_0_5_4 a40_8_0_5_5 a40_8_0_5_6 a40_8_0_5_7
private def a40_64_0_6 : T64 Nfa4SignedOp := T64.mk a40_8_0_3_7 a40_8_0_6_1 a40_8_0_6_2 a40_8_0_6_3 a40_8_0_4_5 a40_8_0_1_2 a40_8_0_6_6 a40_8_0_6_7
private def a40_64_0_7 : T64 Nfa4SignedOp := T64.mk a40_8_0_7_0 a40_8_0_7_1 a40_8_0_7_2 a40_8_0_7_3 a40_8_0_7_4 a40_8_0_7_5 a40_8_0_0_1 a40_8_0_7_7
private def a40_64_1_0 : T64 Nfa4SignedOp := T64.mk a40_8_1_0_0 a40_8_1_0_1 a40_8_1_0_2 a40_8_1_0_3 a40_8_1_0_4 a40_8_1_0_5 a40_8_1_0_6 a40_8_1_0_7
private def a40_64_1_1 : T64 Nfa4SignedOp := T64.mk a40_8_1_1_0 a40_8_1_1_1 a40_8_1_1_2 a40_8_0_0_1 a40_8_0_0_1 a40_8_1_1_5 a40_8_1_1_6 a40_8_1_1_7
private def a40_64_1_2 : T64 Nfa4SignedOp := T64.mk a40_8_1_2_0 a40_8_1_2_1 a40_8_1_2_2 a40_8_1_2_3 a40_8_1_2_4 a40_8_1_2_5 a40_8_1_2_6 a40_8_1_2_7
private def a40_64_1_3 : T64 Nfa4SignedOp := T64.mk a40_8_1_3_0 a40_8_0_4_5 a40_8_0_0_1 a40_8_1_3_3 a40_8_1_3_4 a40_8_1_3_5 a40_8_1_3_6 a40_8_1_3_7
private def a40_64_1_4 : T64 Nfa4SignedOp := T64.mk a40_8_0_0_1 a40_8_1_4_1 a40_8_1_4_2 a40_8_0_0_1 a40_8_1_4_4 a40_8_1_4_5 a40_8_1_4_6 a40_8_0_0_1
private def a40_64_1_5 : T64 Nfa4SignedOp := T64.mk a40_8_1_5_0 a40_8_1_5_1 a40_8_1_5_2 a40_8_1_5_3 a40_8_1_5_4 a40_8_0_0_1 a40_8_0_0_1 a40_8_1_5_7
private def a40_64_1_6 : T64 Nfa4SignedOp := T64.mk a40_8_0_0_1 a40_8_1_6_1 a40_8_1_6_2 a40_8_1_6_3 a40_8_0_0_1 a40_8_1_6_5 a40_8_0_0_1 a40_8_0_0_1
private def a40_64_1_7 : T64 Nfa4SignedOp := T64.mk a40_8_1_7_0 a40_8_1_7_1 a40_8_1_7_2 a40_8_1_7_3 a40_8_0_5_4 a40_8_1_7_5 a40_8_0_0_1 a40_8_1_7_7
private def a40_64_2_0 : T64 Nfa4SignedOp := T64.mk a40_8_1_2_2 a40_8_0_0_1 a40_8_0_0_1 a40_8_0_0_1 a40_8_2_0_4 a40_8_2_0_5 a40_8_0_1_2 a40_8_0_0_1
private def a40_64_2_1 : T64 Nfa4SignedOp := T64.mk a40_8_0_0_1 a40_8_0_0_1 a40_8_0_0_1 a40_8_2_1_3 a40_8_2_1_4 a40_8_0_0_1 a40_8_0_0_1 a40_8_0_0_1
private def a40_64_2_2 : T64 Nfa4SignedOp := T64.mk a40_8_2_2_0 a40_8_2_2_1 a40_8_2_2_2 a40_8_0_1_2 a40_8_2_2_4 a40_8_2_2_5 a40_8_2_2_6 a40_8_2_2_7
private def a40_64_2_3 : T64 Nfa4SignedOp := T64.mk a40_8_2_3_0 a40_8_2_3_1 a40_8_2_3_2 a40_8_0_3_7 a40_8_2_3_4 a40_8_0_0_6 a40_8_0_0_1 a40_8_2_3_7
private def a40_64_2_4 : T64 Nfa4SignedOp := T64.mk a40_8_0_0_1 a40_8_2_4_1 a40_8_1_2_2 a40_8_0_3_7 a40_8_0_0_1 a40_8_2_3_0 a40_8_0_0_1 a40_8_0_5_4
private def a40_64_2_5 : T64 Nfa4SignedOp := T64.mk a40_8_2_5_0 a40_8_2_5_1 a40_8_0_5_4 a40_8_0_5_4 a40_8_2_5_4 a40_8_2_5_5 a40_8_2_5_6 a40_8_2_5_7
private def a40_64_2_6 : T64 Nfa4SignedOp := T64.mk a40_8_0_4_2 a40_8_2_6_1 a40_8_2_6_2 a40_8_2_6_3 a40_8_2_6_4 a40_8_2_6_5 a40_8_2_3_4 a40_8_2_6_7
private def a40_64_2_7 : T64 Nfa4SignedOp := T64.mk a40_8_2_7_0 a40_8_2_6_3 a40_8_2_7_2 a40_8_2_7_3 a40_8_0_3_7 a40_8_0_0_2 a40_8_2_7_6 a40_8_2_7_7
private def a40_64_3_0 : T64 Nfa4SignedOp := T64.mk a40_8_3_0_0 a40_8_3_0_1 a40_8_3_0_2 a40_8_3_0_3 a40_8_3_0_4 a40_8_3_0_5 a40_8_2_3_4 a40_8_3_0_7
private def a40_64_3_1 : T64 Nfa4SignedOp := T64.mk a40_8_3_1_0 a40_8_2_5_1 a40_8_3_1_2 a40_8_1_2_2 a40_8_3_1_4 a40_8_3_1_5 a40_8_2_1_3 a40_8_3_1_7
private def a40_64_3_2 : T64 Nfa4SignedOp := T64.mk a40_8_3_2_0 a40_8_3_2_1 a40_8_3_2_2 a40_8_3_2_3 a40_8_3_2_4 a40_8_0_5_2 a40_8_3_2_6 a40_8_3_2_7
private def a40_64_3_3 : T64 Nfa4SignedOp := T64.mk a40_8_3_3_0 a40_d8 a40_8_3_3_2 a40_8_3_3_3 a40_8_3_3_4 a40_8_3_3_5 a40_8_3_3_6 a40_8_3_3_7
private def a40_64_3_4 : T64 Nfa4SignedOp := T64.mk a40_8_3_4_0 a40_8_3_4_1 a40_8_3_3_2 a40_8_3_4_3 a40_d8 a40_8_3_4_5 a40_8_3_3_7 a40_8_3_4_7
private def a40_64_3_5 : T64 Nfa4SignedOp := T64.mk a40_8_3_5_0 a40_8_3_5_1 a40_8_3_5_2 a40_d8 a40_8_3_5_4 a40_8_3_4_1 a40_8_3_5_6 a40_8_3_5_7
private def a40_64_3_6 : T64 Nfa4SignedOp := T64.mk a40_8_3_6_0 a40_8_3_6_1 a40_8_3_3_4 a40_8_3_6_3 a40_8_3_6_1 a40_8_3_6_5 a40_8_3_3_4 a40_8_3_6_7
private def a40_64_3_7 : T64 Nfa4SignedOp := T64.mk a40_8_3_7_0 a40_8_3_7_1 a40_8_3_7_2 a40_8_3_7_3 a40_8_3_4_7 a40_8_3_3_7 a40_8_3_7_6 a40_8_3_4_1
private def a40_d512 : T512 Nfa4SignedOp := T512.mk a40_d64 a40_d64 a40_d64 a40_d64 a40_d64 a40_d64 a40_d64 a40_d64
private def a40_512_0 : T512 Nfa4SignedOp := T512.mk a40_64_0_0 a40_64_0_1 a40_64_0_2 a40_64_0_3 a40_64_0_4 a40_64_0_5 a40_64_0_6 a40_64_0_7
private def a40_512_1 : T512 Nfa4SignedOp := T512.mk a40_64_1_0 a40_64_1_1 a40_64_1_2 a40_64_1_3 a40_64_1_4 a40_64_1_5 a40_64_1_6 a40_64_1_7
private def a40_512_2 : T512 Nfa4SignedOp := T512.mk a40_64_2_0 a40_64_2_1 a40_64_2_2 a40_64_2_3 a40_64_2_4 a40_64_2_5 a40_64_2_6 a40_64_2_7
private def a40_512_3 : T512 Nfa4SignedOp := T512.mk a40_64_3_0 a40_64_3_1 a40_64_3_2 a40_64_3_3 a40_64_3_4 a40_64_3_5 a40_64_3_6 a40_64_3_7
private def a40_1024_0 : T1024 Nfa4SignedOp := T1024.mk a40_512_0 a40_512_1
private def a40_1024_1 : T1024 Nfa4SignedOp := T1024.mk a40_512_2 a40_512_3
private def a40Tbl : T2048 Nfa4SignedOp := T2048.mk a40_1024_0 a40_1024_1

def atlas40Signed (a : Nat) : Nfa4SignedOp :=
  match Nat.blt a 512 with
  | true => getT512Unchecked a40_512_0 a
  | false => getT2048 a40Tbl ⟨.id, .id⟩ a

def atlas40Nfa4OpNat (k : Nat) : Nfa4Op := signedOpAt atlas40Signed k
def atlas40NFA4Dec : DecidableNFA 4 := nfa4OfOpDec m4_1 (fun l => atlas40Nfa4OpNat (encLetter l))
def atlas40NFA4 : PromiseSafeNFA 4 := atlas40NFA4Dec.toNFA

def atlas40Trie_0 : WordTrie := (.node 16784386 true (.node 2361759842958982514694 false (.node 549961335811 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 1326683995089223233375690957963932801719918994347364095628181107043391025999362924802116848197205776441079531782393578158006786934329684152534569309109459407775579085437449408339758362064863730006591275465008142335429396235574335 false (.node 20792880479041373819028957583638283561133480733186661408582315783517148494949726194287279388536958621340013923097632 false (.node 3898510352219687135263007236108812139130961993673024971851870892964193704915212548210161031750050655256914160564388216882005954992298411740529266106138327608393844296144816741573671407526978625222049381652674816692369780472316010016990650617600211481670 true .nil (.node 7572923394 true (.node 17213426691 true .nil .nil) .nil)) (.node 5273773058 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 162298900584238812321398311205897 true .nil .nil) .nil)) .nil) .nil)) .nil)) (.node 120450474899657809153095869533658694566204618777134875903231953541357390345644277756569307111114650877342115652518240355597649296649864887055911703426747772853876291756954471462473609593280347993413183784880546825569449637912873032248875107115988875812524857771785017629910424812385092500405255222686175519781471435078744 false (.node 951784753959884554507570126003127963655020017986578362268523167227586353739065563527871345642102210756082558731540092012208485105541604428840152857943927638768028392613480649798259620978266265923351899817547562669035590935624025883054358060937098309 false (.node 484321795654272403313393876278540537769195725046091216927574799914675169403721699801569080221070452367764407112086769746994881316935193762774029893860646776905311061700356557002513811494761420740032541244739969950952342051913013086742443077404048487801802269821926095888412574589201605928781530690995427752981411813393363042721727216733 true .nil (.node 2663425 true (.node 17213426691 true .nil .nil) .nil)) (.node 6297502722 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 687450704899 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 39623755025448929820300917768 true (.node 4836884158379996202677255 true (.node 162298900584238812321845105273865 true (.node 4836884158379996202677255 true (.node 3139317302581665984002655058720047815858057827988061293584 true .nil .nil) (.node 142730928051204 true (.node 4836884158379996202677255 true (.node 3139317302581665984009964027844819731812031459461490019344 true .nil .nil) (.node 2768126631150316862603297683164014578699 true .nil (.node 18934089692535812 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 3139317302581665984009964027844819731812031459461490019344 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil) (.node 582655178059224069 false (.node 11340969279411213226815957158888757134363660 true .nil (.node 3729034320899 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 19286395848410464972675383625636547389183742681734387880430609 true .nil (.node 11265 true (.node 162298900584238812322326233744393 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 88951845716226524990493319718035034397496926506782356407311247244108739578432534 true .nil (.node 103755140594457574927714006955181121007911643334792777195696322926237143971925014 true .nil .nil))) (.node 77403935422329814243616059520220779799037704477503130639 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 253504467098900646058219957003028561256984573500691597953765696204242431074132189962490714603620822397268332646949029992812194979567234038424841921889385892561527680642610989581158029150321698251830 true .nil (.node 5863852877763051905730415486946767500711076359967080161687325133048160593639318243006846219757061033888024289626266739486560997775666348955788231966013234707754041365362465816110868764876676455355337797154664064499316700221 true .nil (.node 85823508012492797693666756671665991249063534682548127117022688057033069300641880264761705270649754252334332510071363572235534450647234183168794367246638471670458451896983127295018806000558074801054263168790543418 true .nil (.node 44325560946036517034191059839928283677858430419428388789509493510710704359798833049859325344697037577047222362773682505315059049832161584876478797292536757379626061114152167959948780693180415786318590960199915197880215549709759801835051175054143030509164469684069350035776878939213 true .nil (.node 1997167895803812570745928313746261420099788216165967431105811580973494771636792252828277594985568285128693556120554508459215896283522396972050307734973732356807079559995232282012181854938133168651092735790351937468445232929119138666787905 true .nil (.node 14951909443095055990228755841797878200990049549622860872589897600347509620428482690942760055467427270863958835582586599931035599961087164255717086292187037945821034660822281107363508859021069936805705654492403146689237450422566179083566914792342405619426562566097543605302242187899233868177214545 true .nil .nil))))))) .nil) (.node 266571626182649954318710335343378090476955834461410662746135029637277248340117404438512270775024609603686505502 false (.node 1025 false (.node 593960005321026038024348057894338544543864249462726588357293880786629871180597881992658168002018610992266383418496592191362838640317022474200494200781468728452881733263595085776389006743010184228938663641085656220190590117215432441435145823826955820194558571853666572129651913893852172709791979198302233684 true .nil (.node 13743845172383639017424925071348282588971037577780230353670534241500754262364743405940574385023863924048608159242441592878155556806885611314574778943210631233722940828109734949618887768651571683193840038840316015373286884492097354824781175451800363128946067482983830813244605132932800921035101225914222231739135964580193408171127899 true .nil (.node 201157424843697320750376382516751013125465193957990955981693136940868401299933790349518581632021352188808780065329291300983450530267860759865549749543347091072460603701570323021283390318301362413379937591182644849199356185629667006976265114484181397316704830690275565459342003295411143266056051275724913111971748549082200 true .nil (.node 103923367384606015954135032486071225083227094910092762032585746790345228038869854855495391603089741180267787510042751549151914322048801795159601422908478396164073103236465047163001341617691323410473804592388434177586947082367661833645303076020847230425186418535673473410533810190158192454611257201697202000157607790228237574626903941348091940891570480813648119710600208264482669223468862571 true .nil (.node 4682486939352602668130274005772170036124436972056383987967341554813976209947795097295807808629437435337272491169303003129463709930679663911449701097887217891357964562696167725913376687378253755509008441277212814317369946476246027316070347633408101621451843059529808256534333558961830768043291730712528987831635952684999278830669799617643415614559 true .nil (.node 1328512228042303923414540807077996802381718249077148257130901256077058435844564393224942225494304699267609298654770213022896776830655915341256908784801553381649892757996304661877546262454901358397807335115391355379168561857967880402418413192720152185165223027204495963374233201584282101338982884263677814601529270514800443017088973366408369425551116372291882083 true .nil (.node 35064099198919834748619920705502848254302005375351443614130046986322992823385407859368662081113117475663460329897276513417661893862810119725170665042031876963763933446899474435182564048229008302965786154320248843112711539621895136527813957649540373172131734797816032137097492161233485089694731110368453708447274216719188497712063532381542805914762374600290676448454759823202186731819413348837587123440751 true .nil (.node 15404769158889499123737713813144218528427579512741369109430273287583523197223926556209928184909736398385662162377747350915847309112406071928255117326732032081772694777989484142561997011370714183445639159050177278095990060762853325441836098779109058384187350653191315658363382783991047584691994982960970406306924821354649304747911539141068153877791415864212021674969672761627124180358954537350671537668695541408410629554591801709651541822822215319211025499891197225825913386049093488793356333235703839749986631263056015457373760246806859892416775102050081692616790776230839540072779441460125157430546564645492053380970927599264702386376069906987746483 false (.node 33557506 true .nil (.node 71311604053547066318197791178570996929776312415905518226921462132436271956411127403918418968880094782508364457981562860300084300243404354697755153431879221840530077348448650177453340945589016331612454521334660790646119584576574447758189425053017258586558175665124597510738874006649138349250066683453337760820918398588814538466901606499278719855587910255915336996806306827113969307221716964190989201653922290633619394605362866515515285821573078996225765432822343269017925521397916427464872770231467195403284646228254335917031916140238868171218570148019713381800775804500906428362965745217681283100456681137558391711318848249991383089159934339067394986983471025473692546265333248084870140134369023709762992377866093299125859860793234635 true .nil .nil)) .nil)))))))) (.node 63391635009076978539172515142227294126798461184872760261232614301695309490554620951 false (.node 1896239249031551879259373300051700547908233456285954834114866411642605762725356328595289075543497165387375015294222378084859399346681505951964270063278890102557741 false (.node 13961594183865616945662982830614470306932829962392207687970373703825019866665666270730407560151554424592060311797218680215822065225745624267786085936468911197663679221525851392761060342229871641158394414355992442561252255476491972868310082 false (.node 33557506 true .nil (.node 206212958211 false (.node 21631996058972932876781526004040251483987170949355642085136233514452107543929814949972601772706575262748 true .nil (.node 494255042611400384864514647359868988763708106513487952155433335508784492433928036090874650584513481848756130417702233582828794915 true .nil .nil)) (.node 319720211447957622988713341427557698328455803917 false (.node 10931569529489783648017950167823660089344448493976733181990841795932876055465489389623061206119879081888702048618672831744994855306303521311194326933330502710400895275928838944869343294370615969628930022876052372569792846550575828143973867919595836329739019256817648541409390811159283778696241384278599348089829635013970484538437211680625666709293529296555017845030699980218696809 false (.node 33557506 true .nil (.node 33670468160340089643965706860918886722537953454350407687690724053900390567449437742895131031801541988083444638751 true .nil .nil)) (.node 8940684290 true (.node 17213426691 true .nil .nil) .nil)) .nil))) (.node 1266689 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393816493066 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640951704976255931031952059905630303141068768721825593363477 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 3612349442 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525503464448595511233795987390387952024304206110794717291477145023292226481947675 false (.node 33557506 true .nil (.node 206212958211 false (.node 21631996058972932876781526004040251483987170949355642085136233514452107543929814949972601772706575262748 true .nil (.node 494255042611400384864514647359868988763708106513487952155433335508784492433928036090874650584513481848756130417702233582828794915 true .nil .nil)) (.node 19056809630868293225092490996572836336651 true (.node 4836884158379996202677255 true .nil .nil) .nil))) (.node 11265 true (.node 215732242341683068331492618304457477659842362085070648557173219822611 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666335192338991231669179881350307280832449552 true .nil (.node 1764935254326173948344294180388028353934986780509194368870425939639298887458178868522723186403469176692625157721604355497350072755417098430282612083753 true .nil .nil)) .nil) (.node 17959140767688176920277717492608502959248888786147945229571618730964678973155895613205017204975185967957579911418527325155364430796998839334 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil)) (.node 580825109556784133 false (.node 673702260709448279483149954802779146 false (.node 33557506 true .nil (.node 206212958211 false (.node 253504467098900646058219957003028561256984573500691597953765696204242431074132189962490714603620822397268332646949029992812194979567234038424841921889385892561527680642610989581158029150321698251830 true .nil (.node 5863852877763051905730415486946767500711076359967080161687325133048160593639318243006846219757061033888024289626266739486560997775666348955788231966013234707754041365362465816110868764876676455355337797154664064499316700221 true .nil (.node 85823508012492797693666756671665991249063534682548127117022688057033069300641880264761705270649754252334332510071363572235534450647234183168794367246638471670458451896983127295018806000558074801054263168790543418 true .nil .nil))) .nil)) (.node 2972927087619 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1149558773542074261464909475674394439940748254952555535 false (.node 33557506 true .nil (.node 206212958211 false (.node 253504467098900646058219957003028561256984573500691597953765696204242431074132189962490714603620822397268332646949029992812194979567234038424841921889385892561527680642610989581158029150321698251830 true .nil (.node 5863852877763051905730415486946767500711076359967080161687325133048160593639318243006846219757061033888024289626266739486560997775666348955788231966013234707754041365362465816110868764876676455355337797154664064499316700221 true .nil (.node 85823508012492797693666756671665991249063534682548127117022688057033069300641880264761705270649754252334332510071363572235534450647234183168794367246638471670458451896983127295018806000558074801054263168790543418 true .nil .nil))) .nil)) (.node 11265 true (.node 162298900584238812321845105273865 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 766434888325602084760347116214607806880105756044037135 true .nil (.node 25671557350996322547073874451397154180474614191643787671985739192601619 true .nil .nil)) .nil) (.node 279384675420812490161267180355351988826385892257786566282256 true .nil .nil)) (.node 142730928178180 true (.node 4836884158379996202677255 true (.node 187117892657617687225935699215222581136943784920078 false (.node 33557506 true .nil (.node 88951845711480257677686416681724827785450455783063724051327206072617730756840470 true .nil .nil)) .nil) (.node 164993204543013385689455132673033 false (.node 33557506 true .nil (.node 88951845711480257677686416681724827785450455783063724051327206072617730756840470 true .nil .nil)) (.node 28929510397842436 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 187117892657617687225935699215222581136943784920078 false (.node 33557506 true .nil (.node 88951845711480257677686416681724827785450455783063724051327206072617730756840470 true .nil .nil)) .nil) .nil)) .nil) .nil))) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 159857719518026690766261891001217518733933206734736131124788482619411735003183753101483406088709208340404681020772298017389788022039374960138543281193 false (.node 1626689150005832387155728013644170046828813697436835628268614057050309247574329386034971567978165533180126349500571791358650137590637183901619735155518822355912115754795083828869058157767219425789545491043017753553323062789311334886106984513980326094396746415079971823123058990380349718723150476031684550195690566451454594800660684040921266886114168838404105625250471614189709805512351296384531247994527921482642098821723951703178174801871172973078966845747695014352240362298971876022855306062744705186992133387328863888701485807955327738690758686241418085941329069530640913995441110841692537564528086504609032677115581127842560128874446629468805079679475236617412007239477802724917291601681319033207956389026894345305060973546698 true .nil (.node 4377630854336939615123402639793471609457426481055465159654209150004507110062936793146469489690 false (.node 20792880479041373819028957583638283561133480733186661408582315783517148494949726194287279388536958621340013922843680 false (.node 951784753959884554507570126003127963655020017986578362268523167227586353739065563527871345642102210756082558731540092012208485105541604428840152857943927638768028392613480649798259620978266265923351899817547562669035590935624025883054358060937088069 false (.node 484321795654272403313393876278540537769195725046091216927574799914675169403721699801569080221070452367764407112086769746994881316935193762774029893860646776905311061700356557002513811494761420740032541244739969950952342051913013086742443077404048487801802269821926095888412574589201605928781530690995427752981411813393363042721651692637 true .nil (.node 2653185 true (.node 17213426691 true .nil .nil) .nil)) (.node 6247160834 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 4359160834 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 162298900584238812321398311205897 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil) .nil)) .nil)) (.node 1065516907523 true (.node 1025 false (.node 1180879921479503852550 true (.node 162298900584238812321845105273865 true (.node 4836884158379996202677255 true (.node 3139317302581665984002655058720047815858057827988061293584 true .nil .nil) (.node 142730928026628 true (.node 4836884158379996202677255 true (.node 3139317302581665984009964027844819731812031459461490019344 true .nil .nil) (.node 2768126631150316862603297683164014578699 true .nil (.node 17104193047534596 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 3139317302581665984009964027844819731812031459461490019344 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil) (.node 4435921919128280123654181044303320950410585589132714947456539626453465340202905513340244351288399241077382623117646843737590694285726046631979434250147761180634529248209702169368098476412374365646283819827950402076444105597889483061943519245640956506670497689689517203633616858639677664855937312259096515506531749256170938025621061686144219995576267784724858273512312072990725644683416008097594499063366418309236786487595289816099650899554136839581790041819957337268275407765500281811419291990973658425712007001022496800569920394317175559573596782183148295355994334025005973276868842051865475976268660313947809303367618430790509223035946490751754973327834934708774527276321304829725008375665217718876924793481809855483529740770553423276943289796595270995929190051326419076710912347152433070360768489038240292445458608242606260326244804866846450976227913432986478605907612872645811585321900416264351574241683775623880193364305132451024503422856374560426845163521250681154643909654595557386581379822141467852930855426145301523527250255449700924943691938038348895704548117679356219846124086459788925986597167338754951619627549141106510042312973038746818100854215862149228446268689053170153327679095737935463728371174771282768183833040305017593801977526940436774768008516980173173595726865725892630776256883759762883157135945230556214023867519170445358277216533163355899529410152871898124734705628762501724463872325777473381369183197149136906941063207800816573626796376801177929992232806293522938257858322415158521234484863690773600683175949487799269128612853550019871263544053526709694991505451845685851433390141359969460821549341297920551866349834881323765194 true .nil .nil)) .nil) .nil)))) .nil) .nil)
def atlas40Trie_1 : WordTrie := (.node 79262014798973390169418237960 false (.node 1065516907523 false (.node 2107656573457633423832943800873641079635906520482380052305808606929394236533152072610230167538003962365545330813591538886600021739237736470000636545819780709136704659229056619682159253408134072295087087304947641628931778193389786921272961927511052125254 false (.node 1896239249031551879259373300051700547908233456285954834114866411642605762725356328595289075543497165387375015294222378084859399346681505951964270063278890103014445 false (.node 13961594183865616945662982830614470306932829962392207687970373703825019866665666270730407560151554424592060311797218680215822065225745624267786085936468911197663679221525851392761060342229871641158394414355992442561252255476491972868310082 false (.node 33557506 true .nil (.node 319720211447957622988713341427557698328456592397 false (.node 183401303215268470056065121842813795229511110784322351568627662832193783083772496035414256436293733250728442229317975731517435606362600338598510440935103443360981266637637731607285064227807408175513998842676471881915889661833865593150328680442529978804678749699789162191310294067234514360483040092181065440362259189830545836726021402803579825525826748410631590269934580199324801875053675 true .nil (.node 12909691906 true .nil .nil)) .nil)) (.node 1827841 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393817689098 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 5173087234 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525503464448595511233795987390387952024304206110794717291477145023292226481947675 false (.node 33557506 true .nil (.node 19056809630868293225092490996572837532683 true .nil .nil)) (.node 11265 true (.node 215732242341683068331492618304457477659842362085070648557173219822611 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 582655178059203589 false (.node 11340969279411213226815957158888757134363660 true .nil (.node 3350976508931 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 19286395848410464972675383625636547389183742681734387880430609 true .nil (.node 11265 true (.node 162298900584238812322326233744393 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 88951845716226524990493319718035034397496926506782356407311247244108739578432534 true .nil (.node 103755140594457574927714006955181121007911643334792777195696322926237143971925014 true .nil .nil))) (.node 77403935422329814243616059520220779799037704477503130639 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 1512310975491 true (.node 1025 false (.node 1180879921479503852550 true (.node 3139317302581665984002655058720047815858057827988061293584 true .nil .nil) (.node 19896308104666079704100131596602566546757812475640044825875163070687153095161928359702531558609443762192439812375972457782838453201072307628932773019017802351811589217012757600125646780335971570605966464384375917182121575183422 false (.node 1156489823475254815068528438528010991708132503477231652352986421196629198619780791051795039274609139411680445903738857479275564438457815998020551855688904810988359345987811533036683684812132117252036067960181363912426797718376162746207801646175442096171512391920098213473109646604791908996519046977606067331069392660740917038774481314587326167004869227948496867088334059870927184706556666826344615331682883152356006632085788922576603708521898506382916991686784817061263242682369225615370936023710681495475245199137012883264032664174289336934627803889706326219809222136946673008200293462409460129426002666845573231603826949532983695650241246132558963843717602848655636682464787399864937145471626541223972569836445640402813594856617103392274696495606858477134632316217394435936749126034444254806855220959542009761331949893130464522376054517965568769010942264811462115158105809903692522592121835600200866610136030185115128089757136478454696571278326404207769682119554698536448429343363957335190035070620303304059663591069049865401823644507316520098159884997745943129833697534746635601639585375014673489439798533288000274252215589599813615207912635145585111461455583323823650867190022212092546335646830707122453760767520576668238145864567930983967140078871131943009137530427866408599666783123566972738284033844983961005031826448785686995575880339693051354412729711224666130805447000968640581755756296767345943256592726190131972362049184931530771445591318064127089347231936892658237601113031986190633331872605479143569179257333465410066638849765709102197778970864791011931441285118957068559073256565739790989143784745017280714318977780577261884955700099555817448938352703546027089338154286747158920645170622993856134819876316 true .nil (.node 63391635009076978539172515142227294126798461184872760261232614301695309490555386903 false (.node 1896239249031551879259373300051700547908233456285954834114866411642605762725356328595289075543497165387375015294222378084859399346681505951964270063278890103680045 false (.node 234236681327057170470648126153510381064998385770325945097939561229792384507341082807958525404695621317136707736049285997215773405858423099395489005550701200448022241654251058400253145750624478175988873302843986103217722320616288751077776726953028 true .nil (.node 2616321 true (.node 17213426691 true .nil .nil) .nil)) (.node 7472231426 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233813997894482003603488742959501362470427789278360910804787599144065593061499016436517918 true .nil .nil)) .nil) .nil)) .nil)) .nil)) (.node 142730928006148 true (.node 4836884158379996202677255 true (.node 3139317302581665984009964027844819731812031459461490019344 true .nil .nil) (.node 2768126631150316862603297683164014578699 true .nil (.node 15414896435160068 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 3139317302581665984009964027844819731812031459461490019344 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 1993439446019 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 659790778130837986697683733221424005778422348510566634057531745312597842670904986131192667199872093815437958266059193890503536497165975685955436385563766539073535409721000939776227775520147925169740850748772421044351725833574243699981230642009392266608222184082454713742405475685484070740002361693943995898032430167 true .nil .nil)) (.node 88976903574455977786647176368371396321422715167598772628289592663402730643621039706950198837838769037357991465115699047075314255287315482675554213217539600604349615453981204578770886566933755894181845960972767994757357144127402844699967183805276914886051399326287203737086652307352741536071867975063879528036384248483969255247381927617665680323516613987202042259452867686 true .nil .nil)) (.node 26642984055450123922886970460833975166787888603007018843374431207750046914800866319973379081234008561943732767675346012042409501610605231811172953827534348655729208293602574103225012481283918167294251271934388310371231717706533606459766537328308434071475720040437848392503881526763213798648836209037168323320745408836696 false (.node 1063535153140446429579061747804418034660829171766226231418915996384231373509915977839146009 true .nil (.node 36311707663363 true .nil .nil)) (.node 2955730224131 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 206212958211 false (.node 49895146299220670917113215984537152600824796003276387728945189037580829200161009849694884833234182891113501 true .nil (.node 33512699893524149076493324609372267860098103119765330612946930882905319547652524275353518775694844108428087794940282981767105069052249723700334246164656456154289468097949674936798049810805427253 true .nil (.node 455716390840880480607944147271167455158705637107664590985865209267220104743867509038559750734190739929340090797127614693523469509398400514530070016167729392292814819336503432457502917495305022513399854254770941737171286407295005591163755718259561732508002579258912838993268846943249894479 true .nil (.node 131749546944256010829968011866243264797792964597011424179444460497866032668833414267243816772494777794220992186658961098481842395600682882509890135719857613595059779862122015277973875371484336210249954459514493256382046336748264530771323931926353979829064124390124173855464020674296969799957379358711195401968496202872395274165905352705304535340108033771525660554284203330250545693250817131 true .nil .nil)))) (.node 6184288298753355439169050910993580756214376567453569125730078408247870484 false (.node 33557506 true .nil (.node 206212958211 false (.node 15254881517613331749688113586376114406408194323551893368879158553943547674826555752471124035725167482808539205581968247841 true .nil (.node 184522452650134219575328226511376950207030505054056912649740245982266832233739882585940267768157667886278928085339352139651460845539342710447111529894054226264307769168695547956315260120153717957710970539428991208507 true .nil (.node 51848578580845157011862882762893028390537758300376059292010480548518116486450419567408787985290142126620588516904697520984191745257613845426415964906176806833161220674524696357963056318055991127102910546248672537681942599711374944690953018338122770888883919938665218507617898457030032978078367344412316687104875695191 true .nil .nil))) (.node 103755140594457574927714028418912366853567268691808409912480957323777542440616982 false (.node 33557506 true .nil (.node 206212958211 false (.node 4793652237832665860077932659821786817062163517000128654155767986572572273659087215126171764583741168140422648572848117796621164914674725 true .nil (.node 1224383354253369033203198319232418165800352131356671135888383795593942355705661670031835015069373667766921497307962266948794279305903725871317889718504063354677405058046362777690158840299659204538108923258480916549231838475009766973246529 true .nil .nil)) (.node 1740722404863583137398442756716909001293325992718781455238646551851015579196567760929816 false (.node 33557506 true .nil (.node 2636779535454571263097536664596973454438913653945823230516828278259078998562633007153431907066387153100224099130672977502984162164885537568165884270447331118124 true .nil (.node 29204475782435784830091353919196149760528999992565204642778984595049501615873890899968567280666 false (.node 33557506 true .nil (.node 489969798368694168223966002338795781350343748507469973711396920041940266537951683947090243879646004252 false (.node 33557506 true .nil (.node 19056809630868293225092490996572835687435 true (.node 4836884158379996202677255 true .nil (.node 162247643525764100 true .nil .nil)) .nil)) .nil)) .nil))) .nil))) .nil))) .nil))) (.node 5847066067474028738633321156633996257738088252429 false (.node 33557506 true .nil (.node 206212958211 false (.node 15254881517613331749688113586376114406408194323551893368879158553943547674826555752471124035725167482808539205581968247841 true .nil (.node 184522452650134219575328226511376950207030505054056912649740245982266832233739882585940267768157667886278928085339352139651460845539342710447111529894054226264307769168695547956315260120153717957710970539428991208507 true .nil (.node 51848578580845157011862882762893028390537758300376059292010480548518116486450419567408787985290142126620588516904697520984191745257613845426415964906176806833161220674524696357963056318055991127102910546248672537681942599711374944690953018338122770888883919938665218507617898457030032978078367344412316687104875695191 true .nil .nil))) (.node 103755140594457574927714028418912366853567268691808409912480957323777542440616982 false (.node 33557506 true .nil (.node 206212958211 false (.node 4793652237832665860077932659821786817062163517000128654155767986572572273659087215126171764583741168140422648572848117796621164914674725 true .nil (.node 1224383354253369033203198319232418165800352131356671135888383795593942355705661670031835015069373667766921497307962266948794279305903725871317889718504063354677405058046362777690158840299659204538108923258480916549231838475009766973246529 true .nil .nil)) (.node 1740722404863583137398442756716909001293325992718781455238646551851015579196567760929816 false (.node 33557506 true .nil (.node 2636779535454571263097536664596973454438913653945823230516828278259078998562633007153431907066387153100224099130672977502984162164885537568165884270447331118124 true .nil (.node 29204475782435784830091353919196149760528999992565204642778984595049501615873890899968567280666 false (.node 33557506 true .nil (.node 489969798368694168223966002338795781350343748507469973711396920041940266537951683947090243879646004252 false (.node 33557506 true .nil (.node 19056809630868293225092490996572835361803 true (.node 1025 false (.node 1180879921479503852550 true .nil (.node 130851894803144796820859296734644485878047667448539765143026624111072551384558408869612402502684064569999199412053359610409779084979124260728672959218695980431442136928372838344018721057236423782047359047615764532277913142322002013767420741585072868567422815181463815073401426842833319542405039800222368086723139473101973443831673290233177001692314047314134855366056824786693515477618743729708432184916257763760933298431402737697074027544809561259472145829225339273523462807458138422891955692194204874082283298230610635761072538629040019669886004918584158306876736696458699489369026144095981527340432391446397895111858485048464917414126435928624730384985339950205721617317458290974733970041121096402998992687752551030200419338819910553053253852635104060387023370587331020469077587879803169777119343039844652748244398834640369286096359765449189674805009494990663032047 true .nil (.node 3053337829234385626436856095402921676905288420536885550744715574172040284748038210852921150755493220336745101951584204242723100753265983883727371166639890554402346318644897438332426098506023248895731962189583865178306463294984410340568463267009438996811727274207782100056750425430638274817950321806343741565235486223156555076415703666517357629494717303627123420217898641798794267766977741875079459077485171955733510172416309102859158380575240941154904399019148356531243224261408200780458390870106318194108459755580487217809663699180424182344851649717432466935900958927988268116495209683289631800188960243131720745193475117895095184782119849495347814389527772974599625547392351308205971238583504989233379294627677054261626726479436233544341724205516737037578289584430037825050865090299175966382291591538124410261263990302112105959325911682610156975136505655389294781799441386589666042974319862 true .nil .nil))) .nil) .nil)) .nil)) .nil))) .nil))) .nil))) .nil)) (.node 83943676206828088931801167450084161064058298575436207655695015792093846548 false (.node 1025 false (.node 146723255965664419985618728847328897835500585221978344638449346541287149808078317570391126256502476637686915052315776261138756019069357645577347491098145843576841151404158973247886784206814359256294121808729670995202252472639168143516858962239094132402026787786836747916960300708283446962287619020578766250757103297927014047215171908688882228407878039703869256270015799957444934750134532455870790851261876210247733606885986227323082443883189150459204557001271401064752824542566702864234659210359236139729083208883796640208248190098 true .nil (.node 3417407908682705387750246928287508284734675222128118845937521806377726141009755296840686494668344849089652979367185035149019843206378661872559018188523790153291422989539050323941126376406176835398025234352690678183293517222440749137975784375260512977234910925264322452923046187086243408027661788024433271375554685345957019808696639739206330940161543841035782161989995820687468658835561853074238184053077619414399352493356406536052008708446702019008823482937608335851554981022962326686969582167094159463348973046809866615509894913503322652061502382974973081 true .nil (.node 3007170462475826269917773436447131979906155176116788970985983840206150144541162547546668314501390796935922674785666159158323178139989105935532127879300652985628590538424242304779315530529142116380548408056411959175930093443754415720825898761315699829737152767252373752643032775089314642594018030619324028736429738362643590970389503466745515269496699808288190022842588059406378356193910492305929941921149500456022443897220154047176200992322018279100861384283560989500078131473490703619689806281985623454237670703496334363484270965050319276293584567579457294961086261186372827510961490028896660233592260828213587426811889146141216825667066598564490449260724084610677775124793595519456458077650190994650176503341386949 true .nil .nil))) (.node 1665690660970475965298306641737513086653844307012263275446530943789609607432571931790706112806064795341644418750977190499700100687503564622062609849840012279376290343226103519907247560709694479383079777917567141396007639731865937585874677552779831986785502279750800418896000690861547443297634526484693260220650582597644640146445958555636543701730433208424410921794338781659856747827497152398745668674442017247296399344646527791134188511238530211754797602198735550417757216213301482812543663318502538 true .nil .nil)) .nil)))))) .nil)
def atlas40Trie_2 : WordTrie := (.node 79262014798973390169418237960 false (.node 3764164625869052363528327922696 false (.node 316020439029823094991959120210190626543976436636551975723256531986 false (.node 63391635009076978539172515142227294126798461184872760261232614301695309490554635287 false (.node 113024666847679130986891585591536792988075819986221482402972365119612560434660692727284972402065823399268091636562897082235124203908819188257687001447298091 false (.node 76031316417108989325199341466954491735553798554543745139915105200555569482540041711608408460486264910582022317652690389096247025049378235024990734618560666549013742877394346680218685040437956190734375604777034257633307767762025235461962676977167971348066085971320678615726451789 false (.node 39516866536704347444659934657312516812007396455260129111168975083989479457591150938921625253869640232095727623301738390868645718704788428306984901043032458002303665659709867206456464774433494002300063617741673060229285722795042788547636007203954728753491037380914538597618425900233950186490922734362435235119108690309239675930265227865417477793449404123375585985637 false (.node 33557506 true .nil (.node 33670468160340089643965706860918886722537953454350407687690724053900390567449437742895131031801538333100954354719 true .nil .nil)) (.node 9116902402 true (.node 17213426691 true .nil .nil) .nil)) (.node 21807601841155 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 22526217161299963792306993766066373548860532644499948063631071116737578930188391874691066338326081607223848333210223400287006846686182953192420825340225706948961982375466754574719760564393760153381421456618286945442354296887910309425321786023487175112264775 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 3704650754 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525503464448595511233795987390387952024304206110794717291477145023292226481947675 false (.node 33557506 true .nil (.node 19056809630868293225092490996572836391947 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068331492618304457477659842362085070648557173219822611 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666335192338991231669179881350307280832449552 true .nil (.node 1764935254326173948344294180388028353934986780509194368870425939639298887458178868522723186403469176692625157721604355497350072755417098430282612083753 true .nil .nil)) .nil) (.node 17959140767688176920277717492608502959248888786147945229571618730964678973155895613205017204975185967957579911418527325155364430796998839334 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 10809238213635 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525572230151026423557318531685945654040561727228370486502697129610783172503305243 false (.node 258498439954104162967651015506423589552978553599108749607221483238737488252429135776792 true .nil (.node 37377211984899 true .nil .nil)) (.node 11265 true (.node 1018766710508675825351357510292230813800853554645558258993864127060486460442345416689714201 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258373885048891828610402665147230755321093735009081905767411452410981493728848784986705524460960271834699220415122020555641635055698947204267062631428184149366335856607548284230301232940826481139361316475282594396535340535890975738495503432 true .nil .nil)) (.node 941281644202388056904848171871377245920130589704079357104942288729838627770179503720431254710797572514652650047543670247483781727489733123202387743455836060604651179670819647522790636439996821928017760613209579993109619701081255622741057 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092481564824416814091 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 67703388249882910177363975 false (.node 8752810194297397974314551509455570692212641390737047730650664129405534713154224267544370080078560661712881596487857567831171956897183141442828863354619465003693135686935617105356247664834921099644768366248980956031939373271427687945950291123480170380045592755263766084938485148786500276746575318137007182375218511031692522690583304505428561973379776330278434222176356322596720868303847338226112233740663573633190187076742838518078383492618693082733759517096214063077899387649440820994842221084202200768445028801804204848272 true .nil (.node 203836959230050073854384251899010820071384956970889631970110694396332672526468263499513757734671063267591420817288422177040808577920607330914270869589158023724953939292588830233304795835357319382202244310668373978609061458191232808965650875634338054254693567491542857114444429207553232211639605983408258993156032846435827448280161580833050454607754190706615329313381197353811572641120502639111586233511805324065530049404631643794290653435222110214634219787024850703023688750161210255695138299858498632523596143154143149682600674957531085240860161175 true .nil .nil)) .nil)) (.node 8752810194297397974314551509455570692212641390737047730650664129405534713154224267544370080078560661712881596487857567831171956897183141442828863354619465003693135686935617105356247664834921099644768366248980956031939373271427687945950291123480170380045592755263766084938485148786500276746575318137007182375218511031692522690583304505428561973379776330278434222176356322596720868303847338226112233740663573633190187076742838518078383492618693082733759517096214063077899387649440820994842221084202200768445028801804204848272 true .nil (.node 203836959230050073854384251899010820071384956970889631970110694396332672526468263499513757734671063267591420817288422177040808577920607330914270869589158023724953939292588830233304795835357319382202244310668373978609061458191232808965650875634338054254693567491542857114444429207553232211639605983408258993156032846435827448280161580833050454607754190706615329313381197353811572641120502639111586233511805324065530049404631643794290653435222110214634219787024850703023688750161210255695138299858498632523596143154143149682600674957531085240860161175 true .nil (.node 18645985104832364901959175589484948058498592425046047194004176993892929568531164979677655615712070104134298309144478709770126099300281794975769653118499736513677610116224785691666459684057838521640786134229651850483718062834483320984819138204165766452090472560908822107666658502063734301782046660631733456381537736648175251643387515919417293084407576388989833265189303880339838496613415969575053515572959901157784404909549067605619971931112759234720465695355367137101959686405711203457043590755641175027620763719199247856253928987169694598498278269021849945308459653861755776315144320767448036516 true .nil .nil)))) .nil)) (.node 1122085096821664089655999495 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 45683079262113696894277539607384686635624956941 false (.node 316020439029823094991959120210190626543976436636551975723256634386 false (.node 63391635009076978539172515142227294126798461184872760261232614301695309490554788887 false (.node 113024666847679130986891585591536792988075819986221482402972365119612560434660692727284972402065823399268091636562897082235124203908819188257687001447521323 false (.node 832363804186633434055272263325681321678667467115958779029779632528512111776038536036654026629808667100783445338925300120911618915688491943227473946402340441607490529248662551165878201342314993678139302596665209501302204249011127360 false (.node 33557506 true .nil (.node 319720211447957622988713341427557698329118901261 false (.node 662983005529460765218107770291618074058679483927533522285969907482709638587569578990890913955225790016160155013299898159095696850185475696006799993537580842915577096364734939454036704117062006511292664128593481132847736097048556592706015582238304538518729888203677491592581416908219432811998492753709198225604072224795220838852060665187327955115904038049162855205943905383 true .nil (.node 11004900354 true .nil .nil)) .nil)) (.node 26035158649859 true (.node 1025 false (.node 33557506 true .nil (.node 430533571248138029951258373885048891828610402665147230755321093735009081905767411452410981493728848784986705524460960271834699220415122020555641635055698947204267062631428184149366335856607548284230301232940826481139361316475282594396535340535890975738495503432 true .nil .nil)) .nil) .nil)) (.node 4434682882 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525503464448595511233795987390387952024304206110794717291477145023292226481947675 false (.node 33557506 true .nil (.node 19056809630868293225092490996572836953099 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068331492618304457477659842362085070648557173219822611 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 12734012886019 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525572230151026423557318531685945654040561727228370486502697129610783172503671835 false (.node 258498439954104162967651015506423589552978553599108749607221483238737488252429135776792 true .nil (.node 45110452302851 true .nil .nil)) (.node 11265 true (.node 1018766710508675825351357510292230813800853554645558258993864127060486460442345416689714201 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258373885048891828610402665147230755321093735009081905767411452410981493728848784986705524460960271834699220415122020555641635055698947204267062631428184149366335856607548284230301232940826481139361316475282594396535340535890975738495503432 true .nil .nil)) (.node 941281644202388056904848171871377245920130589704079357104942288729838627770179503720431254710797572514652650047543670247483781727489733123202387743455836060604651179670819647522790636439996821928017760613209579993109619701081255622741057 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685843073827128679688064956336769404535573522 true .nil .nil)) (.node 62646365181834837910902261993306172799209132301253382595576696083402471786694859044616793182003135514137640262817075914261813842332660442355600427576793073390904113303724468937377852392652976167438884883548578752479156374237220219366275540956620188982912989547233906595487679308240115442562484447492436930786456195101125757870923993956552715605929449379945098921556017813514468877288030931658947837873127848579262852471924 true .nil .nil)) .nil) (.node 529272534886419715420902249235610780550667540517768372863608271818199347538836742886772743310037840366548938007799586141886897312167191520569960431636154825157424927646722393875205192768367712480777503723209544598298342718607328695261678913335682713305375302692359276191925120471565108222979089582598517195466928150784114932935524523204044492855955845003245552269989220789750777810475860672543876149293884742769 true .nil (.node 12306344280940658924174390398893488095490003569492208500935229504111312102109454529198886858328829233965792828155886490122732217121833421933548176263067901976930596928165446766807069171252502646149713620726794733690824845261964030575949948435225009279884165363988287628299507945399518172388951798617092345992979080063492474515004098057529641588960133341566532206599801132346509752810144970692117934877156536620511968687771360732119053432 true .nil (.node 206721397926553441407853202465604739992226525458457746717139099052752438154692133918910211568108198177023248884446129997568912116666082727186295562267159857835927379923606435529414411084640709276334140174989349627647566894915154168697768070911748309924915813674737046143733429694961688893346150147719135752221544151122100594541244279203301394820764287620703708414884648105887152332287545510663341890701352571867797411360518658084488833277101178 false (.node 157164307509953276671437413870246185331374141250750665588711828047595988694373825107564121588459470103293954030811927169424246415304429458006212255681578 true .nil (.node 19056809630868293225092481564824788294667 true (.node 4836884158379996202677255 true (.node 19705814087964809140330173336009893953345995399812008292446051316480344134825402480236910371917312332529792144378912 true .nil .nil) (.node 17801369689602631561921518047394584340148937005537135289306079421126306876038367841877886781885467 true .nil .nil)) .nil)) (.node 696465976138101921448512446520955016307218650372323569732424688704840304212391519676339140502591744387236846108138460538681429399726089522199893101024756144846310114486763803529413447702951487916123771816131747812019030413721033244764939159087676750427993864390250295933980385015055081357520599433650954294484214319357611351559429441937972673697330981043326168475022562742335845932286208701936978924522176508836261824525804272663011955759635866942439493897153287834290347096185310867697652455841539385776792638501958156957053538516175362050720199085208 true .nil .nil))))) (.node 166023441455082415755106338210825 false (.node 274104037236765677401604327139374358543435510797 false (.node 300968485699789239350069301616983987878219626163295920844062985976957661876302546159507266988301793365021 true .nil (.node 2236212226 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393815184394 true (.node 4836884158379996202677255 true (.node 19705814087964809140263423741143741630146623221453369294716259217295634965045477922615000066736543346655935770659872 true .nil .nil) (.node 916858369584959661945709723459638766713490837811034622668898756370512916 true (.node 4836884158379996202677255 true (.node 19705814087964809140330173336009893953345995399812008292446051316480344134825402480236910371917312332529792144378912 true .nil .nil) (.node 17801369689602631561921518047394584340148937005537135289306079421126306876038367841877886781885467 true .nil .nil)) (.node 107625378468152324 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640951704976255931031952059905630303141068768721825593363477 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949974156497608300432270745206704746068708344337828882 true (.node 4836884158379996202677255 true (.node 12858643671374503870670889077720532489357505300569623514860561 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) (.node 72375589813314152105942298934044350572464772755902329562245671196244047048316895038383128 true .nil (.node 1659729205902240029738291187083544998588791655554383091812287984992503724317386122891085684086136421118753089008671 true .nil (.node 355573695208120926123570843166092595396521967654200983255631863837743301115970219226006371668997260273047896419870039226612059962371621264235052496850476368750614238368335948729214788682115005459555449783866263342139 true .nil .nil)))) .nil) (.node 712988193963438899579270383894543424239930483334162055089439567974979059688469 true .nil (.node 15331021898452113562139419042776511852494701401471235332409787096767129990539168554302604521204455846940 true .nil (.node 1406787941440027878491060938937994132871311870479085786421844133261339891130936746306146976740868158629842961687257977393821567727843415206596144872489 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 4810989767569534190653285938087050806125764579284958471904614357483249076797174529777244474854512126478149225503 true .nil (.node 539077414012189921745700846141043918994814882386154045234478457799182845771710343944108908306604349744201442225783016227240533577592354962004538230429378100460304103510711507704833296683218469399745901155258421449179337001265136295622449063397572809366080785871058205714576785422533554363592125319310444909269844319932740068884031421545429795905750763029273246975443553225831 true .nil .nil)) .nil) (.node 4537691576606857975586172988798526423487105298087482238447804613209433434215183806684367831490865799197635964109113080160351520048333217160876559640728613348131415059029115240421905947195339904472682233355307892996798419330597893593894922354951918001574249824585726542760048242044656734455309814641588403957068892033344377397320768033242960501614848012097706527844 true .nil .nil)) (.node 17801369689602631561921518047394584340148937005537135289306079421126306876038367841877886781885467 true .nil .nil)) (.node 810909979706194154528974431581555061452888432800573548138532673646810623846300446652737018145977962971934316374329422803852298289429984286902785182002098340547580093194435994755366614539386784357036439370350228731333692 true .nil (.node 11877915904726047069982215699114972087878916208544999009212817071569652958448301712906777124649775112496460717835866352815839636615515954316955997635029193353408530429227492655303458784953217738084231128310691605130518139216923482316087495746 true .nil .nil)))))) (.node 1399792915244197791136298985702182698772528294332613460617390662798644272994854587007543245000843092217055599597112479371494435 false (.node 33557506 true .nil (.node 102554495838014226614298642685307750281743165318574783489696920357444248234767892869320141688906779 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092481564824417135627 true (.node 4836884158379996202677255 true (.node 19705814087964809140146611950110440743140173221938062407597274863825497076536969482789118806066032856846064039234592 true .nil .nil) (.node 17617808303703178351715695869520638455300160552882288231017646423678515310187088366194158676741147 true .nil (.node 23016473597735940 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140146611950110440743140173221938062407597274863825497076536969482789118806066032856846064039234592 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil)) (.node 18987723316833879924769321560310793 true (.node 4836884158379996202677255 true (.node 45683079262113693170849080092286155993725008909 true (.node 4836884158379996202677255 true (.node 13369264419544654588334714594120677736507512181251851044699104765310050564648172873651128719751376997414519675100398169881876807556875558302745608788485127587058548359605477325603089058169019212191757491531921609708454369897337926929788477120905620197841048965589019314555710611085623352142603534667130128707055449961964016870925506676958784436487073756214017645208564097234851117755976298023220066626059171069791838069721447808988129533852419927765717442247331948498004132184830077940365971143520217655730783510085032487367657233796207959681383121751366175904078625152970242494970485511556260 true .nil .nil) .nil) .nil) .nil) .nil))) .nil)
def atlas40Trie_3 : WordTrie := (.node 79262014798973390169418237960 false (.node 18987723316833879924769321560310793 false (.node 1025 false (.node 4836884158380047780022279 false (.node 11153095522976976983929069902311629477116940 false (.node 1809693213965381325129650509451963872927251326665405318921185034279447430165 false (.node 316020439029823094991959120210190626543976436636551975723256749074 false (.node 63391635009076978539172515142227294126798461184872760261232614301695309490554967063 false (.node 113024666847679130986891585591536792988075819986221482402972365119612560434660692727284972402065823399268091636562897082235124203908819188257687001447773227 false (.node 76031316417108989325199341466954491735553798554543745139915105200555569482540041711608408460486264910582022317652690389096247025049378235024990734618560666549013742877394346680218685040437956190734375604777034257633307767762025235461962676977167971348066085971320678615727279181 false (.node 662983005529460765218107770291618074058679483927533522285969907482709638587569578990890913955225790016160155013299898159095696850185475696006799993537580842915577096364734939454036704117062006511292664128593481132847736097048556592706015582238304538518729888203677491592581416908219432811998492753709198225604072224795220838852060665187327955115904038049162855205943905383 true .nil (.node 13304085506 true .nil .nil)) (.node 31396779856899 true (.node 17213426691 true .nil .nil) .nil)) (.node 5349293058 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525503464448595511233795987390387952024304206110794717291477145023292226481947675 false (.node 33557506 true .nil (.node 19056809630868293225092490996572837659659 true .nil .nil)) (.node 11265 true (.node 215732242341683068331492618304457477659842362085070648557173219822611 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 15311723295747 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208482080219591427657297423822123830567484900112582803599142039687368891464191245756650834386224002649002049579829405363805098757730456714378023472487805282080584047266867 true .nil (.node 11265 true (.node 1018766710508675825351357510292230813800853554645558258993864127060486460442345416689714201 false (.node 4836884158379996219444231 true .nil (.node 941281644202388056904848171871377245920130589704079357104942288729838627770179503720431254710797572514652650047543670247483781727489733123202387743455836060604651179670819647522790636439996821928017760613209579993109619701081255622741057 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685843073827128679688064956336769404535573522 true .nil .nil)) (.node 166023441455082415755106338210825 false (.node 274104037236765677401604327139374358543435586573 false (.node 300968485699789239350069301616983987878219626163295920844062985976957661876302546159507266988301793365021 true .nil (.node 2664145922 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393815436298 true (.node 4836884158379996202677255 true (.node 19705814087964809140263423741143741630146623221453369294716259217295634965045477922615000066736543346655935770659872 true .nil .nil) (.node 916858369584959661945709723459638766713490837811034622668898756370975764 true (.node 4836884158379996202677255 true (.node 19705814087964809140330173336009893953345995399812008292446051316480344134825402480236910371917312332529792144378912 true .nil .nil) (.node 17801369689602631561921518047394584340148937005537135289306079421126306876038367841877886781885467 true .nil .nil)) (.node 129445841452784644 true .nil .nil))) (.node 11265 true (.node 3619386427930762640951704976255931031952059905630303141068768721825593363477 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949974156497608300432270745206704746068708344337828882 true (.node 4836884158379996202677255 true (.node 12858643671374503870670889077720532489357505300569623514860561 true .nil .nil) .nil) (.node 72375589813314152105942298934044350572464772755902329562245671196244047048316895038383128 true .nil (.node 1659729205902240029738291187083544998588791655554383091812287984992503724317386122891085684086136421118753089008671 true .nil (.node 355573695208120926123570843166092595396521967654200983255631863837743301115970219226006371668997260273047896419870039226612059962371621264235052496850476368750614238368335948729214788682115005459555449783866263342139 true .nil .nil)))) .nil) (.node 712988193963438899579270383894543424239930483334162055089439567974979059688469 true .nil (.node 15331021898452113562139419042776511852494701401471235332409787096767129990539168554302604521204455846940 true .nil (.node 1406787941440027878491060938937994132871311870479085786421844133261339891130936746306146976740868158629842961687257977393821567727843415206596144872489 true (.node 4836884158379996202677255 true .nil .nil) (.node 810909979706194154528974431581555061452888432800573548138532673646810623846300446652737018145977962971934316374329422803852298289429984286902785182002098340547580093194435994755366614539386784357036439370350228731333692 true .nil (.node 11877915904726047069982215699114972087878916208544999009212817071569652958448301712906777124649775112496460717835866352815839636615515954316955997635029193353408530429227492655303458784953217738084231128310691605130518139216923482316087495746 true .nil .nil)))))) (.node 23484628094321599088616573523706430808769642060146526684078021365359233600959406910420304834493169064244218441346462751412088085679141 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092481564824417166347 true (.node 4836884158379996202677255 true (.node 19705814087964809140146611950110440743140173221938062407597274863825497076536969482789118806066032856846064039234592 true .nil .nil) (.node 17617808303703178351715695869520638455300160552882288231017646423678515310187088366194158676741147 true .nil (.node 26254673174885380 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140146611950110440743140173221938062407597274863825497076536969482789118806066032856846064039234592 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil)) (.node 24840998969485555216426310493996954612311832421080190221362386450931539919779584966090896242847409388891757688781296294625183137999596296990663732276895370571998407336716872450477096111504729231975242462070650052072409980767707176732516013686776399117319788068418928531978594024491148971786921012180748587301119003912180718997633686477902551051955296 true .nil (.node 575174473413424078564728526571445054954625508622928423914689759083172486470626812214278045258138035560302458481549646880025357189086098803794461115721964846898542745746894281731146288253662507917026425741959314139168727431176793111233032029472901649918948003182724853185851002500468728609619153740858520550820680458798029666205934891225129941535877470269834449114248830268519 true .nil .nil))) (.node 210985382906248724029017348628848906623049937763974410314977917186967262555124617760558130361613958343520115897503826084199922336512221176657818628340352324139231948105378194227556855967097127516402308101900898456178112323926348113416147196031951600722700142982575497128376064206348772087462486896459667719901976973686445038608462132309085 true .nil (.node 4873100886300034299394602804483248039058435922659697508833947103500240859926688282011737897159068944244692202181966372848445478213962289525402701520896312838410015886669181466457590781320663688391652128774167517396381636325911081086292291401780439483239369085873736060913189845824774837278707210959462147086264962453930799454188700050699886357578929020132554454116 true .nil (.node 81901505233762789407072645434101349439298458521980108444236009492221850743584269509216683929992420631302757366904880007245921078048690710191426143218201091273725082562178739224307071650682927270076283142172345872471248807339463249163039070506047594000031717097928856642719060236067048267454289859346395862271721254907924145420534568390063099735579611550190298088022738022 false (.node 157164307509953276671437413870246185331373733778612554328646789222712445744399575426641885994961902388310393192546069784859305463528209700636236214963242 true .nil (.node 19056809630868293225092481564824787584011 true (.node 4836884158379996202677255 true (.node 19705814087964809140330173336009893953345995399812008292446051316480344134825402480236910371917312332529792144378912 true .nil .nil) (.node 17801369689602631561921518047394584340148937005537135289306079421126306876038367841877886781885467 true .nil .nil)) .nil)) (.node 276476059279658177512801630049641223936019647944288593029146725212523220000267361897280685438818386006392899158432027189515389669777770314270372809800593875335586860068685697274326513458351168424305054930066959241130439802389212661645566357951414214170090326858770483955989570852748758148124968207973562113411467473323793469863025403435604418303312772927922386786065691977153540235887599870724855687929435458372600639053845783533393753996499395147872461992387062519288399361215620 true .nil .nil))))) (.node 166855337385794899502808984501257 false (.node 3236648358073622736456153485446051596210441300269896567824 true .nil (.node 5447398812675 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194425080951713523922031717093153813950687881020540190723093 true .nil (.node 11265 true (.node 187117892657617687226965936127291611202594990457870 false (.node 66919930966007245459376056430511318003768332 false (.node 51765676865890210465136006757510054589429442033684617465343708599438189784612012023996686406207937462383088288127700004602228789907295270 true .nil (.node 2455168022943582194694 false (.node 63391635009076978539172515142227294126798461184872760261232614301695309490555483159 false (.node 113024666847679130986891585591536792988075819986221482402972365119612560434660692727284972402065823399268091636562897082235124203908819188257687001448518699 false (.node 13964747333420853435967058700623833880968486687977337482878883327331473857882742143410728522038052046621937631675342967993360347458191618045787067533164488494384255827159129332020990413611508588976777557753613099488599361961777469082045506 true .nil (.node 46382148606979 true .nil .nil)) (.node 7883398146 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233813997894482003603488742959501362470427789278360910804787599144065593061499016436517918 true .nil .nil)) .nil) .nil)) (.node 22529382900739 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 19056809630868293225092481564824416814091 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 157164307535490273855512690571864846765071252517427140815473170889810871916438175585496403866061966820266602192661547890277368934991941726930270473423914 true .nil (.node 183319465614985956486029217385692923553353932878578803987063610811311953649542715587650627897517215947260417722902324879087893978074397184162420781747242 true .nil .nil))) (.node 213949118560372324644121617810598373913454639993114972992967848200405246596406488715525898657839262186081014607210705133827525667 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 5231630410339104499125714090676115099539594474981032000724627354142764654719473119723005155785997112246587331338353368046510301882747056142560906702338734710189059038944482657164394307453132854890055182647344094317934434018302886161967117429158779457427537409565219971726093511762582617116464360199161446978182902538668544252467585120920498650900640749998058070296431579475365340195941990987275516798962370339616976255055981378511815691182338759511231892464212042584602541518615049402652319278895668022974699702661924909900184544634040397723033214535517203600539 true (.node 4836884158379996202677255 true (.node 19705814087964809140263423741143741630146623221453369294716259217295634965045477922615000066736543346655935770659872 true .nil .nil) (.node 916858369584959661945709723459638766713490837811034622668898756372429844 true .nil .nil)) (.node 353950501594537166310672616530983357008907 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 187117892657617706048665811506089120216810212557838 true (.node 4836884158379996202677255 true (.node 45683079262113693170849080092286155993725008909 true (.node 4836884158379996202677255 true (.node 187117892657617687226965936127291611202594990457870 false (.node 316020439029823094991959120210190626543976436636551975723256902674 false (.node 63391635009076978539172515142227294126798461184872760261232614301695309490555190295 false (.node 113024666847679130986891585591536792988075819986221482402972365119612560434660692727284972402065823399268091636562897082235124203908819188257687001448092715 false (.node 832363804186633434055272263325681321678667467115958779029779632528512111776038536036654026629808667100783445338925300120911618915688491943227473946402340441607490529248662551165878201342314993678139302596665209501302204249011127360 false (.node 33557506 true .nil (.node 378307309121522316082849879652128523118395930225808696990055825679434301569691431967762024174394061367659290087466903405737804395655605732399435977136850217834089329708475557283239576714361168602235337466705809190750911686223995946801216619403514463395420526632823338892539683239299484143621253510162830843250197235283368714481685994863702918629393735443168446513501109888406113107808789000333188702634850556841880980596 true .nil .nil)) (.node 37549061022723 true .nil .nil)) (.node 6381411330 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 430100999613400620631909131802407788599821780381814994909388915629322903658047021119098714808555824745501 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 18301935143939 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208482080219591427657297423822123830567484900112582803599142039687368891464191524830579592210817821426061361664637469414975030990996793865619585022725872859209331172707379 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685843073827128679688064956336769404535573522 true .nil .nil)) .nil) (.node 166023441455082415755106338210825 false (.node 274104037236765677401604327139374358543435691021 false (.node 300968485699789239350069301616983987878219626163295920844062985976957661876302546159507266988301793365021 true .nil (.node 3134061570 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393815753738 true (.node 4836884158379996202677255 true (.node 19705814087964809140263423741143741630146623221453369294716259217295634965045477922615000066736543346655935770659872 true .nil .nil) (.node 916858369584959661945709723459638766713490837811034622668898756371538964 true (.node 4836884158379996202677255 true .nil .nil) (.node 154645619476837380 true .nil .nil))) (.node 11265 true (.node 3619386427930762640951704976255931031952059905630303141068768721825593363477 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949974156497608300432270745206704746068708344337828882 true (.node 4836884158379996202677255 true .nil .nil) (.node 72375589813314152105942298934044350572464772755902329562245671196244047048316895038383128 true .nil (.node 1659729205902240029738291187083544998588791655554383091812287984992503724317386122891085684086136421118753089008671 true .nil (.node 355573695208120926123570843166092595396521967654200983255631863837743301115970219226006371668997260273047896419870039226612059962371621264235052496850476368750614238368335948729214788682115005459555449783866263342139 true .nil .nil)))) .nil) (.node 712988193963438899579270383894543424239930483334162055089439567974979059688469 true .nil (.node 15331021898452113562139419042776511852494701401471235332409787096767129990539168554302604521204455846940 true .nil (.node 1406787941440027878491060938937994132871311870479085786421844133261339891130936746306146976740868158629842961687257977393821567727843415206596144872489 true .nil .nil)))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092481564824417291275 true (.node 4836884158379996202677255 true (.node 19705814087964809140146611950110440743140173221938062407597274863825497076536969482789118806066032856846064039234592 true .nil .nil) (.node 17617808303703178351715695869520638455300160552882288231017646423678515310187088366194158676741147 true .nil (.node 38221346648243204 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140146611950110440743140173221938062407597274863825497076536969482789118806066032856846064039234592 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil)) .nil) (.node 166855337385794899502808984548361 false (.node 3236648358073622736456153485446051596210441300269896567824 true .nil (.node 6444200449027 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194425080951713523922031717093153813950687881020540190723093 true .nil (.node 11265 true (.node 187117892657617687226965936127291611202594990457870 false (.node 66919930966007245459376056430511318003768332 false (.node 51765676865890210465136006757510054589429442033684617465343708599438189784612012023996686406207937462383088288127700004602228789907295270 true .nil (.node 2455168022943583005702 false (.node 1063535153140446429579061747804418034660829171766226231418915996384231373509918830578496537 true .nil (.node 38648866341891 true .nil .nil)) .nil)) (.node 19056809630868293225092481564824416814091 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 157164307535490273855512690571864846765071252517427140815473170889810871916438175585496403866061966820266602192661547890277368934991941726930270473423914 true .nil (.node 183319465614985956486029217385692923553353932878578803987063610811311953649542715587650627897517215947260417722902324879087893978074397184162420781747242 true .nil .nil))) (.node 213949118560372324644121617810598373913454639993114972992967848200405246596406488715525898657839262186081014607210705133827525667 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 587228252748860614918035355598132055248292246535544371879474985842302079131783825940358040586520437675197234528640125320552365898722441095346338962212304326568633444523616876686624687844482511569652062325207463684995276904140753022438302324725469029658440619560373120074 true .nil (.node 13554533682606218252320907532657199068444776262252630291471341754851078447987375994333134139156276462223725305426000185622513705350191983590409638247771706831208559860419128309044211361123793599417576033060006823704530725926217545791526840627137274893526193995958964035139056276552208256105198673 true .nil .nil))) .nil) (.node 5090602392258081781284320610474195629710857252055516403862785754390698732731343196011534190894576831279683873613961873002968221544574319956464152597360622859100060926350028521002117579105801821779508220697178803094997368125167188068686824237161289876266085447 true .nil (.node 116182983096445783654321480696049181257574215626478616924179984310039309532081407167409518766872574857453172140024427932481838248687293484289967097219281428781472928283897060089769386257000992693326248632408234469939390732515238070521369924084189121726919636348521769500179904541504590 true .nil (.node 102344503579804148575295177936691234502838062298220879721864812926764451473590846709978355582463271087588997963715153883419007137168229288834887228824379451897797242069492967258224605188548079422893366718489198371130331249258933709631978439342024929492504910462297325124099814997837377756829000787555807263892456730973461357369991692980049155722375928296525120923336510090737824550760549123010892921718744520131375037030501449611505789587950714 true .nil .nil)))) .nil) .nil))) .nil)
def atlas40Trie_4 : WordTrie := (.node 79262014798973390169418237960 false (.node 353950501594537166310672616530983357008907 false (.node 1025 false (.node 1954099659939119744197997506271385054736912365024804579281657172874746938855971910682810464340815837989273731336487777033772945960221040788348673616589040222165153754821428535405975778248882193454532631572357159070255508026769069838033129014071777562869237623149403982643035103944668885288016 false (.node 373929572282403751848114251144407713316187971213425275525512407748834412510290695424405690625716640952187282677156022814073351568915893642782478343763402805000162806336644164616159862686886368908102588331325807179945331245289432836502522405911424271111950441575296732379491316141781280093861273685790914268675835125220443544318478361949826820336566032331512658306179534386035325744941696183947467198675931591006900896680118352287533659257 true .nil (.node 19056809630868293225092481564824787086347 true (.node 1025 false (.node 1180879921479503852550 true (.node 19705814087964809140330173336009893953345995399812008292446051316480344134825402480236910371917312332529792144378912 true .nil .nil) (.node 158631656765843398702868360091468584086317560785062483566091972750892637658033428756489559133136136864515589205295013752766839078469612142483038966703665650423338296387482816446886034194332227838247040940333571266598498406936328081352499284912991033267616988589028035198713319234156147514469265264552550481571500441795620471995054009119033572799764952797261605803380516318638284527742836679584889890223471058747280832700519812216580033677001972058997233742572861274944897000095763787801408816556829797948527342702216177929415566616610459294375720703491953041182147879527044765695515022448055164368063079247778860185931978959625375398051878433169055861909238636301224511976850174386525046618043467284255143023430730737265004529320711012815709444456619127765008669220410004400125936989204987542332764626160374644970004533618383187148577212887686764895230268361327215079570086225968564171634309790107505528992745961208364056719621333667087902853579013992365284632130946270532974653603671583895040638826057574615974473464337867034601409977088412463379430292843183397 true .nil (.node 3696281072023639568183391698609113915300065387861293448272865435019690011779379982912885726269274043560384087618829240627515058883526312462814137493539867665965276296671035654370518419654603706358036390404516811595046818338475431240769359959056780349371100938359460226202963422470244932016716280878525444127340304948722206894372499641974941636781168197870713413116886318059864190650433421046135059754329761200806315770003997030929416330258672535220946331687270811022731583206094621511864424494425481315460799269301131396465227238441996787942494270764567446394051170874617743033726739470134120737962853460281117735679614170631732897407489104107457885822350728888949210721100008074933719796813370566525174942450931007919819855076179551341274647079514869127836367262186426289136483298036797796490565671214409329370682428757876602330647794134528910603893013936504536667767319140178759206502113443722443716816943889945685294833404859469430002535317274345150975473958396205819343563458159197161690084536386608988233894283254347905037467727673682720132776009996050863614617744322181668376950060 true .nil .nil))) (.node 1061044316864170525188536527597581406840618670316763835507993663616556339027784338109367321 false (.node 33557506 true .nil (.node 8327730407884297818614675565964154329969311733889203361117467870169251241431103099494700265295560785634501123475924416670005913155015562336721944737683266627120299469985797196474691530404136722521627652197617185200685718271722053814040172456177754247770808156015830944700695001753263183 false (.node 53419308678161410747005775618227921423991572052417550236110525980940894090232743931534443263136689082812582637235110945977455656069073169317532312141735817958107159545332327243422344053323651264050971281340211710831290761059486098322817916585007848477980273088947420243392853854407056836627467658710897264833548675084982450834704787561319013375553732251348904380448255047737154855662936245507398306927 true .nil (.node 12011834370 true .nil .nil)) .nil)) .nil)) .nil)) (.node 6546149124573434405073739635768694058760698663405236503792938920140601683858469579893171574943962985909114421666495165951391237036517377621146989033986397250065669824167003209666755911957551671595397502259470167871369814324840684324690091500770576910676717780180542224437986124573021919905369457802400008831547466118234294056905305974470037339258281108050785130953374520302113937873851663455770119278 true .nil (.node 894852953834680347165631032141785944064704247130046140792043960455176431411052723222055598350234343399266904998347495667831137757489480414178539345568082342695020752469439670912622328455982070125391344639586869688040893806653834541616250234217358226253549489035482326117593017682220159173237067566880905262539177221282289929055811766236378590286615101320480360126467822311248683409387921088439127859786871008983807906689192482744317877852793414468849277495184324065513946436463682693 false (.node 2943945741452193856750755109244584962692818134743192909821337056176960798814288096187453808980313799932075791776419100417390456368653142441844031463052824555409913898141328932009258109787578901213562810449924150936547155918072421077409098492464578932904715832885826959072903955703276325656378882235657194651779353030943005322418465021718146611456460193724188999002332316905747690906033326132333 true .nil (.node 11273421826 true .nil .nil)) .nil))) (.node 2800032650073259279878852000565178989579 false (.node 54314870033386573532852266821860282712461208425571628104728710162 true .nil (.node 5688009286659 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 91077429329889854604772500358323421941909581790112676610197781739525931531130375191 true .nil (.node 11265 true (.node 45683079262113693170849080092286155993725008909 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 45683079262113696894277539607384686635624956941 false (.node 316020439029823094991959120210190626543976436636551975723257918482 false (.node 1063535153140446429579061747804418034660829171766226231418915996384231373509918899314754585 true .nil (.node 38683242861571 true .nil .nil)) (.node 368612307235798563907685843073827128679688064956336769404535573522 true .nil .nil)) (.node 49895146299220670917113215984537152600824796003276387728945189037580829200161009849694884833234182891113501 true .nil .nil)) .nil) (.node 634251545219549893489970350020152979631004688325980339476486943537201376322581524306492901035034 true .nil .nil)) (.node 166023441455082415755106338210825 false (.node 274104037236765677401604327139374358543436645389 false (.node 17939119678723170718554812766133784525288321147161479046586929915962079875248822340935901819962395 false (.node 33557506 true .nil (.node 118237283612211760590904069927988815448953309186153478015400058752740876884719299259307419107265628989013179496401952 true .nil .nil)) (.node 7916958722 true (.node 17213426691 true .nil .nil) .nil)) (.node 19056809630868293225092481564824418421771 true (.node 4836884158379996202677255 true (.node 1174558048723030635127223250276472612806568933840874577021436385144322936328468887972183156375052503159407646 false (.node 33557506 true .nil (.node 118237283612211760590904069927988815448953309186153478015400058752740876884719299259307419107265628989013179496401952 true .nil .nil)) .nil) (.node 1050103205663155219061118118138351348358402285151618017614939595680148321997349760901579801 false (.node 33557506 true .nil (.node 118237283612211760590904069927988815448953309186153478015400058752740876884719299259307419107265628989013179496401952 true .nil .nil)) (.node 132965309722336260 true .nil .nil))) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 6349351354059210910095872029094630282622025370637 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666335192338991231669179881350307280832449552 true (.node 4836884158379996202677255 true (.node 766434888325602046885222179386660680929586371304358927 true (.node 4836884158379996202677255 true (.node 45683079262113693170849080092286155993725008909 true (.node 4836884158379996202677255 true (.node 187117892657617687226965936127291611202594990457870 false (.node 316020439029823094991959120210190626543976436636551975723257080850 false (.node 63391635009076978539172515142227294126798461184872760261232614301695309490555442199 false (.node 113024666847679130986891585591536792988075819986221482402972365119612560434660692727284972402065823399268091636562897082235124203908819188257687001448459307 false (.node 13964747333420853435967058700623833880968486687977337482878883327331473857882742143410728522038052046621937631675342967993360347458191618045787067533164488494384255827159129332020990413611508588976777557753613099488599361961777469082045506 true .nil (.node 45282301340675 true .nil .nil)) (.node 7690400770 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233813997894482003603488742959501362470427789278360910804787599144065593061499016436517918 true .nil .nil)) .nil) .nil)) (.node 22048178744323 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 368612307235798563907685843073827128679688064956336769404535573522 true .nil .nil)) .nil) (.node 166023441455082415755106338210825 false (.node 274104037236765677401604327139374358543435817997 false (.node 300968485699789239350069301616983987878219626163295920844062985976957661876302546159507266988301793365021 true .nil (.node 3830518786 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393816179722 true (.node 4836884158379996202677255 true (.node 19705814087964809140263423741143741630146623221453369294716259217295634965045477922615000066736543346655935770659872 true .nil .nil) (.node 916858369584959661945709723459638766713490837811034622668898756372335636 true .nil .nil)) (.node 11265 true (.node 3619386427930762640951704976255931031952059905630303141068768721825593363477 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949974156497608300432270745206704746068708344337828882 true .nil (.node 72375589813314152105942298934044350572464772755902329562245671196244047048316895038383128 true .nil .nil)) .nil) (.node 712988193963438899579270383894543424239930483334162055089439567974979059688469 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092481564824417594379 true (.node 4836884158379996202677255 true (.node 19705814087964809140146611950110440743140173221938062407597274863825497076536969482789118806066032856846064039234592 true .nil .nil) (.node 17617808303703178351715695869520638455300160552882288231017646423678515310187088366194158676741147 true .nil (.node 64406218388050948 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140146611950110440743140173221938062407597274863825497076536969482789118806066032856846064039234592 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil)) .nil) (.node 166855337385794899502808984673289 false (.node 3236648358073622736456153485446051596210441300269896567824 true .nil (.node 9365751591939 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194425080951713523922031717093153813950687881020540190723093 true .nil (.node 11265 true (.node 187117892657617687226965936127291611202594990457870 false (.node 12451839296840393311509630858666779706644519265095851237553894088415949312691226422227748993015552510301857896701173022658247317203379755153103386549416640498151250345780580114762802 true .nil (.node 19056809630868293225092481564824416814091 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 157164307535490273855512690571864846765071252517427140815473170889810871916438175585496403866061966820266602192661547890277368934991941726930270473423914 true .nil (.node 183319465614985956486029217385692923553353932878578803987063610811311953649542715587650627897517215947260417722902324879087893978074397184162420781747242 true .nil .nil))) (.node 213949118560372324644121617810598373913454639993114972992967848200405246596406488715525898657839262186081014607210705133827525667 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) (.node 2800032650073259279878852000565179051019 false (.node 54314870033386573532852266821860282712461208425571628104728710162 true .nil (.node 7200349654019 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 91077429329889854604772500358323421941909581790112676610197781739525931531130375191 true .nil (.node 11265 true (.node 45683079262113693170849080092286155993725008909 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 4810989767569533873592686670723230985749227689348495938118846890812003441997584657561270954582845616042111142943 true .nil (.node 49895146299220670917113215984537152600824796003276387728945189037580829200161009849694884833234182891113501 true .nil .nil)) .nil) (.node 634251545219549893489970350020152979631004688325980339476486943537201376322581524306492901035034 true .nil .nil)) (.node 166023441455082415755106338210825 false (.node 274104037236765677401604327139374358543437816845 false (.node 17939119678723170718554812766133784525288321147161479046586929915962079875248822340935901819962395 false (.node 33557506 true .nil (.node 118237283612211760590904069927988815448953309186153478015400058752740876884719299259307419107265628989013179496401952 true .nil .nil)) (.node 13757197314 true .nil .nil)) (.node 19056809630868293225092481564824419593227 true (.node 4836884158379996202677255 true (.node 19705814087964809140146611950110440743140173221938062407597274863825497076536969482789118806066032856846064039234592 true .nil .nil) (.node 17617808303703178351715695869520638455300160552882288231017646423678515310187088366194158676741147 true .nil .nil)) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 836299643734044870834308991796368873932694680635490182933138268112561745809986780986312543365997327920336969088189241856848505410918481422244008515591647377964245854819648879423046706 true .nil (.node 19267152112400804888526879328625046079903213790207031834435858162606872671759131236286124542711633312868974984433751784550506850529448663966391752739199313546873633048562966437245357640977472234320210658604089 true .nil (.node 61501370686470286369985419635869160535348395684144077935222700822981916704750489400102792080811024623718037796702945505697201016942554748394874906349228173051333320694160553945869337414165907365721787061369510567060642059915429264456152907696049472011107400829737776512212910188114702651846219590567365079416823466778106288515820806939900037748781225343852526825125231985360090110776576715829655425582450307673566136489378758387860996576213433110844236446846 true .nil (.node 1421698648144465541603885040220815819619226172643688472342908459379044521613664905731365117806187528203090922812988025776128672631764231115947226604309715810528110078146426274453870556118106897841240208986378010043956773814995349833374527917549620256160216871866084238497552896535957553635736559544024577911183064089363681791658174306253649365493160961936724730613226225760638375830200544351255250376912583239400964586826536003640669385140340136316776497529024644677252279840064681093 true .nil .nil))))) .nil) (.node 7458426154401160465051734952949732136284395731745328124628048783747806429700599346365396325800982278178919645135110129801437797683480004436089887649064433773590324879737903 true .nil (.node 168210631589195035413822993781151592915520134174045062055747186175925256755962640647684003606438320651327258877837974590405568142279848630746992644570104487766609370118537300092165690654261646472246 true .nil (.node 258677008584128558249968473435798569382935291923427395651239662905469122302583054869823755022943405102801485324277083199115248060666842176297962059770779405258000698724285833989966810378488111332286851977836119754717568162564430565594551488599571608645 false (.node 768455894737986673349076599141838521649944709762879176190278606885211808669053877813198650603335757144153917850346503811168740946496536181994086050842862310319065196665741018128587774391574431278113326885838709236055964292435043082133528218223885792231762115056856811527777998036940588500178594245239034207396341335029408373472499364314522788907840476699946204679147784953190252895066828276335510078336083873523583130043311700593125808304399518662820089800698049540000037901231896441704325201746434642163279917995919953257422880193579518398140821198845777099047556705368988843359168975426742111092405400118791548185059608608585829378883929403420042443234691702472933062292479463972813000645365814205926482707218522667233851358364787159597405895835563177152267776610215528573736660828028388910803138650054018758117128178030179341748819880381521465407397785733911924397184631079817765806225589926751367196221445405499813542771724925503829746401731416348376409553714440491615285145497135725231549276934716996219375995302379447160412780470717640057211788911175039863116125347353593691536960672479958328955618792431706021368969341171887415584872600212162088266975960924347075798249811689652075865277070851612623745354380380590844526067489454118251056028289816043814404684211423063262749124119966396260910732620555049028975980037310149594983476665467338587530209968652974279643963683226747706427390226942516643403849973712234375429263088620169786620997542564125812651651856307318931161732977911396959753157707051661870149155947954734791130951941933940095883120410888663709835611633451926388159414113728645593648244469393944340101971868481702068908992076154640836381904333 true .nil (.node 17943291528402703746059490542903646931762154554438056731632400840966218092909245750669008363848731 false (.node 33557506 true .nil (.node 216911822472284897005744115403562386422133999384561718141942608406675200339172058574493068693108516823317773892664975925074308367911300971293837165004193241855140890857213395528532964575980100806452553866139882293707915431087240224203595273470238443073900413839922003916916593430892327873010727404086891063669499253693417347931073902855751181371824821541535634516520485166987786306376172231185694337603388696688875951524439076823440346633633482388450876742554652845409562154019313232434452085408396715648707525532799596305553 true .nil .nil)) .nil)) .nil)))) .nil) .nil)) .nil)
def atlas40Trie_5 : WordTrie := (.node 79262014798973390169418237960 false (.node 6349351354059210910095872029094630282622025370637 false (.node 1025 false (.node 2831903866289663060139253453235840282296795506952179331765141414966944673182877610567803251867612460663945614060855560548029699974755207074516622391120455688701387742369217728795170471232312050842863666232 false (.node 751884378019070834829424935167203241468391621977221125266877271818442219408338019274162844165372663766932666078195988456634874997384616290313419936733782031935235101636695775511157506093573067211648600845583971776048172167631039070215213668285134352385289130062809488150112745948891605590110343175760132846826839254358804929711917154723170407390585953 true (.node 17213426691 true .nil .nil) (.node 19056809630868293225092481564824786746379 true (.node 1025 false (.node 1180879921479503852550 true (.node 19705814087964809140330173336009893953345995399812008292446051316480344134825402480236910371917312332529792144378912 true .nil .nil) (.node 6553249081924196655457597203032946232873793337126845652038729443513759842680097194474828428815195694287946850082257753750655391731070708838522885842845853132535900123980919693311634399407991547204744948250396594669478837285629435437253314845022302673512543863417143664617980407947417197697343400632086028778551418920469327983620510796841659254685046430844157600088037193917403379450097595539331898914631587680663704501982497476408103004933612190154523556036191768587390977422021493362689128994155776539741451834377653375026880053609829424697578486881214392266304980218781675019656514540494241380515534626524260162964815864299326310889610509501947779029808497579788033479721956833835607819466285071553 true .nil (.node 151514021185027583998819320467171041788788481351493423754436802418970074095212004485086835141622803127360515934824226333989898236476388416886112105984254388565149317611346270358240782642496597940055155859328638445078812997269421504235690028078570722629865953095456651505234722381541161209599555365913484372420359590335954933750144735697008619535874308135785888642877322145065940455169655119580879731726123323644498664964516174717586175487311567841026218401984543811875173999198063422011983211349531684084757261400719616605009349287700488790241337422906353364134704257397386909411775244015779428422205603229609204789823020444147819755812711694839863700100691111066510878921795936264564614090541680335097835265316889065085220040 true .nil (.node 249160848915248350984066538472313910914128205105251616527252596874476336766683521383757425905782184853660650385552751871114650488537555226119696687433248564329230545714540383402012703090778249270913836721703599332266614236117635123726178643973069034945743139079109020653665057185826995005520914109959881777258106857066610143693413742769156924127593463701999799297087948118608510981011242821394995148243710424655581248065419998545618919022495977339245377801063567429015359822109930995717864964085913570042166073051675501987466246005852343049910720038364963275348864109481028733271520811412203090691845997394640110970859635449611676047261908585513264941718175270062424808748688655950259885058612612814852389278971925697201148733249126518882246239342214475701290845168372121743547881938747590377019502808594577571009050706840041222667960452387299105505715001768284682949527961846495989081117367633789747046893914297044069876030040418009544361383627938775485610402795666008367042083872675762678919896214925687865623600091629589922768771773391131049054902076617595081214226183507241239074131794266312558811955536676785460 true .nil .nil)))) (.node 1061044316864170525188536527597581406840618670316763835507993663616556339027784338109367321 false (.node 33557506 true .nil (.node 16745106196933008329492593613136085767221401158741104758904162720712235941580745393626691079466369395850775174039502255617744825740971068909614575060573725189605280283355473237900725180526295655269431 false (.node 103593965888142321919666697048787793942592414673216531948966764745549381222522445563971928155738624958920334552528145946037546163279326987572875336889596783042770318588717775063287491448969679698649569922384718523702889318088029257471317951712164207664055974722409541745619716355407890825812780319308090619683933271 true .nil (.node 8437220354 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil)) .nil)) (.node 9343072059072933656508501061948173988682223239646129108394654355524032089807956605050465997328222713479312286678132865337334592967154125399345343174488173320999145280781899518745553338671567504949751967601975019170272973144064078269122994812934977146157262176609160613994254676814237323783261019962065395231231062 true .nil (.node 1254541860498271802403658302922716066885610549465222866327682686589423485686960449615464104737099397247349934759918804606424628078600588689712544860098216565894045119851407909639159944007955813328698483863731281067472909520499437723025973617542261644425386002864050117959431117183991022490881093107703844402751310722914348988107437379215759758183474627421325963165981862627629291006907997029422189 false (.node 113024666847679130986891585591536792988075819986221482402972365119612560434660692727284972402065823399268091636562897082235124203908819188257687001448508459 false (.node 13964747333420853435967058700623833880968486687977337482878883327331473857882742143410728522038052046621937631675342967993360347458191618045787067533164488494384255827159129332020990413611508588976777557753613099488599361961777469082045506 true .nil (.node 46244676088835 true .nil .nil)) (.node 7849833474 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233813997894482003603488742959501362470427789278360910804787599144065593061499016436517918 true .nil .nil)) .nil) .nil)) (.node 2050878497086292596159557335251790750445724201917223510857320175888276148877204238170244270866580450711372263312034868802130646601116863284995897629036799767712302400139722717715504895725767312512882129992494756564302454030212743732561771977178033597679675944067152390025193611076198828629449517841447903293096443785447417596356077378832633802942394457764798136959670039409728880261500879760835849255541522359563883684965052533101834659173050320406550798189628258469804318244500749445 true .nil .nil)))) (.node 47121707421121940427073666059694752194556670989 false (.node 54430572711124093320407613096191803124896151643385349274544899090 false (.node 33557506 true .nil (.node 206212958211 false (.node 836299643734044870834308991796368873932694680635490182933138268112561745809986780986312543365997327920336969088189241856848505410918481422244008515591647377964245854819648879423046706 true .nil (.node 19267152112400804888526879328625046079903213790207031834435858162606872671759131236286124542711633312868974984433751784550506850529448663966391752739199313546873633048562966437245357640977472234320210658604089 true .nil .nil)) .nil)) (.node 6066092282883 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 91077429329889854604888203036060941729464928064444197022632724957339652700946564119 false (.node 33557506 true .nil (.node 206212958211 false (.node 836299643734044870834308991796368873932694680635490182933138268112561745809986780986312543365997327920336969088189241856848505410918481422244008515591647377964245854819648879423046706 true .nil (.node 19267152112400804888526879328625046079903213790207031834435858162606872671759131236286124542711633312868974984433751784550506850529448663966391752739199313546873633048562966437245357640977472234320210658604089 true .nil .nil)) .nil)) (.node 11265 true (.node 766434888325602046885222179386660680929586371304358927 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 11153095522976976983929069902311629477116940 true (.node 4836884158379996202677255 true (.node 19705814087964809140013112736742530133525618862922071829912265549013672889190602890364694398397040666019356106296352 true .nil .nil) (.node 166023441455082415755106338210825 false (.node 274104037236765677401604327139374358543437820941 false (.node 300968485699789239350069301616983987878219626163295920844062985976957661876302546159507266988301793365021 true .nil (.node 13782369282 true .nil .nil)) (.node 19056809630868293225092481564824419597323 true (.node 4836884158379996202677255 true (.node 19705814087964809140146611950110440743140173221938062407597274863825497076536969482789118806066032856846064039234592 true .nil .nil) (.node 17617808303703178351715695869520638455300160552882288231017646423678515310187088366194158676741147 true .nil .nil)) .nil)) .nil)) (.node 15254881517613331749688113586376114406408194323551893368879158553943547674826555752471124035725167482808539205581968247841 true .nil .nil)) .nil) (.node 187920397407625602073573356356191944742446249652607474939477023911657841992773405017102460440798680493911444510 true .nil .nil)) (.node 166855337385794899502808985803785 false (.node 192919275645829602268704979744318222773697453753358 false (.node 33557506 true .nil (.node 33280836652289180017027849331943304292081074948259955219329375223341704774706888546097546457084777682623395572355465190987083549732 true .nil .nil)) (.node 32496610345987 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 118018155683438024665945096719341391656676029446924602383 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949974156497608300432270745206704746068708344337828882 true (.node 4836884158379996202677255 true (.node 12858643671374503870670889077720532489357505300569623514860561 true (.node 4836884158379996202677255 true (.node 766434888325602046885222179386660680929586371304358927 true (.node 4836884158379996202677255 true (.node 45683079262113693170849080092286155993725008909 true (.node 4836884158379996202677255 true (.node 187117892657617687226965936127291611202594990457870 false (.node 316020439029823094991959120210190626543976436636551975723257926674 false (.node 1063535153140446429579061747804418034660829171766226231418915996384231373509919208644697113 true .nil (.node 38855117073411 true .nil .nil)) (.node 368612307235798563907685843073827128679688064956336769404535573522 true .nil .nil)) .nil) (.node 166023441455082415755106338210825 false (.node 274104037236765677401604327139374358543436653581 false (.node 300968485699789239350069301616983987878219626163295920844062985976957661876302546159507266988301793365021 true .nil (.node 7950523394 true (.node 17213426691 true .nil .nil) .nil)) (.node 19056809630868293225092481564824418429963 true (.node 4836884158379996202677255 true (.node 19705814087964809140146611950110440743140173221938062407597274863825497076536969482789118806066032856846064039234592 true .nil .nil) (.node 17617808303703178351715695869520638455300160552882288231017646423678515310187088366194158676741147 true .nil (.node 133528431549969412 true .nil .nil))) .nil)) .nil)) .nil) (.node 166855337385794899502808985129993 false (.node 3236648358073622736456153485446051596210441300269896567824 true .nil (.node 18851833623555 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194425080951713523922031717093153813950687881020540190723093 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) (.node 2800032650073259279878852000565179329547 false (.node 54314870033386573532852266821860282712461208425571628104728710162 true .nil (.node 13180815354883 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 91077429329889854604772500358323421941909581790112676610197781739525931531130375191 true .nil (.node 11265 true (.node 45683079262113693170849080092286155993725008909 true (.node 1025 false (.node 1180879921479503852550 true (.node 1224166437686137284861853514379205666288666070457436323082590674803685341757465231581544384025618534407080990 true .nil .nil) (.node 634251545219549893489970350020152979631004688325980339476486943537201376322581524306492901035034 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) (.node 47121707421121940427073666059694752194556816397 false (.node 913193475378234516440635732959238658455857713689830976014483073462701076 true .nil (.node 9434487849987 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346914804038187850208558646662561642213395266115277878138728763910329994265 true .nil (.node 11265 true (.node 766434888325602046885222179386660680929586371304358927 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 11153095522976976983929069902311629477116940 true (.node 4836884158379996202677255 true .nil .nil) (.node 15254881517613331749688113586376114406408194323551893368879158553943547674826555752471124035725167482808539205581968247841 true .nil .nil)) .nil) (.node 187920397407625602073573356356191944742446249652607474939477023911657841992773405017102460440798680493911444510 true .nil .nil)) (.node 1047367927862903277333650456512258276949684538746824781175857659800851237334645951967530009 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 72375589813314152105942298934044350572464772755902329562245671196244047048316895038383128 true .nil (.node 1659729205902240029738291187083544998588791655554383091812287984992503724317386122891085684086136421118753089008671 true .nil .nil))) .nil) (.node 712988193963438899579270383894543424239930483334162055089439567974979059688469 true .nil (.node 15331021898452113562139419042776511852494701401471235332409787096767129990539168554302604521204455846940 true .nil (.node 96673731214273326135157896977307804360354608965188180874564182597870730456761180467672801101940822527406651040814020035576092924483786076360863990932824559453228 false (.node 15028563670926255283211498442369669322019596363912280177789869046199559656350455005205118688866880047059509870291421233924814050554582989973414949519979658536700696957006464689179049804641693349381486326692376542855314923717520467680401472901566769836195004071085166870101189222405567348221327504777797420411517377709643778612360854038950414645040638010175288307362716253710968141222985096613732149498447220220373127247820747768113049442397223228552791239809219769796348394167040351908367683538181205215302821229794186978500212876806265330657836486347029514171714393863625303443935978034126412740764873424235118477412405698595028735297333486952246039834991721249342541156341781678054143109477309329015902376803584968716336906484446229146090379108787526743049863567583933037409284544067408975757248816173016681309772852095180251467130986031297772069032727575860135994097592012645526973867503396997155107242388950412601106250088947112333669556870370456133263408617018986282318105969989707248994992634580437501350478685930778 false (.node 33557506 true .nil (.node 12597617752584979369708382318870150964291927261823498925820866030942353027802431839008364817929993662620222524861189196125335344120810763873883990100804318203493421 true .nil .nil)) (.node 3542938185046218096240001438442709491653706316460054484635467690651691548283475102501907344418393910207434448701339185292293816835012000588202804516367140643851437151431776133762394441882678895562110506650972034242057964078347167517707528075302859780124752173346209245175388609353957245949091882182783190417712011175573038777665028063863075877295273697018539040026491243053423926072710914600591249730411767243242463193373812930880088765020764159008046157397411435174085465010080326446553326240781385849320388358655646353656421134909477657565800492807418022094540366753564997675196706229260927442385604383608300873461515075629432148286354022895009368460373544862612187323373408525460342105907732773895873437933360171967967001123545316948780648870532547866790795493099898538610863414294818279512672248265627033356990683050593017802320983043906703471199605788408339450065723762691363068796381503091761238445294820464856803126136977263008288118368644821128896864042825715740833537175964300278306539540659108048543482294568133222727777673572967328905071008799756036208646865882111835118363324595783151852997319409611535242493109355977843550143222665453556885703961261776883733832376373374405082620827913470972348972769873078620219468855657057673456032947898246367964884423472863108871371449712660274940917223217179222084972 true .nil (.node 175485854013294909437409332845496219889449955870666538416795378262831205096338852056743103257873696570973081599715074390604302246596328924767800680464608954607555245573358524711884517829568071828116613799867037024836954911590461430732768816683183251647043501820333331276428916382594030945377915730149642015801419584538632914672397898372496079450815193652182235303300415420367615863044871312457219446305518379517626406901866709999542492465189128759439102272339959225543506612854416683465615101423940858209730883838685984156952686714977672517702314562205924586301440558646471207916688544117432087269727535915965678992264669793358418926563514640949900865149808479013113579972651436898481452306909989325204751701888284514428378792752509674424359478643087551688711722731751639075222270757954344112458159972776823814509806081575730293855868874158028743758486252540974734625180244136963994508518084599644859289634634934138064631356754291784593154810195200426717511699415706665989258643293420908922888695524034452765589109390342304053028696545844261434149188795427597244935799641335634593653995059726560311290793926449381357447897612814045296641180742630863346494388571666584718926724417595600524059840182907514485415279157396862320997082341609661120625479205003186869430678838430646960138221230811850726755354162551507171636896211815785687033781982989973555431005518705427084671927936506499899994305664122982733835538283556724598133157138943835703601827639861741783954725649920161031408688091574625954168207933116456089694962685655768698785475284574582992378845580617820174670307930115855075839577528 true .nil (.node 47379492544199431448317600925883290610514083533149790118450286191157319828501526354979687671644935147262580897577685071634410619191868106512887754898090421917202795540488926856358549129613271049463642519093686790153948328145280523037382254472202498939468238462234637290631405230925268403828975586154449653162322143919409368435934815576797006741189357049040534493608436946164194749272592445016037802467544265386403087356786479523201200672063274685781628066011265435026654338781521735704178901624497828440735551820842773664447633 true .nil .nil)))) .nil)))) .nil) .nil)) .nil)
def atlas40Trie_6 : WordTrie := (.node 79262014798973390169418237960 false (.node 118018155683438024665945096719341391656676029446924602383 false (.node 1025 false (.node 258386137182448091502487195693569447589551585542439792894024444122241146063910978768510637677908417728386958366 false (.node 9367722720501022140469396941080462058268375514940604075496847868741570837623116020043962918379043527782697025066317762694345901604838995241468968 false (.node 33557506 true .nil (.node 2006916294118171313045365027244024677427885142228031616669340375298284922090139254504152001845928548848669 false (.node 836911781221679844867557423885789177978416497017235021949814202828999009285511000815045244953427387951063825340725311698008607209857723934271525771652894600037412099370678590717030426097859892159700777490084935285973524582108220480 true (.node 17213426691 true .nil .nil) (.node 4954913794 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 215732242341683068331492618304457477659842362085070648557173219822611 true .nil .nil) .nil)) .nil) .nil)) .nil)) (.node 19056809630868293225092481564824786517003 true (.node 1025 false (.node 1180879921479503852550 true (.node 19705814087964809140330173336009893953345995399812008292446051316480344134825402480236910371917312332529792144378912 true .nil .nil) (.node 294828638859182232631624450598543067842989277754148654455084601653928982237595122477733541936743152554336994806078549360486187024061747806020023636651262866414538825207032004822052008471136736687705044962031199017592056573107382615221445435827668841523635042863879916280759044708800930837756906121597904940021335656173844936575326925591705615777675287443826610205406089042578236283130838960390955228770458952739243580931600237810827426407612690195762589709316982373182008225213585220971368706577392738524631193482559532719252374871820363640340534842756141543006610542315909806666279770351750612169510163154192300335470525489905028722505765895608860440012305322719388920006209202100667670676708997569332394041331728983992426947762625550345957606584402023466338278928536904473341385069562027222000345691124981082300284451229909003674324669478803535968694576216648554261502575441751712600900246143060596216653861870532362525473708393977545811844506977326388560605147676469262445641956898452678017337069379412763891049270835163123807736924801488545916231941498191663979105154932630758979308152365161269103791368428086261364019923156525975387884212281975255508562231063424202054343942162884170567133169997225327553021328202446581270900444516796443275972851747987765515841979130329349555952342654394974273075117244272232862899891597641283957640184991092 true .nil (.node 215861503875726014242119981723775948211817769102180370144108020295323594708876106641275521107510764976629997239908756309777102533550091297342673784071853657661598043270518068083039841850818362255778990598359242244183068633341194302821316622179969161508819634350767658084179780658207024712179767274671255510691776387540235238707797820997334332504415867568870579465138774966257260351109356396295508828036386247288718812811687230178813233226590729542226131782739287906910219223405846675507729533238739877150321781411159921877056130773286771316381290072731237073523302418732117834111205245284419617078162392045598020033311243728059685403902411386466240800434285960701489629683719849388659232919367284372272384390271804350296789959870308842381516635752095336726358251621942636220542544021159957030063313301959843662594828021824107757774573013872684472686318937279757223175239735448231691617509523358851832259782980099102989958751346770813454245401063635703180926002137765946618887909819398747661106667645738964215231968533880086590308564425741414276407115245105462237915376872024888015499121614880712193527735879852730621398802429125103897354789016140387596338283467492931859763857926836803890993024857513433858501543300354397182050497921906759048799146307519459814562686474042888701917700581967762603549536690112916260114818442404079303436096466795090985736404975942995829956403148769911912147206482642586751261355523825624235303285975300206152567907343083836282663475100340564398833492192016033389175196073500273850439346249519941185532097375347779810309081852875872154118686928113881091792742239028910781593169134586163787971115313133328923972056479531744884209940853404736955900390982499167072655602194744119612416010365675221301785213661978927266665875408038505457870158276148326284922350 true .nil .nil))) (.node 1061044316864170525188536527597581406840618670316763835507993663616556339027784338109367321 false (.node 33557506 true .nil (.node 2006916294118171313045365027244024677427885142228031616669340375298284922090139254504152001845928330963997 false (.node 12106965814539064142325409800400066514858304080206883646872140397097585945291094446276232702126897950855525778367465409116345485752943548077408997535949882766270764459125300477045894904510200895252065877285688350194273341 true .nil (.node 5978647554 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) .nil)) .nil)) (.node 810909979706194154528974431581555061452888432800573548138532673646810623846300446652737018145977962971934316374329422803852298289429984286902785182002098340547580093194435994755366614539386784357036439370350228731333692 true .nil (.node 107164106931552211984835857076175599871229440757063085596323645295958109611852317119022542275298820780835938569611886176974674494723897264972312632431937732206244228731963962445400228219315429187635729324678827884739362520492489229582645934999835442161014961583535523491829143444176766300455143421838419 false (.node 113024666847679130986891585591536792988075819986221482402972365119612560434660692727284972402065823399268091636562897082235124203908819188257687001447816235 false (.node 832363804186633434055272263325681321678667467115958779029779632528512111776038536036654026629808667100783445338925300120911618915688491943227473946402340441607490529248662551165878201342314993678139302596665209501302204249011127360 false (.node 33557506 true .nil (.node 319720211447957622988713341427557698329119431693 false (.node 662983005529460765218107770291618074058679483927533522285969907482709638587569578990890913955225790016160155013299898159095696850185475696006799993537580842915577096364734939454036704117062006511292664128593481132847736097048556592706015582238304538518729888203677491592581416908219432811998492753709198225604072224795220838852060665187327955115904038049162855205943905383 true .nil (.node 13664893954 true .nil .nil)) .nil)) (.node 32221656916995 true (.node 17213426691 true .nil .nil) .nil)) (.node 5483553794 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525503464448595511233795987390387952024304206110794717291477145023292226481947675 false (.node 33557506 true .nil (.node 19056809630868293225092490996572837757963 true .nil .nil)) (.node 11265 true (.node 215732242341683068331492618304457477659842362085070648557173219822611 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 5804619844563755471298375778140513244593919274011558132961021540472080113944419859017448235918508819976560995689058596593859997921204463841536578260871465357838875210448933045590365442583616884985436940420735320869151609097002733058289595216755589568782023266801020530398025629113388382326185902975669845358961956168208168460258527590252273697132249350859373703276657938167093965055277320401324506536300578004926658599304975528606839 true .nil .nil)))) (.node 792254713579170957066926205406326197446989377010271247 false (.node 914919596494828003031090040740150104335704703503255303981599286515205140 false (.node 33557506 true .nil (.node 206212958211 false (.node 72375589813314152105942298934044350572464772755902329562245671196244047048316895038383128 true .nil (.node 1659729205902240029738291187083544998588791655554383091812287984992503724317386122891085684086136421118753089008671 true .nil .nil)) .nil)) (.node 7269085912067 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346916530159304443695149100970342553659275113105091302466695880123382498329 false (.node 33557506 true .nil (.node 206212958211 false (.node 72375589813314152105942298934044350572464772755902329562245671196244047048316895038383128 true .nil (.node 1659729205902240029738291187083544998588791655554383091812287984992503724317386122891085684086136421118753089008671 true .nil .nil)) .nil)) (.node 11265 true (.node 12858643671374503870670889077720532489357505300569623514860561 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 187117892657617706048665811506089120216810212557838 true (.node 4836884158379996202677255 true (.node 45683079262113693170849080092286155993725008909 true (.node 4836884158379996202677255 true .nil .nil) .nil) (.node 1047367927862903277333650456525113781303756460951160477914586960621028861284908294649941017 true .nil .nil)) (.node 4793652237832665860077932659821786817062163517000128654155767986572572273659087215126171764583741168140422648572848117796621164914674725 true .nil .nil)) .nil) (.node 55209311652013721668422760045757222367947676422891996717387490530786209208180637468942848850279672176519256660071425438125090 true .nil (.node 818752321836517898028547064396700349682878105984655831665409289217393558744762771317236032010805422414462054544122633819183659822506306447137543566006633839605093756333826967077402449087313703646327846758347977368635 true .nil .nil))) (.node 2800032650073259279878852000565180984331 false (.node 3237418534361515851786867786756770772484612967107989079056 false (.node 33557506 true .nil (.node 9367722722114028360260449644994713896520658454814299349527038851630690821725759594142701183417480184294653040178276672393589530756836339581193256 true .nil .nil)) (.node 46897704104963 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 136949093153863668343033745769172131282489421589139585470700794832054805524 false (.node 1025 false (.node 21194303711563866586542309835698565136504570977825227813568665186017691329181216513626548593549822681659112112847085852404713739691019396843500219176176076857487722669538399856405787827331464463024578284078358050548427534677969756883633465702765840074281160540661434662696810039669608731342535542130785116251076523708272415961777371919825369412204286715983853062548299324744640839818522144036858061431555689636018271242031534927430412458831110492781179733118 false (.node 16074574684769991034534186258211544662816022142817365685943276440786064650189843608641618497734638948998182922257649858021941437389095872077639374410100922764016224707156479930696160755088578128657006481537021998823983837283233141835204510671783040642620487 false (.node 7120527176603999199354389854536828961140069344157519455761719294481101208505977859098924613727917790036744148796096321431723822570855672348166219865364164421791634714519173617779643121004156596757838673755437640989127012574759836985092393360558768380114802898446643735929389210546611882175926346667075841058176144247760094298 false (.node 33557506 true .nil (.node 1037720416986078872551991839953495067410287956709620705526342129935534159510316847659117307473524147783216495648960285317129175758946787502500989727253275908577333146565144720441186683329635000436490099640867349254925123823950934528068067902736735816690305051134536516337460320702608420780802924670825481248262178719053005696871821477104717156297154285034847306148938605683172027836373001636206622748842003741696274399275209979772644153559654249425663274526226640845531092312939071371295923940887545759465793440350245406453417622452115544095663479546928350493223109089399721551053500143561335732702251157309696541462693192725251342550562768259999367692390681259504321553006739367249611520171593234591148456414733647713668296 true .nil .nil)) (.node 2085889 true (.node 17213426691 true .nil .nil) .nil)) (.node 5911520258 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525445560453165061633354619185246616733248975988547481205089587140094824699399195 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 1012342140226545198034816009592587758664446293949591496727259132413974051463822852777832763875931713039306844164967938917446756412606856561515925773381239846266592182038241671018988100874997963370462115954290910232079179611879042899704690647779142063458784495147868758924258882856546841273449483458962050866734793340431919050689686358666553195771203620935246330210770870498866648911859971235736207856609038347775945978230593647711922837771129153839362366308662664268624664267797655457350903438633055652486258342330835394193356540028191680298774095296575324761200460223765491309443437294126529889520775593027336771645324040971407516635026796370862214427043136467515649279626071065359522210729337593730749660624804311155628094594358474 false (.node 8198440615646432016403488150297449439231571318379276911381917003490411921263748743943958310881661527030432674928313493542499929319115160548931348196153378980181981741575584128912479302533710691499286437260842637223850709243210953620000079354831477715718707075904729292736902098196041464506222296111809935786378114131985654903991414255543219295 false (.node 3671746206736420797420217871378796680999358462650035689922446224934096077054632554375282149230543718329374137487960327495897710238120141790618599362838587352625089649100147991230877385120530326398287513595785622203109117123002181182078840673953362346865660174212454214995475956035544152427913540561523922791026814666548244388900758161005407243009477830587981088998443882456476243849315307385542210788533846674546 true .nil (.node 2958337 true .nil .nil)) (.node 8370093058 true (.node 17213426691 true .nil .nil) .nil)) (.node 175302580367674091014975138278785390480922420001055115013940837790539098704989723158896198029717020057220846634257545373711393765494877671817829303501737548857591844713469075065384278298280811434562185441014227588351797151890057618481655355777097009584126650580366540738262091911121155267292132159751094615978485021835947970373125027176608399126483954122209586823316592969246631325611869562512984814615606391122761594913512081989290361325515171695578172023637169758014830875905071644726418045193941647936156240465238328181684895801756515738732075402545320312344138713322002566296614699092069953698478087286193338501339908436049946541883893152891976816922469999233309252523255985901398774543038824974553836097763971397768606874689920768808805590526715569380406510357505404153873728568444307916619784889906591092354912961434657150859591711973887841438172023806234439992932357689803765908730717624998562188263359640757595871646488559865685219752645496041690045274338277460893454224348138620437778 true .nil .nil))) (.node 2455168022943581627398 false (.node 63391635009076978539172515142227294126798461184872760261232614301695309490554647575 false (.node 113024666847679130986891585591536792988075819986221482402972365119612560434660692727284972402065823399268091636562897082235124203908819188257687001447314475 false (.node 832363804186633434055272263325681321678667467115958779029779632528512111776038536036654026629808667100783445338925300120911618915688491943227473946402340441607490529248662551165878201342314993678139302596665209501302204249011127360 false (.node 33557506 true .nil (.node 319720211447957622988713341427557698329118561293 false (.node 39516866536704347444659934657312516812007396455260129111168975083989479457591150938921625253869640232095727623301738390868645718704788428306984901043032458002303665659709867206456464774433494002300063617741673060229285722795042788547636007203954728753491037380914538597618425900233950186490922734362435235119108690309239675930265227865417477793449404123375585985637 false (.node 33557506 true .nil (.node 33670468160340089643965706860918886722537953454350407687690724053900390567449437742895131031801538333101122176031 true .nil .nil)) (.node 9225989122 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 22151283137539 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 22526217161299963792306993766066373548860532644499948063631071116737578930188391874691066338326081607223848333210223400287006846686182953192420825340225706948961982375466754574719760564393760153381421456618286945442354296887910309425321786023487175112264775 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 3771776002 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525503464448595511233795987390387952024304206110794717291477145023292226481947675 false (.node 33557506 true .nil (.node 19056809630868293225092490996572836426763 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068331492618304457477659842362085070648557173219822611 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666335192338991231669179881350307280832449552 true .nil (.node 1764935254326173948344294180388028353934986780509194368870425939639298887458178868522723186403469176692625157721604355497350072755417098430282612083753 true .nil .nil)) .nil) (.node 17959140767688176920277717492608502959248888786147945229571618730964678973155895613205017204975185967957579911418527325155364430796998839334 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 11015446991875 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525572230151026423557318531685945654040561727228370486502697129610783172503331867 false (.node 258498439954104162967651015506423589552978553599108749607221483238737488252429135776792 true .nil (.node 37824031230979 true .nil .nil)) (.node 11265 true (.node 1174558048723030635134185775586589671978153182354770260734335137444474397006361360705792907877954444089885726 false (.node 33557506 true .nil (.node 430533571248138029951258373885048891828610402665147230755321093735009081905767411452410981493728848784986705524460960271834699220415122020555641635055698947204267062631428184149366335856607548284230301232940826481139361316475282594396535340535890975738495503432 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil)) .nil)
def atlas40Trie_7 : WordTrie := (.node 68748838915 false (.node 576601524159907845 false (.node 6141009725669935277388723127304 false (.node 19331705790765648388113585926867424137401601358352736777920338679109282504217484200167992765334755886976978862213744098141804183945688248347285642981705076641837066771946126794358249245725968329417510575669810925309933527400709914298746429021569043553870398684497021855670457143805182690507714903429225439948282793415796930467608994596034177895277216929330721791940833959648212704889651328833755018956419851357298 true .nil (.node 19056809630868293225092481564824785912843 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 67703388249882910177363975 false (.node 1251177913392270554499025403186270296465849920678776491210569717218336641719492175740441955871653786252373467256626771975834169020161858475772467322710933675558793458396955571934270531229531277703011605198753907677884188141892517193199142105080647993289746551484883823404107 false (.node 533372691621900761439487391701198136002364627618432192629485981104511834595338195803862613728368505390053763710749262001848215579370149258565279534596491232287369064730410538033 false (.node 12411232517830270608175483755981236938396566169386263166092888833429981449330519998896698649968470669177699550122751832302135069453022391649443682171473142199428741035176089826493360870720891094560015848139626318977430349793985536706867107283352218498615707579111739467748689492235340913940252308223497601608872618055238732871124537049711660502322853192305954208246221764738434024412240166004316913021994654504376266233419413762909352486274771402197289267908541559661800567393711659961946352483901191972427977600694544373644377969087745889279221616910079978257776305026108575 true .nil (.node 8588254210 true (.node 17213426691 true .nil .nil) .nil)) (.node 24419806217219 true (.node 17213426691 true .nil .nil) .nil)) (.node 120057142127287682288350810460375585917628150481593399338075864208136603926778104234906658709544956765603296042238300069348814701361805105098928002031242148989823494933268050454463220233694136612344159658312170406077757087947058035982479175002399348454430254703795397317415918251278939654358109811666049439439472362714893433727956965062275680773790146428500212649308456192478050959534477755688414931123288788137582600463727704977351402687420719631741384004353151 false (.node 4521497327901569878434796336645218831265582511662645686380663394381599013804303605307257056304593939544822615221330715791276180001000485202288568105544955148614423139127463442522554738070006033637420694897536430474746999704475317099464614724250819734769933465593922888779 true .nil (.node 34490121278467 true .nil .nil)) .nil)) .nil)) (.node 1267524958755190744215462891404345702978871495104044635171962829676577356005348714921744516212115083494512874037171475231255576689434947094615186966534781821404064051364363875497470940510416957465880600819563819911358199374734931711730234435516523317308174667969002387685148047679931008273112527945196797603210689366644427338067304449088141420974595783025059281003093189288500318402631569760405227568462392866159107849465621557268986345832512388224124 false (.node 958119314001202048929583207262250462938310035635075908061461236523751297604432321109868198498167928993593628541091076017733898007219783787586651707297618553877843898961334224384794280236278660813391594978404572169396452873489733917092330402610156613 false (.node 7122095311145693490026149588543609607866113047288784751285437811094160344438499725029311474429131825359187191348558903757056540083753671913186519397378638199940060720443019826552129336179326233746273190888303361711198144038292940404249300143149034473126275422627509413732518697372202890623673416406753342573455944512962563162 true .nil (.node 42257712937987 true .nil .nil)) (.node 7237278722 true (.node 1025 false (.node 33557506 true .nil (.node 489969798368694168223965944434800350900743307139264832376105864811818019301865296389207046477863455772 true .nil .nil)) .nil) .nil)) (.node 60487300500510568790109303036568810325432395459767391923157772774366229652093167476679099768022627507113919062400965978866514905393740021777267677454453273970167273746987482915835162848940722973434132890911058058179118494606954798527428724174436264141627326824993563236580323791626862267277505422630772725280444432308884166724733935477770309196368793191176476768212315152007805183149970080185758890461298198044717121344923984445050138389491434174966433116169920487756939829749219713970242617316161256854614170870340310135969369573879407765079587628376207097368437798611501635450030331889164411887158998809013282244283305657184820657608173550724642505403763220243863174998328313076690403909050429298633101207242212160323943624 false (.node 187640046419829709600968277048430186537319593850920526513790078131383387993016023037893002672180397735378130180262151982853051877055892430773669279356893628651966101984287669858807200056663997390876224547227316750296470469405606177219383190733669850015785122432416479239030513519392257729001174021573106025767153867291448605985759205801612784734290382832528050245426751938554540411018138136985074876328552048020215957465109275842169183833582953246701365001584514467264330633459831203373985636240041247594231335014297224563266512759929919684759407346360036713783272806990449180164863167808727212947353451576822569888793554919067020116931359716946024864694623456211891657502925450961564626532433593577930260453402546589848898475901569099369677 true .nil (.node 10148998146 true .nil .nil)) .nil))) .nil)) (.node 822578828402146901382321272087730532750318586788744823048799306443809646865421150027844699304085622308621200132127 false (.node 433048489555242271104831484150674497934616126468132410213919674294876890259414756009049332765802898620712808582414846064898441120180148566664484809860642698962312116622810069338443987094933905003723831 false (.node 533372691621900761439487391701198136002364627618432192629485981104511834595338195803862613728368505390053763710749262001848215579370149258565279534596491232287369064730410212401 false (.node 958119314001202048929583207262250462938310035635075908061461236523751297604432321109868198498167928993593628541091076017733898007219783787586651707297618553877843898961334224384794280236278660813391594978404572169396452873489733917092330402610134085 false (.node 7122095311145693490026149588543609607866113047288784751285437811094160344438499725029311474429131825359187191348558903757056540083753671913186519397378638199940060720443019826552129336179326233746273190888303361711198144038292940404249300143149034473126275422627509413732518697372202890623673416406753342573455944512962563162 true .nil (.node 41982759502851 true .nil .nil)) (.node 7119815682 true (.node 1025 false (.node 33557506 true .nil (.node 489969798368694168223965944434800350900743307139264832376105864811818019301865296389207046477863455772 true .nil .nil)) .nil) .nil)) (.node 20192224250883 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 36142643781571430836605748572436172727672069581479921199734611701433123420941892507240106339946618048827238491105599262766978241570284026223279984537690607516293470401261840660601311061454287032806152149224753182218748541905694378856840615202806262600574596688325946195522410319834516242223129815787147816466137716506005154137203352025885144040379771179776938021997289170608808820445901931 false (.node 269502242082450978662657519378973175958727747897067408942023718022203386652726149875358167666470643254805959178288621651606332063734560322897944933506545731342698522754160370977077170495391251661623757773490931420013129693536479300228632374063183053420182076589129 false (.node 187640046419829709600968277048430186537319593850920526513790078131383387993016023037893002672180397735378130180262151982853051877055892430773669279356893628651966101984287669858807200056663997390876224547227316750296470469405606177219383190733669850015785122432416479239030513519392257729001174021573106025767153867291448605985759197151200437971190787826208175273029396243072760533790382521543348979960527834109461909263843373408000261382991534225173977438132246206569287879566996109837629605704931096119688067617569222449799171229481268372054036815756307505734538190835161647028959479395592398532685585339810866481066111643878631731129666835368158805717540963146911681034591713682704492377944125709413727765720634146989669627119754650062029 true .nil (.node 10031535106 true .nil .nil)) (.node 28544099247107 true (.node 17213426691 true .nil .nil) .nil)) (.node 809590288091776364823805318036447108802552340944505740442897815579943512951852664619393662999344969008149732846916996567340649107227067584162575457854296275914904583776033230096065228927014267685479505222445985604328918316258219540458044401441750123027304292112888003885361025969579880054681940192144992140446920214411701920554219021826791830181235790131472710346857531995381547873528555119571856100912605210115294266501425015543963010904014309474202945523589466357050904506194534285848903223671694047683558389045969417225694176429101350181752790000075710670929770732432542 true .nil (.node 6105151082445023769966975827054657464611970650670159217927219396197878790142467291507706534013807206068769262297695862925541212803149870015163893380899233405628509323107320885515305824570561491037360927862819763650047639897875453614663762024489186110651802545462663103933711245378629490700866572055891454981854213107061102774416260489095748623427617201280506223885422403032652423357624064613226254941234513434365946025612390771317443491759568365612996841174261638084151234797030141950534674301420862928669133888333219667088 true (.node 4836884158379996202677255 true .nil .nil) .nil)))) .nil)) (.node 330641186770093477113862 false (.node 5275583335427 false (.node 2455168022943581481990 false (.node 1063535153140446429579061747804418034660829171766226231418915996384231373509881023664151577 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525503464448595511233795987390387952024304206110794717291477145023292226481947675 false (.node 33557506 true .nil (.node 19056809630868293225092490996572835480587 true (.node 4836884158379996202677255 true .nil (.node 144790867599170564 true .nil .nil)) .nil)) (.node 11265 true (.node 215732242341683068331492618304457477659842362085070648557173219822611 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666335192338991231669179881350307280832449552 true (.node 4836884158379996202677255 true (.node 766434888325602046885222179386660680929586371304358927 true .nil .nil) .nil) (.node 1764935254326173948344294180388028353934986780509194368870425939639298887458178868522723186403469176692625157721604355497350072755417098430282612083753 true .nil (.node 836299643734044870834308991796368873932694680635490182933138268112561745809986780986312543365997327920336969088189241856848505410918481422244008515591647377964245854819648879423046706 true .nil (.node 19267152112400804888526879328625046079903213790207031834435858162606872671759131236286124542711633312868974984433751784550506850529448663966391752739199313546873633048562966437245357640977472234320210658604089 true .nil .nil)))) .nil) (.node 17959140767688176920277717492608502959248888786147945229571618730964678973155895613205017204975185967957579911418527325155364430796998839334 true .nil (.node 7458426154401160465051734952949732136284395731745328124628048783747806429700599346365396325800982278178919645135110129801437797683480004436089887649064433773590324879737903 true .nil (.node 168210631589195035413822993781151592915520134174045062055747186175925256755962640647684003606438320651327258877837974590405568142279848630746992644570104487766609370118537300092165690654261646472246 true .nil .nil)))) (.node 83256850444355110669368309185273294627428193906641554173590083995171901492530399786369518721743047329301812157221964833 true .nil .nil)) .nil) .nil)) .nil)) .nil) (.node 7578432654339 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525572230151026423557318531685945654040561727228370486502697129610783172502664219 false (.node 15407707688457021890142620534087633463917884445137307024432509138508885398651926 false (.node 33557506 true .nil (.node 5364015047028057799728209291211883857405907184305843215 true .nil .nil)) (.node 24591655252995 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233813997894482003603488742959501362470427789278360910804787599144065593061499016436517918 true .nil .nil)) .nil) .nil)) (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 6237958106115 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393814721546 true (.node 4836884158379996202677255 true .nil (.node 69615292667075588 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 11265 true (.node 3619386427930762640951704976255931031952059905630303141068768721825593363477 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949974156497608300432270745206704746068708344337828882 true (.node 4836884158379996202677255 true (.node 12858643671374503870670889077720532489357505300569623514860561 true (.node 4836884158379996202677255 true (.node 766434888325602046885222179386660680929586371304358927 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) .nil) (.node 83256850444355110669368309185273294627427296517949964973075551320038084161244536943988360007371741533025750830467255329 true .nil .nil)) (.node 72375589813314152105942298934044350572464772755902329562245671196244047048316895038383128 true .nil (.node 1659729205902240029738291187083544998588791655554383091812287984992503724317386122891085684086136421118753089008671 true .nil .nil))) .nil) (.node 712988193963438899579270383894543424239930483334162055089439567974979059688469 true .nil (.node 15331021898452113562139419042776511852494701401471235332409787096767129990539168554302604521204455846940 true .nil .nil))) (.node 792254713579170957066926205406326197446989377011651599 false (.node 914919596494828003031090040740150104335704703503255303981599286515205140 false (.node 33557506 true .nil (.node 206212958211 false (.node 72375589813314152105942298934044350572464772755902329562245671196244047048316895038383128 true .nil (.node 1659729205902240029738291187083544998588791655554383091812287984992503724317386122891085684086136421118753089008671 true .nil .nil)) .nil)) (.node 35452437298179 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 1494233493923603139428090887 false (.node 33557506 true .nil (.node 206212958211 false (.node 9588668131995367279912995329032 true .nil (.node 215361091814551937420634015032101991716098299602673873935 true .nil (.node 1852525219958877117134259358951980172049126137021256234235528042083455021748394809615472359353417089765906971063198771549441337134116 true .nil (.node 42162922628266695251183442204762759939256345619582765874922299539128250680858180124607438888967931595395915358527811521160463605215046422150911748619448103979 true .nil (.node 21704445936873740491155457485189698683311785832827235944536592929308839296704616630394088152280733898288402583011445007707638143109029541150425002402099995875936636927176008736093788204708278638959486861075355649862972746271806 true .nil (.node 79576012849600087716896223125951436800148421185174546812871840905232749964541882465154608893796476746930570284930974973672237031705897266231220453806342236477068397516659342946197264223486182220434891133086442554 true .nil (.node 500388567724735105991887058113043177664358000556569485435537224017784101558857444458926765675527540903497867434598145458142886849506506791704165937748361494350477609581348888902302612863742162461131309431758753649113643799649006032428226039965418533957 true .nil (.node 1860418215827208829942951378947792867192206312601953681823075716764364596510311764086460119741368536285256567271297790692364141164872690176187404376438996662400981042146181166166122273547351059162779590550490726190724748823950010865431617 true .nil (.node 15374141989436490915348869594939491145210411837804458060689433481923738614802258541013684643441429840269319404582822292635024091126949319023646963055828934917643857831289555345373865856357907791195326375390205257664111959746198689137696423799375573452228865862782066059249860960505692818469423095799521072768109654 true .nil (.node 7817617394751268670072112750662008543543447351455713633747137249373463635371446865705343283044261939546943137916894908156622718013848602765982141346449119835302399370435479330584531555110396971870959569657889596802477522717240779135202448693500853540519174116068791259133492050660364174796445832007975609399233310386876108755326243043867902080583691869153445751681652741560147648671328544858340508782 true .nil (.node 357032695146371873793996157316869154303749944271890083088076330107692603096728210560316235526917946332486030248975181743994333582585541379501582320753836581331940199774233640315753440141336732379965378532800077969129138308196645648898338342944033843416500850751351832271486622026024560964130546481938232061362741630907037678021313422177373 true .nil .nil))))))))))) (.node 67703388249882910177363975 false (.node 23789962579481604 true .nil (.node 490109648449061004692828896165614179070987 true .nil (.node 19418565868542162546955233285145250731058495236731216391973588656622204453582172262473213126347109500705007620557389624679682839969107226188067002857069478955 false (.node 33557506 true .nil (.node 78056692248036529049978843121962328693464076 false (.node 8948508855842019405234750899847608586509047868314002477098494273962313623562261504051696704845403742526096245388201890445599911989658138063189544852304806246191364870700069990077987891 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525445560453165061633354619185246616733248975988547481205089587140094824699399195 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) (.node 16720934065155 true (.node 1025 false (.node 33557506 true .nil (.node 121184426940225207634134441066348254124315515846716273370854404164416548254104098296162926060781978277940894908070978847315615730935726987377412200927780877805509795843193214002345287630116449258236175921526322771911668215254479022410107854982883282396887540396311910450990156 true .nil .nil)) .nil) .nil)) .nil)) .nil))) .nil))) .nil)) .nil)) .nil)
def atlas40Trie_8 : WordTrie := (.node 5446844187534154456343139378573307020299 false (.node 5576547761488487998625374790206680087922700 false (.node 655085968511461199448078748533283274956847525511084038601922972986950824741909 false (.node 1622621006030656935946777883057013366063628006868712306567843400637495245813485756679350943744142625553886429278942524473715099241997598615153704 true .nil (.node 10053122581507 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525503464448595511233795987390387952024304206110794717291477145023292226481947675 false (.node 33557506 true .nil (.node 19056809630868293225092490996572835787787 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068331492618304457477659842362085070648557173219822611 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666335192338991231669179881350307280832449552 true (.node 4836884158379996202677255 true .nil .nil) (.node 1764935254326173948344294180388028353934986780509194368870425939639298887458178868522723186403469176692625157721604355497350072755417098430282612083753 true .nil (.node 836299643734044870834308991796368873932694680635490182933138268112561745809986780986312543365997327920336969088189241856848505410918481422244008515591647377964245854819648879423046706 true .nil .nil))) .nil) (.node 17959140767688176920277717492608502959248888786147945229571618730964678973155895613205017204975185967957579911418527325155364430796998839334 true .nil (.node 7458426154401160465051734952949732136284395731745328124628048783747806429700599346365396325800982278178919645135110129801437797683480004436089887649064433773590324879737903 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 3862142308901364641956763365738047206270465506805102276372881925432074937117150509736827484226241665260187883382574112 true .nil (.node 82326153321780600187255641115855507176490912508673666652916667021991614800471411523860021082440911826670154248259866731520260607069779474265127 true .nil (.node 6552741553950848555561090979726731154886627114050377071651572809145097064736555624769195399155944641444758942936574373744291989528789741345640871325149908299355076994706479 false (.node 914919596494828003031090040740150104335704703503255303981599286515205140 false (.node 33557506 true .nil (.node 102554495838014226614298642685307750281743165318574783489696920357444248234767892869320141688906779 true .nil (.node 10926691628395674019219232964815482836742229170226492375160947866300595222036024633649353392107829697370297923988029419049859574759378343269895208 false (.node 4521497327901569878434796336645218831265582511662645686380663394381599013804303605307257056304593939544822615221330715791276180001000485202288568105544955148614423139127463442522554738070006033637420694897536430474746999704475317099464614724250819734769933452636450018379 true (.node 17213426691 true .nil .nil) (.node 23560561032195 true (.node 17213426691 true .nil .nil) .nil)) .nil))) (.node 13902546080771 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346916530159304443695149100970342553659275113105091302466695880123382498329 false (.node 33557506 true .nil (.node 102554495838014226614298642685307750281743165318574783489696920357444248234767892869320141688906779 true .nil (.node 2667649323338787602348445548050654989439020793512327240029528287671043755379888826574549167995075609709545391598639994885219622743988855702567 true (.node 4836884158379996202677255 true .nil .nil) .nil))) (.node 11265 true (.node 12858643671374503870670889077720532489357505300569623514860561 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 40443516653571543608730916482811006010128436958541649757408415035794684245058497126244522482391836652245650763940072249769921692425545407197337910519123895319155600997637920774784036825254758812875918214772853818 true .nil (.node 906294109364512350392689714887992134150129527088339268533444044337510270332823133844264245839768660218542436881000208684586622998627085636376629781865304879557302685555690119778746039359377880662672108847753175669773598668160456644899905 true .nil (.node 4294867959342779178639147100520290828932831986074939913770907473637020933536474032908430806176859716469006602350763370635357562059347414532156199534677413370043063581912760407033821635684500582475838478885226115257868854131998133216365233734752516070928475207 false (.node 54430572711124093320407613096191803124896151643385349274544899090 false (.node 33557506 true .nil (.node 91169029936557414230271381783623029068533726203297824107924059699684119066403511961317607961062875864490731912055133375401035839045009194004515430623065953377185177730362981984842055031086896049692098704702266954447623103989547599276909634 false (.node 137455377591737754246628141876723226594568553613136492964371488073176790464801434749719232762914031334613339864394084815502515917063626901350408453073595365610544948304999497986674213274057187576360773118860867237895814186818975033690863430917119360591868505130138840777416686403608967918694734069803896549648990909675532271756184438055437317491235937 true .nil (.node 33630876093443 true .nil .nil)) .nil)) (.node 19607932480515 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346914804038187850208558646662561642213395266115277878138728763910329994265 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 27634465549173179272092484363242026304178199121756583305329624035277681556226255181828653934274997834676290019542024844128775838197048861626618756008290949009461499898075219608364720641297284626020157410222228137848167604205360741229861736712516034107151144587403741208250665325909026997251508292690 true .nil (.node 627823091252181196599378034361292611921110495408015715815005595249091386681258710460330256647679915131161641549896745732048640616636539505778108175946103607282917634512820774607557480835651140861616490364443961298235801679423119654627283169628987351035684991693206863403098028577780052126320328316500489906597959986436912217 true .nil (.node 177161577250618661752462496803344374194543445869490628095391931826208738179486013638957744370658548780927817487349068515751625352313754626353696304176177425040585624220070662295698672628619722177322385826765147117248110259558825331339799686408032922270847903212930022976493501797215323699626845462665159245453778190796716475599149293968477 false (.node 54314870033386573532852266821860282712461208425571628104728710162 true .nil (.node 27959807476739 true (.node 17213426691 true .nil .nil) .nil)) (.node 1146305789747811060459520856286973388252084023352426361559216397125947726211801291907588006772598861570321568023971256747963750795664365055736258921223699658011317130091038675336637029539505835529549666380959214417570550173235581010805951135413572005072256289762918751484279377813051985755732655752499231161919225071301577796779681485702958149609352645972624959526782049662010472 true .nil (.node 26391363022220794210564174203438293505916433279872173696055271038185708966413813774370750324013830397224517581124335822342074171610518128658306977026211640367288749158835825325561595782725428996457724714718465478802038994803877274358600707932307577104704661548164013988358465746580537078312316472181776295317279877999502757458125834186744151291244214719552985844505098630352968772261336080610976589689967 true .nil (.node 443559999080644073216276116097709683488856868338720022102384488484903739081226200054034087837677513576958118371722234177733110033518754215965547610860798855461416364017620720438241522544928328554174621539065648408711641329313818310199561548850286066422620033285425194715881123169137787206804037567641505424917145916366401925114451081238461550980222851723968426457246986324238885026635716681154609236738964341873 false (.node 3236648358073622736456153485446051596210441300269896567824 true .nil (.node 39886211304451 true .nil .nil)) (.node 2877380437920253667741374860429614726588533246274435235462647603554048757683945104712412456682945168007816648638806245970446120626639178494932857402761144904943877006894874092353232343015657685148386530604514027438486764764312160444273000930628509351029745802124665318079164137862140370176862755757553235571953142683518442859762541829457736227419395536321394465533976399092826449330448371763834016752158844317990318990667492502584240159210344802417788 true .nil (.node 540305678261866084218205547302870479731786543091782732820873056201440939120024848052192838658761621779992815787410877117253665704589785186635314237486039395098554990796535333637586627031883721594186287933216843928911862429168651576384 true .nil (.node 66754204454229029711747815717612829091357224013931091494645865161362266898593247901699054483563824597853722770193416926216227464974924380101582240225653778020265999485729970738371723185960190802004208831955135819178653895532783401660863896652351872181505350645675901388706167572860643616149613232761383460868280447901458063424218013753427676700413175495913468672699069014690315685593872264843547509822907652322811014734655196693584416160855414918003258556438386474023378760835 true .nil (.node 12718301841261652836666786034881677027324626250037482881923510590072693546795252009225425048983991525781084211876002899694080540986938531471852560326845603094278132870196843982944229701264948198306352873590981207544796526944575150746825633984684014110907577415 true .nil (.node 53448667334077269477006923954818499125477788364568179701198603706944433226302319961595797760639708787589468559471880154435852975383124718497730876296887695727796182244833714340651665335349976004826754139527248937712200968357772745229909954616736613592095759452041907667266226529994357210280117951775731768614409807897049900407016244019336479116318388361315875090004815291029463730260751781292898927228163907026104137204852 true .nil (.node 1248135392936744876873461716529906145120644588560249391051458589352835731295971050504239769814730905619352415144333814116487693033244474805062033240753941324469411305362719218034141968769754034722677783934406378190210197155581331525973518895807343119972552788203468798107895704407801789273304413939576960788462213461400654215511432235995293027242455698248679788881587682871628264832035806606507708033652036570790753994194818576087412811599645258875 true .nil .nil))))))))))))))))))) (.node 23789962579481604 true .nil (.node 490109648449061004692828896165614179070987 true .nil (.node 19418565868542162546955233285145250731058495236731216391973588656622204451760920176011592122360113963057958645580133213068302038795533092057844235477186511915 false (.node 33557506 true .nil (.node 78056692248036529049978843121962328693330956 false (.node 8948508855842019405234750899847608586509047868314002477098494273962313623562261504051696704845403742526096245388201890445599911989658138063189544852304806246191364870700066656268708915 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346916530159304443695149100970342553659275113105091302466695880123382498329 false (.node 33557506 true .nil (.node 2667649323338787602348445548050654989439020793512327240029528287671043755379888826574549167995075609709545391598639994885219622743988856394791 true .nil .nil)) (.node 11265 true (.node 12858643671374503870670889077720532489357505300569623514860561 true .nil .nil) .nil)) .nil)) .nil) (.node 14211859246083 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 6340566450856086820150561337340987448391589854863111231288570714195181252776929358993574294723147412060882097631699468298377127238989585032572203865649412571691814237423816058327031568442980990580488680240527158401371774701983499736514608725900257723271037619844304342091 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) (.node 3862142308901364641956763365738047206270465506805102276372881925432074937117150509736827484226241665260187883382574112 true .nil (.node 82326153321780600187255641115855507176490912508673666652916667021991614800471411523860021082440911826670154248259866731520260607069779474265127 true .nil (.node 6552741553950848555561090979726731154886627114050377071651572809145097064736555624769195399155944641444758942936574373744291989528789741345640871325149908299355076994597935 false (.node 1025 false (.node 991294790744236827984418491705977871353975548510286710332667381641631035539472858269014245625401500157008118487538741674323427604888763416369300941699365980998142644184544802357749819497483503920396898125251698014978855058749771571388878258052328076338881416182350569857142679703239310365221060873888239520212584990169015984039155418545632339120615333985492858266798967891534952 true .nil (.node 22736790004155707416813826115745931903577982723489823419529339257027849584266772855455780722571155287766146938156384631682401890366031047773406804239321534876707616652883860502715169395507988007696072349935612178346660595296356922719216299224086745412214323274641637623741521180368323099310068318373339870620322700361682999354242633758284002413590840000827131248500118000398139190019984089641852055073903 true .nil .nil)) (.node 914919596494828003031090040740150104335704703503255303981599286515205140 false (.node 33557506 true .nil (.node 206212958211 false (.node 72375589813314152105942298934044350572464772755902329562245671196244047048316895038383128 true .nil (.node 1659729205902240029738291187083544998588791655554383091812287984992503724317386122891085684086136421118753089008671 true .nil .nil)) (.node 10926691628395674019219232964815482836742229170226492375160947866300595222036024633649353392107829697370297923988029419049859574759378343269698600 false (.node 4521497327901569878434796336645218831265582511662645686380663394381599013804303605307257056304593939544822615221330715791276180001000485202288568105544955148614423139127463442522554738070006033637420694897536430474746999704475317099464614724250819734769933447790392710219 true (.node 1025 false (.node 33557506 true .nil (.node 29204475782435784830091352193075033167042409538257423731333104748059688191545923783755514776602 true .nil .nil)) .nil) (.node 19917245645827 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil))) .nil)) (.node 40443516653571543608730916482811006010128436958541649757408415035794684245058497126244522482391836652245650763940072249769921692425545407197337910519123895319155600997637920774784036825254758812875918214772853818 true .nil (.node 906294109364512350392689714887992134150129527088339268533444044337510270332823133844264245839768660218542436881000208684586622998627085636376629781865304879557302685555690119778746039359377880662672108847753175669773598668160456644899905 true .nil (.node 4294867959342779178639147100520290828932831986074939913770907473637020933536474032908430806176859716469006602350763370635357562059347414532156199534677413370043063581912760407033821635684500582475838478885226115257868854131998133216365233734752516070928319559 false (.node 1025 false (.node 48250567624649355036532032941864410681516856004549944304960665349299402856261582744207344579852743322287564226454885574930754939210833259399725330518922107323885449691073977359547623744127869830787164905289788207934736959774361968402411325365702263623192790888786334175602348258083315697949146832162538933746641080838383158080813490396322107567211524690250862396097147325913757797041967020294170611849448071607346947806403431192811567953119140385605216002124732086752937052782075103472072301699207832418316855711926510229496797620995599304239593434285418834631034552361744365687314114036315302459625660063927685119703323267264291416161483736730200097972 true .nil (.node 1110193133826464012734829605098276675750101398300185162033527839662754238647242755977079985573108069423714447662210722014421879769617419345647508590069390708985580532150762983518324685871949856457218271702466963317889243787727364009086266087311572277807921409352580057695402162444480223130738343640502793525016409702754912738559093501844556671682019026531276145691889792602652079485498205755421138831851207667169854770521684752843494729453189910507563195810804456090932724388055085718923442082129531513050717517966509970176545110561628236569659325468540039993771661208092544879847370044040057126659722226752044205588450336637276697389094891059731138147214270194659440396844676283 true .nil .nil)) (.node 54430572711124093320407613096191803124896151643385349274544899090 false (.node 33557506 true .nil (.node 91169029936557414230271381783623029068533726203297824107924059699684119066403511961317607961062875864490731912055133375401035839045009194004515430623065953377185177730362981984842055031086896049692098704702266954447623103989547599276622914 false (.node 137455377591737754246628141876723226594568553613136492964371488073176790464801434749719232762914031334613339864394084815502515917063626901350408453073595365610544948304999497986674213274057187576360773118860867237895814186818975033690863430917119360591868505130138840777416686403608967918694734069803896549648990909675532271756184438055430615345161313 true .nil (.node 28269120642051 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil)) (.node 27634465549173179272092484363242026304178199121756583305329624035277681556226255181828653934274997834676290019542024844128775838197048861626618756008290949009461499898075219608364720641297284626020157410222228137848167604205360741229861736712516034107151144587403741208250665325909026997251508292690 true .nil (.node 627823091252181196599378034361292611921110495408015715815005595249091386681258710460330256647679915131161641549896745732048640616636539505778108175946103607282917634512820774607557480835651140861616490364443961298235801679423119654627283169628987351035684991693206863403098028577780052126320328316500489906597959986436912217 true .nil .nil)))))))))))) .nil)
def atlas40Trie_9 : WordTrie := (.node 5446844187534154456343139378573307020299 false (.node 177161577250618661752462496803344374194543445869490628095391931826208738179486013638957744370658548780927817487349068515751625352313754626353696304176177425040585624220070662295698672628619722177322385826765147117248110259558825331339799686408032922270847903212930022976493501797215323699626845462665159245453778190796716475599149293745245 false (.node 1025 false (.node 503250010003431841949758684740867098118499317868112749861848570082939850500041862502234961810718336174542074114318849971988296743350571438074304561365763542831665867326698795580768898178595741469061772913462177800420290008505192334084631261895404095848376496590136442956080259079039521178456303926584016384218011806283221770473004317098864868292846098202580239915478106806186350428695983823309310300106199579780587966442575054321646046956115909199208117433917457119271070625522674364985397371975519041468643587367015029791388457689618689512828504481026324378851187016051227163254746337386875369155848466319988970068773239432531614204150434399401431771177374771720988010169785744378481496149184457683594102863537504391732247596451930491269659579040226111388331330690247458826354674009437767561322277354339968980442886170254600473976166504093023679593838526298055765922668232602929277311015637354010181692666 true .nil (.node 11626064512515816914470260793721479540441596851358463003350127044706161872261649009686726439962915574216419608999998806849090784285512313308213258085581232512546406880328800123967450685560277289321961775262707276114996071548012060173637791435860628654583789389751262745753099809178612835498025196854124445943330268849061591039501080824275771893993982437211588742052192147296373879808839558145402221199630292601168396809133362344428823606420422629128397668802006149825328460384461805715673742606575259537978927740539822999422730547501081500682488492624899575399025318652650594236779144569053419611334576239987911368503924452103512707365446868680310608594912809968906676970232041914038073173324210842524516036866526057578584828813840662163013467225926359980783391713086387971351265602239036567169011404655528780689292412012884086994281587036870054551285362008890227415176255874907326399988271493619222353280549652840848193495437948161 true .nil .nil)) (.node 3237418534361515851786867786756770772484612967107989079056 false (.node 33557506 true .nil (.node 3115773856351551811195735254454760248041256182510482016670594341572040187870941598938113959775428316755909006091498308263624585663900672833992722936672836391813787104361090493732460731840490684644596608857181102181966788827330283626574781798425586764683315029170609695917951596016713627960336784175539908938838285742045606371406571185245 true .nil .nil)) .nil)) (.node 1146305789747811060459520856286973388252084023352426361559216397125947726211801291907588006772598861570321568023971256747963750795664365055736258921223699658011317130091038675336637029539505835529549666380959214417570550173235581010805951135413572005072256289762918751484279377813051985755732655752499231161919225071301577796779681485702958149609352645972624959526782049662010472 true .nil (.node 26391363022220794210564174203438293505916433279872173696055271038185708966413813774370750324013830397224517581124335822342074171610518128658306977026211640367288749158835825325561595782725428996457724714718465478802038994803877274358600707932307577104704661548164013988358465746580537078312316472181776295317279877999502757458125834186744151291244214719552985844505098630352968772261336080610976589689967 true .nil (.node 443559999080644073216276116097709683488856868338720022102384488484903739081226200054034087837677513576958118371722234177733110033518754215965547610860798855461416364017620720438241522544928328554174621539065648408711641329313818310199561548850286066422620033285425194715881123169137787206804037567641505424917145916366401925114451081238461550980222851723968426457246986324238885026635716681154609236738964016241 false (.node 1025 false (.node 1112738995130510856258526773326000976260072406100843202544089511699733546970839289529592665084982560015229006892065869613990777960517354614363560391836523061011346966568168843681664541309305232234640370017071576063523000900529127285184705124463858352529778685674085654951126345264364454163154053482063612417639697232031869829810117472265071505940797709495024494048167914983222185305875469398649742733246241344308605693276448691328170626936043596758181240777185655576734958454583921844500652466197197055781512381932659598955856627611172548972868359306641657902899462288637746306788439561500896488234425670276199457824315734821060388152841588015139283504673010101685252511346084815895993303836067102905862054235320115946820683494857817100594102629806462492883536151141354806830551459201379453601650729454132708589481268539541370112487588882262177549999141033516674021199295306279066529217589328057660379043906511819917188250450850278209356035893452992900398243428905347489042668444465010782983679310951864462546004851371486108776696853661321173290231535965719905744291866850894807548462418300636195816966420154296032483848728170885301431610 true .nil (.node 25919832172148681616535453984152575224284350969434302340652170423136970720135463710557662938822325427089203504853204560411140775695155858664102260646741584463107070831959799685527575966446048859241649956718100722006387030234036420123763120084094783656663132361037570267664149058963040257650904323701299820993579357288414085047871702908185637218542740619142608548672993280354484232794895186547591451643490615461103505679952517169493187048560387792208025846030141819351750827272694954157772860246357208280402964966794809505348089769160735983746664296679368457832661640084372184735318629021117314580364052868512529245038053268609732935703951661366001541523462659418599243238194870981116552848139405424676137643876889598147843576696439451934681345505319371004417722460761511151226573356876665866396543470591968600279798030549295899334331829803364041357583168052616321698606799176905218881197285999622507193487855294773734260634060516033394540464094706313286715321059000379715466013423523373195255735136206194877381504567804027179616411610836386570659029118884842831475613686765692057718430415083505601833252590410934990776976457198199576057783634886440355644909303105 true .nil .nil)) (.node 3236648358073622736456153485446051596210441300269896567824 true .nil .nil)) (.node 2877380437920253667741374860429614726588533246274435235462647603554048757683945104712412456682945168007816648638806245970446120626639178494932857402761144904943877006894874092353232343015657685148386530604514027438486764764312160444273000930628509351029745802124665318079164137862140370176862755757553235571953142683518442859762541829457736227419395536321394465533976399092826449330448371763834016752158844317990318990667492502584240159210344802417788 true .nil (.node 540305678261866084218205547302870479731786543091782732820873056201440939120024848052192838658761621779992815787410877117253665704589785186635314237486039395098554990796535333637586627031883721594186287933216843928911862429168651576384 true .nil (.node 66754204454229029711747815717612829091357224013931091494645865161362266898593247901699054483563824597853722770193416926216227464974924380101582240225653778020265999485729970738371723185960190802004208831955135819178653895532783401660863896652351872181505350645675901388706167572860643616149613232761383460868280447901458063424218013753427676700413175495913468672699069014690315685593872264843547509822907652322811014734655196693584416160855414918003258556438386474023378760835 true .nil (.node 12718301841261652836666786034881677027324626250037482881923510590072693546795252009225425048983991525781084211876002899694080540986938531471852560326845603094278132870196843982944229701264948198306352873590981207544796526944575150746825633984684014110907577415 true .nil (.node 53448667334077269477006923954818499125477788364568179701198603706944433226302319961595797760639708787589468559471880154435852975383124718497730876296887695727796182244833714340651665335349976004826754139527248937712200968357772745229909954616736613592095759452041907667266226529994357210280117951775731768614409807897049900407016244019336479116318388361315875090004815291029463730260751781292898927228163907026104137204852 true .nil (.node 1248135392936744876873461716529906145120644588560249391051458589352835731295971050504239769814730905619352415144333814116487693033244474805062033240753941324469411305362719218034141968769754034722677783934406378190210197155581331525973518895807343119972552788203468798107895704407801789273304413939576960788462213461400654215511432235995293027242455698248679788881587682871628264832035806606507708033652036570790753994194818576087412811599645258875 true .nil .nil)))))))))) (.node 6145 false (.node 9217 false (.node 19811877512724464394605431816 true .nil (.node 15361 true (.node 4836884158379996202677255 true .nil (.node 1478310777398276 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 17409 false (.node 19811877512724464394605431816 true .nil (.node 23553 true (.node 4836884158379996202677255 true .nil (.node 2463816893961220 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 19457 false (.node 19811877512724464394605431816 true .nil (.node 29697 true (.node 4836884158379996202677255 true .nil (.node 3308551162428420 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 25601 false (.node 19811877512724464394605431816 true .nil (.node 37889 true (.node 4836884158379996202677255 true .nil (.node 3871604211844100 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 27649 false (.node 19811877512724464394605431816 true .nil (.node 44033 true (.node 4836884158379996202677255 true .nil (.node 4575532230521860 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 41985 false (.node 19811877512724464394605431816 true .nil (.node 60417 true (.node 4836884158379996202677255 true .nil (.node 5701707074003972 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 46081 false (.node 19811877512724464394605431816 true .nil (.node 68609 true (.node 4836884158379996202677255 true .nil (.node 6546338212905988 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 64513 false (.node 19811877512724464394605431816 true .nil (.node 87041 true (.node 4836884158379996202677255 true .nil (.node 7672478696651780 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 70657 false (.node 19811877512724464394605431816 true .nil (.node 97281 true (.node 4836884158379996202677255 true .nil (.node 8517109810385924 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 91137 false (.node 19811877512724464394605431816 true .nil (.node 115713 true (.node 4836884158379996202677255 true .nil (.node 9502512814169092 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 99329 false (.node 19811877512724464394605431816 true .nil (.node 125953 true (.node 4836884158379996202677255 true .nil (.node 10347040840297476 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 128001 false (.node 19811877512724464394605431816 true .nil (.node 152577 true (.node 4836884158379996202677255 true .nil (.node 11754759413529604 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 154625 false (.node 19811877512724464394605431816 true .nil (.node 173057 true (.node 4836884158379996202677255 true .nil (.node 13162512338115588 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) .nil))))))))))))) (.node 66919930966007245459376056430511318003727372 false (.node 2455168022943581545478 false (.node 63391635009076978539172515142227294126798461184872760261232614301695309490554520599 false (.node 113024666847679130986891585591536792988075819986221482402972365119612560434660692727284972402065823399268091636562897082235124203908819188257687001447119915 false (.node 832363804186633434055272263325681321678667467115958779029779632528512111776038536036654026629808667100783445338925300120911618915688491943227473946402340441607490529248662551165878201342314993678139302596665209501302204249011127360 false (.node 33557506 true .nil (.node 319720211447957622988713341427557698329118213133 false (.node 39516866536704347444659934657312516812007396455260129111168975083989479457591150938921625253869640232095727623301738390868645718704788428306984901043032458002303665659709867206456464774433494002300063617741673060229285722795042788547636007203954728753491037380914538597618425900233950186490922734362435235119108690309239675930265227865417477793449404123375585985637 false (.node 33557506 true .nil (.node 33670468160340089643965706860918886722537953454350407687690724053900390567449437742895131031801538333098638386207 true .nil .nil)) (.node 7598097410 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 18026990111747 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 22526217161299963792306993766066373548860532644499948063631071116737578930188391874691066338326081607223848333210223400287006846686182953192420825340225706948961982375466754574719760564393760153381421456618286945442354296887910309425321786023487175112264775 true .nil (.node 11265 true (.node 19705814087964809140330173336009893953345995399812008292446051316480344134825402480236910371917312332529792144378912 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 3075326978 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525503464448595511233795987390387952024304206110794717291477145023292226481947675 false (.node 33557506 true .nil (.node 19056809630868293225092490996572835925003 true (.node 4836884158379996202677255 true (.node 19705814087964809140263423741143741630146623221453369294716259217295634965045477922615000066736543346655935770659872 true .nil .nil) (.node 916858369584959661945709723459638766713490837811034622668898756372184084 true .nil .nil)) .nil)) (.node 11265 true (.node 215732242341683068331492618304457477659842362085070648557173219822611 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666335192338991231669179881350307280832449552 true (.node 4836884158379996202677255 true .nil .nil) (.node 1764935254326173948344294180388028353934986780509194368870425939639298887458178868522723186403469176692625157721604355497350072755417098430282612083753 true .nil (.node 836299643734044870834308991796368873932694680635490182933138268112561745809986780986312543365997327920336969088189241856848505410918481422244008515591647377964245854819648879423046706 true .nil .nil))) .nil) (.node 17959140767688176920277717492608502959248888786147945229571618730964678973155895613205017204975185967957579911418527325155364430796998839334 true .nil (.node 7458426154401160465051734952949732136284395731745328124628048783747806429700599346365396325800982278178919645135110129801437797683480004436089887649064433773590324879737903 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 9056421641219 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525572230151026423557318531685945654040561727228370486502697129610783172502983707 false (.node 258498439954104162967651015506423589552978553599108749607221483238737488252429135776792 true .nil (.node 31156186172419 true (.node 17213426691 true .nil .nil) .nil)) (.node 11265 true (.node 1018766710508675825351357510292230813800853554645558258993864127060486460442345416689714201 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258373885048891828610402665147230755321093735009081905767411452410981493728848784986705524460960271834699220415122020555641635055698947204267062631428184149366335856607548284230301232940826481139361316475282594396535340535890975738495503432 true .nil .nil)) (.node 941281644202388056904848171871377245920130589704079357104942288729838627770179503720431254710797572514652650047543670247483781727489733123202387743455836060604651179670819647522790636439996821928017760613209579993109619701081255622741057 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 6959772746755 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393814944778 true (.node 4836884158379996202677255 true (.node 19705814087964809140263423741143741630146623221453369294716259217295634965045477922615000066736543346655935770659872 true .nil .nil) (.node 916858369584959661945709723459638766713490837811034622668898756370127892 true (.node 4836884158379996202677255 true (.node 19705814087964809140330173336009893953345995399812008292446051316480344134825402480236910371917312332529792144378912 true .nil .nil) (.node 17801369689602631561921518047394584340148937005537135289306079421126306876038367841877886781885467 true .nil (.node 152674744716229636 true .nil .nil))) (.node 89183165278710788 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640951704976255931031952059905630303141068768721825593363477 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949974156497608300432270745206704746068708344337828882 true (.node 4836884158379996202677255 true (.node 12858643671374503870670889077720532489357505300569623514860561 true (.node 4836884158379996202677255 true (.node 766434888325602046885222179386660680929586371304358927 true .nil .nil) .nil) .nil) (.node 83256850444355110669368309185273294627428530427400900123783033748347082991762598352262453239632287002905335154754980897 true .nil .nil)) (.node 72375589813314152105942298934044350572464772755902329562245671196244047048316895038383128 true .nil (.node 1659729205902240029738291187083544998588791655554383091812287984992503724317386122891085684086136421118753089008671 true .nil .nil))) .nil) (.node 712988193963438899579270383894543424239930483334162055089439567974979059688469 true .nil (.node 15331021898452113562139419042776511852494701401471235332409787096767129990539168554302604521204455846940 true .nil (.node 1406787941440027878491060938937994132871311870479085786421844133261339891130936746306146976740868158629842961687257977393821567727843415206596144872489 true (.node 4836884158379996202677255 true (.node 19705814087964809140330173336009893953345995399812008292446051316480344134825402480236910371917312332529792144378912 true .nil .nil) (.node 17801369689602631561921518047394584340148937005537135289306079421126306876038367841877886781885467 true .nil .nil)) (.node 810909979706194154528974431581555061452888432800573548138532673646810623846300446652737018145977962971934316374329422803852298289429984286902785182002098340547580093194435994755366614539386784357036439370350228731333692 true .nil .nil))))) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)))
def atlas40Trie_10 : WordTrie := (.node 3504881176082980890523140418896279437419612140400495751684404881138259434467967625969084444210600351486147478765042905434883437602146281045914692101783154618291473717064881454422192712765466074166 false (.node 914919596494828003031090040740150104335704703503255303981599286515205140 false (.node 33557506 true .nil (.node 206212958211 false (.node 72375589813314152105942298934044350572464772755902329562245671196244047048316895038383128 true .nil (.node 1659729205902240029738291187083544998588791655554383091812287984992503724317386122891085684086136421118753089008671 true .nil .nil)) .nil)) (.node 44904226747395 true .nil .nil)) (.node 67703388249882910177363975 false (.node 6255761849141068746370516200591370216963766767787451255365487045264403 false (.node 2455168022943581598726 false (.node 63391635009076978539172515142227294126798461184872760261232614301695309490554598423 false (.node 1896239249031551879259373300051700547908233456285954834114866411642605762725356328595289075543497165387375015294222378084859399346681505951964270063278890102524973 false (.node 13961594183865616945662982830614470306932829962392207687970373703825019866665666270730407560151554424592060311797218680215822065225745624267786085936468911197663679221525851392761060342229871641158394414355992442561252255476491972868310082 false (.node 33557506 true .nil (.node 319720211447957622988713341427557698328455758861 false (.node 10931569529489783648017950167823660089344448493976733181990841795932876055465489389623061206119879081888702048618672831744994855306303521311194326933330502710400895275928838944869343294370615969628930022876052372569792846550575828143973867919595836329739019256817648541409390811159283778696241384278599348089829635013970484538437211680625666709293529296555017845030699980218696809 false (.node 33557506 true .nil (.node 33670468160340089643965706860918886722537953454350407687690724053900390567449437742895131031801541988083083824159 true .nil .nil)) (.node 8730897410 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 1231873 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393816421386 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640951704976255931031952059905630303141068768721825593363477 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 3520041986 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525503464448595511233795987390387952024304206110794717291477145023292226481947675 false (.node 33557506 true .nil (.node 19056809630868293225092490996572836264971 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068331492618304457477659842362085070648557173219822611 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666335192338991231669179881350307280832449552 true .nil (.node 1764935254326173948344294180388028353934986780509194368870425939639298887458178868522723186403469176692625157721604355497350072755417098430282612083753 true .nil .nil)) .nil) (.node 17959140767688176920277717492608502959248888786147945229571618730964678973155895613205017204975185967957579911418527325155364430796998839334 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 10328050836483 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525572230151026423557318531685945654040561727228370486502697129610783172503227419 false (.node 258498439954104162967651015506423589552978553599108749607221483238737488252429135776792 true .nil (.node 35796143764483 true .nil .nil)) (.node 11265 true (.node 1823522621099922658218239973819079221657770128141125850268972098885791273706591477515347190475388412714305973578102457547751484496800147255008119888291886717933798561802611830942657002554824805524709214828317299734414801229970917064290530839017606483927816389768843792687199497856453809086474074516563504620398134483175143414350710482930782 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 7715905170435 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393815102474 true (.node 4836884158379996202677255 true .nil (.node 15382330907934698599750152303782581254951634708031107939138561208644977079391254 false (.node 301038477722982295731649221688251751761910927585191036406850821507471889647846484356056097826096331885597 true .nil (.node 10501426178 true .nil .nil)) (.node 101431416707294212 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640951704976255931031952059905630303141068768721825593363477 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949974156497608300432270745206704746068708344337828882 true (.node 4836884158379996202677255 true (.node 12858643671374503870670889077720532489357505300569623514860561 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) (.node 72375589813314152105942298934044350572464772755902329562245671196244047048316895038383128 true .nil (.node 1659729205902240029738291187083544998588791655554383091812287984992503724317386122891085684086136421118753089008671 true .nil .nil))) .nil) (.node 712988193963438899579270383894543424239930483334162055089439567974979059688469 true .nil (.node 15331021898452113562139419042776511852494701401471235332409787096767129990539168554302604521204455846940 true .nil (.node 13532780074617434626391707235711392002898131580628547870436786856260698223699842744907982725661622925473600434798488266289554374577919436963562190802998316801727653310310434742839957893017053909553227339082791886687955587676951614579142749659134134869784847715400 true .nil .nil)))) (.node 1399792915244197791136298985702182698772528294332363783924972699752262198058429603706234631596407804750845519181595416685708323 false (.node 33557506 true .nil (.node 102554495838014226614298642685307750281743165318574783489696920357444248234767892869320141688906779 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 56871638152546644706985606049166924706775428109416149639024906776160912355455684221411459666124942925304553923255179541618363427 false (.node 2455168022943581803526 false (.node 63391635009076978539172515142227294126798461184872760261232614301695309490554907671 false (.node 1896239249031551879259373300051700547908233456285954834114866411642605762725356328595289075543497165387375015294222378084859399346681505951964270063278890102987821 false (.node 13961594183865616945662982830614470306932829962392207687970373703825019866665666270730407560151554424592060311797218680215822065225745624267786085936468911197663679221525851392761060342229871641158394414355992442561252255476491972868310082 false (.node 33557506 true .nil (.node 319720211447957622988713341427557698328456547341 false (.node 183401303215268470056065121842813795229511110784322351568627662832193783083772496035414256436293733250728442229317975731517435606362600338598510440935103443360981266637637731607285064227807408175513998842676471881915889661833865593150328680442529978804678749699789162191310294067234514360483040092181065440362259189830545836726021402803579825525826748410631590269934580199324801875053675 true .nil (.node 12708305922 true .nil .nil)) .nil)) (.node 1795073 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393817629706 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 5080785922 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525503464448595511233795987390387952024304206110794717291477145023292226481947675 false (.node 33557506 true .nil (.node 19056809630868293225092490996572837473291 true .nil .nil)) (.node 11265 true (.node 215732242341683068331492618304457477659842362085070648557173219822611 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 14555565716483 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208482080219591427657297423822123830567484900112582803599142039687368891464191187701125508853370543998299929912551815396955879278547313584375216872620762026984457820441651 true .nil (.node 11265 true (.node 1823522621099922658218239973819079221657770128141125850268972098885791273706591477515347190475388412714305973578102457547751484496800147255008119888291886717933798561802611830942657002554824805524709214828317299734414801229970917064290530839017606483927816389768843792687199497856453809086474074516563504620398134483175143414350710482930782 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 10465523352579 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393815665674 true (.node 4836884158379996202677255 true .nil (.node 8819838662012382840771542930941565842448940803222758054473150038300460524897614795596231254043368033995868861593213510764136136544300161601431944782437803450480715831548922231259139123 true .nil (.node 147465807876166660 true .nil .nil))) (.node 11265 true (.node 3619386427930762640951704976255931031952059905630303141068768721825593363477 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949974156497608300432270745206704746068708344337828882 true (.node 4836884158379996202677255 true .nil .nil) (.node 72375589813314152105942298934044350572464772755902329562245671196244047048316895038383128 true .nil (.node 1659729205902240029738291187083544998588791655554383091812287984992503724317386122891085684086136421118753089008671 true .nil .nil))) .nil) (.node 712988193963438899579270383894543424239930483334162055089439567974979059688469 true .nil (.node 15331021898452113562139419042776511852494701401471235332409787096767129990539168554302604521204455846940 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 221124334153693463562617927596863657830198815416841801250091214952129377511758304174799608884250 false (.node 4377630854336939615123402639793471609457426481055465159654209150004507110062936793146469342234 false (.node 20792880479041373819028957583638283561133480733186661408582315783517148494949726194287279388536958621340013922626592 false (.node 951784753959884554507570126003127963655020017986578362268523167227586353739065563527871345642102210756082558731540092012208485105541604428840152857943927638768028392613480649798259620978266265923351899817547562669035590935624025883054358060936727621 false (.node 484321795654272403313393876278540537769195725046091216927574799914675169403721699801569080221070452367764407112086769746994881316935193762774029893860646776905311061700356557002513811494761420740032541244739969950952342051913013086742443077404048487801802269821926095888412574589201605928781530690995427752981411813393363042719402853469 true .nil (.node 2194433 true (.node 17213426691 true .nil .nil) .nil)) (.node 5223429122 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208482080219591427657297423822123830567484900112582803599142039687368891464191488163932018190068268594038970295830570488543945004144282415091496643862477119148619871554611 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 3645912066 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 162298900584238812321398311205897 true (.node 4836884158379996202677255 true (.node 162298900584238812321845105273865 true .nil .nil) .nil) .nil) .nil)) .nil) .nil)) (.node 2597020674 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393815391242 true (.node 4836884158379996202677255 true .nil (.node 15382330907934698599750152303782581254951634708031107939138561208644977079905302 false (.node 301038477722982295731649221688251751761910927585191036406850821507471889647846484356056097826096331885597 true .nil (.node 13069126658 true .nil .nil)) (.node 126489494968906756 true .nil .nil))) (.node 11265 true (.node 3619386427930762640951704976255931031952059905630303141068768721825593363477 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949974156497608300432270745206704746068708344337828882 true (.node 4836884158379996202677255 true (.node 12858643671374503870670889077720532489357505300569623514860561 true .nil .nil) .nil) (.node 72375589813314152105942298934044350572464772755902329562245671196244047048316895038383128 true .nil (.node 1659729205902240029738291187083544998588791655554383091812287984992503724317386122891085684086136421118753089008671 true .nil .nil))) .nil) (.node 712988193963438899579270383894543424239930483334162055089439567974979059688469 true .nil (.node 15331021898452113562139419042776511852494701401471235332409787096767129990539168554302604521204455846940 true .nil (.node 13532780074617434626391707235711392002898131580628547870436786856260698223699842744907982725661622925473600434798488266289554374577919436963562190802998316801727653310310434742839957893017053909553227339082791886687955587676951614579142749659134134869784847715400 true .nil .nil)))) (.node 23484628094321599088616573523706430808769642060144219764768503312087516739945053981718666976371794648562731914109897802573406900587557 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 475990946355646747586864307201899137991792872912532374796373949674973914283782032174064649314472557762911613788678019941426191381126713258193224917066033652932511063768460091252087139379 false (.node 2455168022943582112774 false (.node 63391635009076978539172515142227294126798461184872760261232614301695309490555370519 false (.node 1896239249031551879259373300051700547908233456285954834114866411642605762725356328595289075543497165387375015294222378084859399346681505951964270063278890103657517 false (.node 234236681327057170470648126153510381064998385770325945097939561229792384507341082807958525404695621317136707736049285997215773405858423099395489005550701200448022241654251058400253145750624478175988873302843986103217722320616288751077776726953028 true .nil (.node 2583553 true (.node 17213426691 true .nil .nil) .nil)) (.node 7388322818 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233813997894482003603488742959501362470427789278360910804787599144065593061499016436517918 true .nil .nil)) .nil) .nil)) (.node 20948373441539 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 14693038232579 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393816454154 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640951704976255931031952059905630303141068768721825593363477 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 3734843581733813095666659719083241763852653500295770504299717885102336211184254925679835538130471960630634423803515904060493467922481224295564943884511755143886950688628570350396278785403152822839921280525106835088921943913673462113860481705027 false (.node 2455168022943582575622 false (.node 63391635009076978539172515142227294126798461184872760261232614301695309490556040215 false (.node 1896239249031551879259373300051700547908233456285954834114866411642605762725356328595289075543497165387375015294222378084859399346681505951964270063278890104628269 false (.node 234236681327057170470648126153510381064998385770325945097939561229792384507341082807958525404695621317136707736049285997215773405858423099395489005550701200448022241654251058400253145750624478175988873302843986103217722320616288751077776726953028 true .nil (.node 3791873 true .nil .nil)) (.node 10618907650 true .nil .nil)) (.node 30400045356035 true (.node 17213426691 true .nil .nil) .nil)) (.node 21085845957635 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393817662474 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 3299256538115 false (.node 19811877512724464394605431816 true .nil (.node 257025 true (.node 4836884158379996202677255 true .nil (.node 19215633405502468 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 548140921402160698534110624468336887813446275482369863246000284548710846475950792286769741097375437546823766582028614406623934823424140188668693967976806048610567409709917648852651991070966841383969663531492946319851922802727181601776348697191008331955289625756886085479736123437008243543821904956674732842151673629761853345389522609427478491028677379433140994220251078367092472499832228198562466157305045160857628310879917351214962722215469633842300 true (.node 4836884158379996202677255 true (.node 19705814087964809140263423741143741630146623221453369294716259217295634965045477922615000066736543346655935770659872 true .nil .nil) (.node 168400286554883298668966733415433 false (.node 157164307509953276671437413870246185331374740129109272916184939865148169975315805906614093210026500462491694744113331394577329658549017574025485399100458 true .nil (.node 19056809630868293225092481564824789339147 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 135780884391678980 true .nil .nil))) (.node 312672476763668785619986909791503648059434532131412853672057849526238740966119441730572871853990887885046354726446563963548394088114557444099998209730622518558048238680746569968567563728644491089852581837380501274403893160520164920015797552848053015870380307342547988318297279516350570346152080803416133245284448337727857097781064081735807282538681545213515882754525705293370472 true (.node 4836884158379996202677255 true (.node 19705814087964809140263423741143741630146623221453369294716259217295634965045477922615000066736543346655935770659872 true .nil .nil) (.node 168400286554883298668966733415433 false (.node 274104037236765677401604327139374358543445777421 false (.node 301038477722982295731649221688251751761910927585191036406850821507471889647846484356056097826096331885597 true .nil (.node 11592279042 true .nil .nil)) (.node 19056809630868293225092481564824788263947 true (.node 4836884158379996202677255 true (.node 19705814087964809140330173336009893953345995399812008292446051316480344134825402480236910371917312332529792144378912 true .nil .nil) (.node 17801369689602631561921518047394584340148937005537135289306079421126306876038367841877886781885467 true .nil .nil)) .nil)) (.node 94392102068415492 true (.node 17213426691 true .nil .nil) .nil))) (.node 11283782982726781383046649670982485515295401409631302877808086008539975819815422081645378298630401457850993051055919496755536219192865346395254058465340795873975901251592377005563375822159089114896149701507138193841462465737386887993784911565498839268757788388839110138197552756306739065845845877842 true (.node 4836884158379996202677255 true (.node 187117892657617687229342781227092494116455385662478 false (.node 21716759208010434586495452868347222190914717432375604040905735317762443404309 true .nil (.node 368612307235798563907685843073834268087868550344325998836988251154 true .nil .nil)) .nil) (.node 168400286554883298668966733415433 false (.node 274104037236765677401604327139374358543445064717 false (.node 301038477722982295731649221688251751761910927585191036406850821507471889647846484356056097826096331885597 true .nil (.node 8034434050 true (.node 17213426691 true .nil .nil) .nil)) (.node 19056809630868293225092481564824787551243 true (.node 4836884158379996202677255 true (.node 19705814087964809140330173336009893953345995399812008292446051316480344134825402480236910371917312332529792144378912 true .nil .nil) (.node 17801369689602631561921518047394584340148937005537135289306079421126306876038367841877886781885467 true .nil (.node 134936218876253188 true .nil .nil))) .nil)) (.node 66376990002318340 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil))) (.node 24004588003522518659298852546270604668141501314766372204847422443033713147621655062727725187669867119776725039337115381772167149239933486787939007795066042822193176323655272998730636323185839427173237121117381690 true (.node 4836884158379996202677255 true (.node 13369264419544654588504536251324144319292828847258593122273610782042082976882649558633796470204356489424525738727908559109178196704441943046357385377451150711612204936689465432506086817423841020300811741457289287230517134135256941312765053928220359557935082704243659669061134713901405813265414020529267291694040998669011672862191292872118379271759666626567335497054965079353076124454888509282496862022774319885602145058007533034813397974000705744108176375727321073696210596312378152899764603864603847248353524286603744611268023955358532040797973219238145696962782594489362143878291530453093540 true .nil .nil) .nil) .nil)))))))))) .nil))
def atlas40Trie_11 : WordTrie := (.node 67703388249882910177363975 false (.node 24004588003522518659298852546270604668141501314766372204847422443033713147621655062727725187669867119776725039337115381772167149239933486787939007795066042822193176323655272998730636323185839427173237121117381690 false (.node 1809693213965381325129650509451963872927251329042250418722067948139842634773 false (.node 316020439029823094991959120210190626543986108043108892756655225874 false (.node 1063535153140446429579061747804418034660829171766226231418915996384231373509910581774281753 true .nil (.node 32084142445571 true (.node 17213426691 true .nil .nil) .nil)) (.node 368612307235798563907685843073834268087868550344325998836988251154 true .nil .nil)) (.node 168400286554883298668966733415433 false (.node 274104037236765677401604327139374358543444567053 false (.node 301038477722982295731649221688251751761910927585191036406850821507471889647846484356056097826096331885597 true .nil (.node 5567470594 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393817279498 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640951704976255931031952059905630303141068768721825593363477 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092481564824787053579 true (.node 4836884158379996202677255 true (.node 19705814087964809140330173336009893953345995399812008292446051316480344134825402480236910371917312332529792144378912 true .nil .nil) (.node 17801369689602631561921518047394584340148937005537135289306079421126306876038367841877886781885467 true .nil (.node 93547436552989700 true (.node 17213426691 true .nil .nil) .nil))) .nil)) (.node 47371723687949316 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140263423741143741630146623221453369294716259217295634965045477922615000066736543346655935770659872 true .nil .nil) .nil)) .nil) .nil))) (.node 3192231166649657648323823081418402413834133654693637750787314924566125484628475160833595074421288566386768746429987872 true (.node 4836884158379996202677255 true (.node 187117892657617687229342781227092494116455385662478 false (.node 316020439029823094991959120210190626543986108043108892756654746642 false (.node 63391635009076978539172515142227294126798461184872760261232614301695309490555462679 false (.node 113024666847679130986891585591536792988075819986221482402972365119612560434660692727284972402065823399268091636562897082235124203908819188257687001448485931 false (.node 13964747333420853435967058700623833880968486687977337482878883327331473857882742143410728522038052046621937631675342967993360347458191618045787067533164488494384255827159129332020990413611508588976777557753613099488599361961777469082045506 true .nil (.node 45866584714243 true .nil .nil)) (.node 7799479298 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233813997894482003603488742959501362470427789278360910804787599144065593061499016436517918 true .nil .nil)) .nil) .nil)) (.node 22391860040707 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 368612307235798563907685843073834268087868550344325998836988251154 true .nil .nil)) .nil) (.node 168400286554883298668966733415433 false (.node 274104037236765677401604327139374358543444227085 false (.node 301038477722982295731649221688251751761910927585191036406850821507471889647846484356056097826096331885597 true .nil (.node 3897639938 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393816204298 true (.node 4836884158379996202677255 true (.node 19705814087964809140263423741143741630146623221453369294716259217295634965045477922615000066736543346655935770659872 true .nil .nil) (.node 916858369584959661945709723459638766713490837811034622668898756372392980 true .nil .nil)) (.node 11265 true (.node 3619386427930762640951704976255931031952059905630303141068768721825593363477 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949974156497608300432270745206704746068708344337828882 true .nil (.node 72375589813314152105942298934044350572464772755902329562245671196244047048316895038383128 true .nil .nil)) .nil) (.node 712988193963438899579270383894543424239930483334162055089439567974979059688469 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092481564824786713611 true (.node 4836884158379996202677255 true (.node 19705814087964809140330173336009893953345995399812008292446051316480344134825402480236910371917312332529792144378912 true .nil .nil) (.node 17801369689602631561921518047394584340148937005537135289306079421126306876038367841877886781885467 true .nil (.node 65532324486892548 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140330173336009893953345995399812008292446051316480344134825402480236910371917312332529792144378912 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 34420025335759876 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140263423741143741630146623221453369294716259217295634965045477922615000066736543346655935770659872 true .nil .nil) .nil)) .nil) .nil))) (.node 22945503298034692 true (.node 4836884158379996202677255 true (.node 187117892657617687229342781227092494116455385662478 false (.node 316020439029823094991959120210190626543986108043108892756654410770 false (.node 63391635009076978539172515142227294126798461184872760261232614301695309490554983447 false (.node 113024666847679130986891585591536792988075819986221482402972365119612560434660692727284972402065823399268091636562897082235124203908819188257687001447793707 false (.node 832363804186633434055272263325681321678667467115958779029779632528512111776038536036654026629808667100783445338925300120911618915688491943227473946402340441607490529248662551165878201342314993678139302596665209501302204249011127360 false (.node 33557506 true .nil (.node 319720211447957622988713341427557698329119396877 false (.node 662983005529460765218107770291618074058679483927533522285969907482709638587569578990890913955225790016160155013299898159095696850185475696006799993537580842915577096364734939454036704117062006511292664128593481132847736097048556592706015582238304538518729888203677491592581416908219432811998492753709198225604072224795220838852060665187327955115904038049162855205943905383 true .nil (.node 13471906818 true .nil .nil)) .nil)) (.node 31843565542403 true (.node 17213426691 true .nil .nil) .nil)) (.node 5433199618 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525503464448595511233795987390387952024304206110794717291477145023292226481947675 false (.node 33557506 true .nil (.node 19056809630868293225092490996572837708811 true .nil .nil)) (.node 11265 true (.node 215732242341683068331492618304457477659842362085070648557173219822611 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 15586668332035 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208482080219591427657297423822123830567484900112582803599142039687368891464191263071456633229355735930790401059543774301286444918188587121571842984728853270442586606144563 true .nil (.node 11265 true (.node 1018766710508675825351357510292230813800853554645558258993864127060486460442345416689714201 false (.node 4836884158379996219444231 true .nil (.node 941281644202388056904848171871377245920130589704079357104942288729838627770179503720431254710797572514652650047543670247483781727489733123202387743455836060604651179670819647522790636439996821928017760613209579993109619701081255622741057 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685843073834268087868550344325998836988251154 true .nil .nil)) .nil) (.node 168400286554883298668966733415433 false (.node 274104037236765677401604327139374358543443997709 false (.node 301038477722982295731649221688251751761910927585191036406850821507471889647846484356056097826096331885597 true .nil (.node 2764837890 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393815491594 true (.node 4836884158379996202677255 true (.node 19705814087964809140263423741143741630146623221453369294716259217295634965045477922615000066736543346655935770659872 true .nil .nil) (.node 916858369584959661945709723459638766713490837811034622668898756371076116 true (.node 4836884158379996202677255 true (.node 19705814087964809140330173336009893953345995399812008292446051316480344134825402480236910371917312332529792144378912 true .nil .nil) (.node 17801369689602631561921518047394584340148937005537135289306079421126306876038367841877886781885467 true .nil .nil)) (.node 133950815880856580 true .nil .nil))) (.node 11265 true (.node 3619386427930762640951704976255931031952059905630303141068768721825593363477 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949974156497608300432270745206704746068708344337828882 true (.node 4836884158379996202677255 true (.node 12858643671374503870670889077720532489357505300569623514860561 true .nil .nil) .nil) (.node 72375589813314152105942298934044350572464772755902329562245671196244047048316895038383128 true .nil (.node 1659729205902240029738291187083544998588791655554383091812287984992503724317386122891085684086136421118753089008671 true .nil (.node 360961389646071760173792122514493310111905293038719355660652933779256291168902382903247372292210733423976684994524730010346260703948552999866743923944000893230531275155794024080478066119817387153105075627844681337915 true .nil .nil)))) .nil) (.node 712988193963438899579270383894543424239930483334162055089439567974979059688469 true .nil (.node 15331021898452113562139419042776511852494701401471235332409787096767129990539168554302604521204455846940 true .nil (.node 1406787941440027878491060938937994132871311870479085786421844133261339891130936746306146976740868158629842961687257977393821567727843415206596144872489 true (.node 4836884158379996202677255 true .nil .nil) (.node 810909979706194154528974431581555061452888432800573548138532673646810623846300446652737018145977962971934316374329422803852298289429984286902785182002098340547580093194435994755366614539386784357036439370350228731333692 true .nil (.node 12047220958685887119910024435988754024134544837822551364847878305071474216439765027222750989125029420659855604339988977965036895376064840595048252086759850130003744169552553383460245657071300626370590513130508631220128272696651141045574175810 true .nil .nil)))))) (.node 23484628094321599088616573523706430808769642060150229896653826661400673825219289243336091922530112205206604708752527537705760514378789 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092481564824786484235 true (.node 4836884158379996202677255 true (.node 19705814087964809140330173336009893953345995399812008292446051316480344134825402480236910371917312332529792144378912 true .nil .nil) (.node 17801369689602631561921518047394584340148937005537135289306079421126306876038367841877886781885467 true .nil (.node 46527058172523524 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140330173336009893953345995399812008292446051316480344134825402480236910371917312332529792144378912 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 27380779324064772 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 187117892657617687229342781227092494116455385662478 false (.node 21716759208010434586495452868347222190914717432375604040905738837265148197909 true .nil (.node 368612307235798563907685843073834268087868550344325998836988251154 true .nil .nil)) .nil) .nil)) .nil) .nil))) (.node 655085968511461199448078748533283274956847525511084038601922972986950824678421 false (.node 343603363253721297203492033357875296201266952931765749869549239568225745603193907171369010644687240391715810797888918436898 false (.node 533372691621900761439487391701198136002364627618432192629485981104511834595338195803862613728368505390053763710749262001848215579370149258565279534596491232287369064730409772081 false (.node 42963555947194612303616043941518071922542918270190505286189281605615841114048057222641064789629975522393246829089070722543112038309287402075186595922094888442876373026247121462557253584973787860102608323641 false (.node 1122730136521792214636971323962877372593947690034190 false (.node 7120527176603999199354389854536828961140069344157519455761719294481101208505977859098924613727917790036744148796096321431723822570855672348166219865364164421791634714519173617779643121004156596757838673755437640989127012574759836985092393360558768380114802898446643735929389210546611882175926346667075841058176144247760094298 false (.node 33557506 true .nil (.node 1037720416986078872551991839953495067410287956709620705526342129935534159510316847659117307473524147783216495648960285317129175758946787502500989252397550004631626119215826241016336729867281827010906385636085696329093690343781558999131026297211654951946063111235039610943577580409012050015610515074175096310949236558064113961997343288327992873250489788675936918843897695086363561457443429346651787001824639686250938921990116699137325197546857293885753513073739572487950147039363920310538635291258812722760452903097465222997150394851324666881832114012906047590229306960420064515759393328496437446267184833328131430126988651577794918250575641560149330722092476966821832158427848547126088951030340280101405433468327105495305416 true .nil .nil)) (.node 2071553 true (.node 17213426691 true .nil .nil) .nil)) (.node 78056692248036529049978804489522326514854924 false (.node 424509961077314227224954938205695724956161561446713492350902426904091855552107079328853575851269473156880568942341739163223298793062786573957593405090489280220273776080788363608844836722572221383230280333060226542425045015710171485200482615420164732523338521875590647085459154687655144371013248944685062323418613941336 false (.node 33557506 true .nil (.node 3686723520197002104310939216537317503999872615983764154372942307473458923220437269418132002391260996117297905701662889005125037154708378404147500622231448678867852936262802092756126825100999879659770915209476547144110731018077769071545291834865905200796217842827599821093290540437391695942798023058396341543849160797415829647024914473737719354392722282516485413524689931179254146926589204665260355558716157170094510202191414475438741890720454203437902639979659892082847460647263279098291659971224948075257203265426909181835932897824412612366490073439683095871475881852578340603553970817718280720197529469001911476395881367470768944527642323912513942146742076298500268052912900441582613663302319784670951115972 true .nil .nil)) (.node 34799451227139 true .nil .nil)) .nil)) (.node 4896179202 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346916530159304443695149100970342553659275113105091302466695880123382498329 false (.node 33557506 true .nil (.node 2667649323338787602348445548050654989439020793512327240029528287671043755379888826574549167995075609709545391598639994885219622743988856370215 true .nil .nil)) (.node 11265 true (.node 12858643671374503870670889077720532489357505300569623514860561 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 14108746466307 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 6340566450856086820150561337340987448391589854863111231288570714195181252776929358993574294723147412060882097631699468298377127238989585032572203865649412571691814237423816058327031568442738156968960464106662225663018834838653198881633091285743781172053674584193653279819 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 8540840969219 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 139575754321584322178383920752140288607341528098961707494752834910677775108633600654792818751903884497965103297421610300698213347009131558 true (.node 4836884158379996202677255 true (.node 19705814087964809140263423741143741630146623221453369294716259217295634965045477922615000066736543346655935770659872 true .nil .nil) (.node 916858369584959661945709723459638766713490837811034622668898756371895316 true .nil (.node 142679358462974980 true .nil .nil))) (.node 11265 true (.node 215732242341683068331492618304457477659842362085070648557173219822611 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666335192338991231669179881350307280832449552 true (.node 4836884158379996202677255 true (.node 766434888325602046885222179386660680929586371304358927 true .nil .nil) .nil) (.node 836299643734044870834308991796368873932694680635490182933138268112561745809986780986312543365997327920336969088189241856848505410918481422244008515591647377964245854819648879423046706 true .nil (.node 19267152112400804888526879328625046079903213790207031834435858162606872671759131236286124542711633312868974984433751784550506850529448663966391752739199313546873633048562966437245357640977472234320210658604089 true .nil .nil))) .nil) (.node 7458426154401160465051734952949732136284395731745328124628048783747806429700599346365396325800982278178919645135110129801437797683480004436089887649064433773590324879737903 true .nil (.node 168210631589195035413822993781151592915520134174045062055747186175925256755962640647684003606438320651327258877837974590405568142279848630746992644570104487766609370118537300092165690654261646472246 true .nil .nil))) (.node 83256850444355110669368309185273294627428136010596935515492372209679397148576473151377185901461027600509808200657144865 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 726861899060263203794918079141511838661084863088959559372182551821767100193864839024224828807772453202377507271196778167314919078647866157771293833067802456458522712050519418832239739840662969304211595408966741335099751360245101177137256366144694591925192068894001617680189961880081566176931804040225989618011414060087868467606719732794347325795132483217019863538694896352562153979282853328267051496286987669347605390620938585317454332115812360985419126032894791316790704365645617572835632940442354098273220140515547815010200881248435197480605889030179534669237996270478285628881433307856381145444605869557235787029622061077085452498248877879373215213128631720200773288547188838360666051395647617638223579911233417480623906262918615137836068242570268046047965125640223794296532693858524361552035017974336207925133509894243887676934871709524484814569481919293515356172416460556805608021738522004055400161202675344069630435362874967985294745273605 false (.node 1122730136521792214636971323962877372593949083253774 false (.node 3671746206736420797420217871378796680999358462650035689922446224934096077054632554375282149230543718329374137487960327495897710238120141790618599362838587352625089649100147991230877385120530326398287513595785622203109117123002181182078840673953362346865660174212454214995475956035544152427913540561523922791026814666548244388900758161005407243009477830587981088998443882456476243849315307385542210788533846674546 true .nil (.node 2944001 true .nil .nil)) (.node 29972592967414005477402961860506712632747096332662679523691739940565822990722716471202092681043513575290262190084389068023984930906050942649730129136320479200346870236176483250082895600603002669249270663338216521497433375073551186211740305513725277706051605886185404243475521135841016669534699652263086885172439013898070356417312091006826018704952403482867341138848446212499998288772555888165212003328751643427051215174083371054716493666847415078012 true .nil .nil)) .nil))))) .nil)
def atlas40Trie_12 : WordTrie := (.node 67703388249882910177363975 false (.node 6552741553950848555561090979726731154886627114050377071651572809145097064736555624769195399155944641444758942936574373744291989528789741345640871325149908299355076994595887 false (.node 2856148924013421885792852203744981294524764143927839236999689740434765532764766209201262763340600069639497912536792790012062328738871133721674953926404123818461027558310281959699511694673424987086433375614146150593596 false (.node 4521497327901569878434796336645218831265582511662645686380663394381599013804303605307257056304593939544822615221330715791276180001000485202288568105544955148614423139127463442522554738070006033637420694897536430474746999704475317099464614724250819734769933447652911803467 true (.node 1025 false (.node 33557506 true .nil (.node 29204475782435784830091352193075033167042409538257423731333104748059688191545923783755514776602 true .nil .nil)) .nil) (.node 19814132866051 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 11702876699651 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1164578131874164266579121668904449022273807467045221559197370476726673734270869991583762151390269955990488442514231245092743879417968639263347679469088462091783495591995652674476706759353925866889678886582597162889381876141140560960 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 12858643671374503870670889077720532489357505300569623514860561 true (.node 4836884158379996202677255 true (.node 766434888325602046885222179386660680929586371304358927 true .nil .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 4294867959342779178639147100520290828932831986074939913770907473637020933536474032908430806176859716469006602350763370635357562059347414532156199534677413370043063581912760407033821635684500582475838478885226115257868854131998133216365233734752516070928317511 false (.node 1417749392295671067358943139849146578189248123156932834115502417405029086397882205637713394395280822774678848871593074194950222319500138434640986553035453474803429966704023942348685136815547135174992764492963186839873118741887378940795732622870147298709945050384562392586592194541368324728866910237961300 false (.node 137455377591737754246628141876723226594568553613136492964371488073176790464801434749719232762914031334613339864394084815502515917063626901350408453073595365610544948304999497986674213274057187576360773118860867237895814186818975033690863430917119360591868505130138840777416686403608967918694734069803896549648990909675532271756184438055430477864254561 true .nil (.node 28166007862275 true (.node 17213426691 true .nil .nil) .nil)) (.node 16342834295811 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 579171765595722680038342891636496118601002693266502203889927845536178931850969380299237690262608910637419683796916671007092793728139443945749604817050404301846157015810607722395125693185766181949845774277231833221203855764978784010422819161238547502870108054408623533602034780742144845743557010779305806398297340220504 true .nil (.node 11265 true (.node 766434888325602046885222179386660680929586371304358927 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 1251177913392270554499025403186270296465849920678776491210569717218336641719492175740441955871653786252373467256626771975834169020161858475772467322710933675558793458396955571934270531229531277703011605198753907677884188141892517193199142105080647993289746551484883823191115 false (.node 533372691621900761439487391701198136002364627618432192629485981104511834595338195803862613728368505390053763710749262001848215579370149258565279534596491232287369064730410230833 false (.node 65841457908817883277452026913634486938894426696979929849623660301459720807177599420996069366721081135096557249567333818457872127545736692030010877583773379641410456400512941796131474452842816014979098548376407419590872594400698121050456551866193504735533192264 true .nil (.node 7186936834 true (.node 17213426691 true .nil .nil) .nil)) (.node 20467177671683 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 3056962995723800296784679236703798453263871026888524232064890161634805084070658718509072106148654706076097274918293906601600562926935389215215959992312204126702533411933975064870566163262032507739797564472 false (.node 20792880479041373819028957583638283561133480733186661408582315783517148494949726194287279388536958621340013922849824 false (.node 951784753959884554507570126003127963655020017986578362268523167227586353739065563527871345642102210756082558731540092012208485105541604428840152857943927638768028392613480649798259620978266265923351899817547562669035590935624025883054358060937092165 false (.node 484321795654272403313393876278540537769195725046091216927574799914675169403721699801569080221070452367764407112086769746994881316935193762774029893860646776905311061700356557002513811494761420740032541244739969950952342051913013086742443077404048487801802269821926095888412574589201605928781530690995427752981411813393363042721693650013 true .nil (.node 2659329 true (.node 17213426691 true .nil .nil) .nil)) (.node 6263942146 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 4384332802 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 162298900584238812321398311205897 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil) .nil)) (.node 177161577250618661752462496803344374194543445869490628095391931826208738179486013638957744370658548780927817487349068515751625352313754626353696304176177425040585624220070662295698672628619722177322385826765147117248110259558825331339799686408032922270847903212930022976493501797215323699626845462665159245453778190796716475599149293743197 false (.node 2881867502806935535273880010253002651287426127925208826733042477301003917640321088023476363676437027989935595962422920900019458937644953029028341214170702055464318057393845386553991655220495655264499926500379873116471187512745705873019549251239826785263494983146090465383614459819080505990874890103568800791453138286805403782905065384246362719973983220799256500563788059814299623497891421944941 true .nil (.node 23182461262851 true (.node 17213426691 true .nil .nil) .nil)) (.node 120057142127287682288350810460375585917628150481593399338075864208136603926778104234906658709544956765603296042238300069348814701361805105098928002031242148989823494933268050454463220233694136612344159658312170406077757087947058035982479175002399348454430254703795397317415918251278939654358109811666049439439472362714893433727956965062275680773790146428500212649308456192478050959534477755688414931123288788137582600463727704977351402687420719631741384004050047 false (.node 4521497327901569878434796336645218831265582511662645686380663394381599013804303605307257056304593939544822615221330715791276180001000485202288568105544955148614423139127463442522554738070006033637420694897536430474746999704475317099464614724250819734769933458582472049739 true .nil (.node 28819052667907 true (.node 17213426691 true .nil .nil) .nil)) (.node 30481211037842501777282167256728995697394422879036485526882216666565602384991737868966877442112260438522097561091900271830674544165320210563746368822049047882256228372718594592227298033275421788865967420535426340999215056062157052211089601373617360888474188121525322316146262973363114761136488480540410458435611603527258358744928135214576504621015902255140825775527311175314644212494471872817291299063253954103564512767092 true .nil (.node 2870676305903978062772697106440091744339840707867724881424484788700532070123377250941742393163190524917367873314519895420069956074280583572004712486812443703241173447737872191361735211990162004750520198096324781625256106635153908079294424215030844741593489648019766264592475130736202672204643566679352078358253706820994170061587802190905387312886991179868005763124865758154086135248177647823202875154908610138456379102698484905618915449035240095138574371812638142618617274912108138295414198173157476713805932598594594689914680223443050483349672656037858889850419143419181711962079430537094174960398131303129822188241985479825675228530171104849074 true .nil (.node 43679593589978776828897246689128847388420768068401150711182113735240666027365668735703128162095436655039957357571405075572325461123571987202490615451480600803138707053817050150780234594429677268984385868862999865129728749418229147298440504522058855841247847331005465862997056144461 false (.node 1063535153140446429579061747804418034660829171766226231418915996384231373509916115311660057 true .nil (.node 36414820441091 true .nil .nil)) (.node 1121339157551671733838786367262132855671653231520613238600168342790729408603279302195820078522024171608601479367188975342427745480530968532983984217801607575378291381611687524750614722736135572456407717319108862317299262919471986528805718748106587333655744818011033027665336767563379458578784330134336384813992515545894568498490019699986669025262436568410480685021427340741154182951042414973246232927467604690459878428986303420713766369637828038637925175084191756371593503148087444613 false (.node 4598702639193260911153034542951945718144702852259353615 true .nil (.node 19056809630868293225092481564824419664907 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 18645985104832364901959175589484948058498592425046047194004176993892929568531164979677655615712070104134298309144478709770126099300281794975769653118499736513677610116224785691666459684057838521640786134229651850483718062834483320984819138204165766452090472560908822107666658502063734301782046660631733456381537736648175251643387515919417293084407576388989833265189303880339838496613415969575053515572959901157784404909549067605619971931112759234720465695355367137101959686405711203457043590755641175027620763719199247856253928987169694598498278269021849945308459653861755776315144320767448034468 true .nil .nil))))))))))) (.node 6255761849141068746370516200591370216963766767787451255365487045227539 false (.node 2455168022943581533190 false (.node 63391635009076978539172515142227294126798461184872760261232614301695309490554491927 false (.node 1896239249031551879259373300051700547908233456285954834114866411642605762725356328595289075543497165387375015294222378084859399346681505951964270063278890102361133 false (.node 13961594183865616945662982830614470306932829962392207687970373703825019866665666270730407560151554424592060311797218680215822065225745624267786085936468911197663679221525851392761060342229871641158394414355992442561252255476491972868310082 false (.node 33557506 true .nil (.node 319720211447957622988713341427557698328455441421 false (.node 10931569529489783648017950167823660089344448493976733181990841795932876055465489389623061206119879081888702048618672831744994855306303521311194326933330502710400895275928838944869343294370615969628930022876052372569792846550575828143973867919595836329739019256817648541409390811159283778696241384278599348089829635013970484538437211680625666709293529296555017845030699980218696809 false (.node 33557506 true .nil (.node 33670468160340089643965706860918886722537953454350407687690724053900390567449437742895131031801541988080893723679 true .nil .nil)) (.node 7287620610 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 1014785 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393815985162 true (.node 4836884158379996202677255 true (.node 19705814087964809140263423741143741630146623221453369294716259217295634965045477922615000066736543346655935770659872 true .nil .nil) (.node 916858369584959661945709723459638766713490837811034622668898756371958804 true .nil .nil)) (.node 11265 true (.node 3619386427930762640951704976255931031952059905630303141068768721825593363477 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949974156497608300432270745206704746068708344337828882 true .nil (.node 72375589813314152105942298934044350572464772755902329562245671196244047048316895038383128 true .nil .nil)) .nil) (.node 712988193963438899579270383894543424239930483334162055089439567974979059688469 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 2924286978 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525503464448595511233795987390387952024304206110794717291477145023292226481947675 false (.node 33557506 true .nil (.node 19056809630868293225092490996572835828747 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068331492618304457477659842362085070648557173219822611 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666335192338991231669179881350307280832449552 true (.node 4836884158379996202677255 true .nil .nil) (.node 1764935254326173948344294180388028353934986780509194368870425939639298887458178868522723186403469176692625157721604355497350072755417098430282612083753 true .nil (.node 836299643734044870834308991796368873932694680635490182933138268112561745809986780986312543365997327920336969088189241856848505410918481422244008515591647377964245854819648879423046706 true .nil .nil))) .nil) (.node 17959140767688176920277717492608502959248888786147945229571618730964678973155895613205017204975185967957579911418527325155364430796998839334 true .nil (.node 7458426154401160465051734952949732136284395731745328124628048783747806429700599346365396325800982278178919645135110129801437797683480004436089887649064433773590324879737903 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 8678347041795 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525572230151026423557318531685945654040561727228370486502697129610783172502909979 false (.node 258498439954104162967651015506423589552978553599108749607221483238737488252429135776792 true .nil (.node 29884481457155 true (.node 17213426691 true .nil .nil) .nil)) (.node 11265 true (.node 1823522621099922658218239973819079221657770128141125850268972098885791273706591477515347190475388412714305973578102457547751484496800147255008119888291886717933798561802611830942657002554824805524709214828317299734414801229970917064290530839017606483927816389768843792687199497856453809086474074516563504620398134483175143414350710482930782 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 6856643177475 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393814885386 true (.node 4836884158379996202677255 true (.node 1354173232781838759301012508691237438984855590735618573271407019694600614841114531606617836218123500600352388935607205630624803 true .nil .nil) (.node 15382330907934698599750152303782581254951634708031107939138561208644977079038998 false (.node 301038477722982295731649221688251751761910927585191036406850821507471889647846484356056097826096331885597 true .nil (.node 8714118146 true (.node 17213426691 true .nil .nil) .nil)) (.node 84537590901931012 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640951704976255931031952059905630303141068768721825593363477 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949974156497608300432270745206704746068708344337828882 true (.node 4836884158379996202677255 true (.node 12858643671374503870670889077720532489357505300569623514860561 true (.node 4836884158379996202677255 true (.node 766434888325602046885222179386660680929586371304358927 true .nil .nil) .nil) .nil) (.node 83256850444355110669368309185273294627428233710172229501032260847697998228998724347926747535686935892846314877360278561 true .nil .nil)) (.node 72375589813314152105942298934044350572464772755902329562245671196244047048316895038383128 true .nil (.node 1659729205902240029738291187083544998588791655554383091812287984992503724317386122891085684086136421118753089008671 true .nil .nil))) .nil) (.node 712988193963438899579270383894543424239930483334162055089439567974979059688469 true .nil (.node 15331021898452113562139419042776511852494701401471235332409787096767129990539168554302604521204455846940 true .nil (.node 13532780074617434626391707235711392002898131580628547870436786856260698223699842744907982725661622925473600434798488266289554374577919436963562190802998316801727653310310434742839957893017053909553227339082791886687955587676951614579142749659134134869784847715400 true .nil .nil)))) (.node 792254713579170957066926205406326197446989377011999759 false (.node 914919596494828003031090040740150104335704703503255303981599286515205140 false (.node 33557506 true .nil (.node 206212958211 false (.node 72375589813314152105942298934044350572464772755902329562245671196244047048316895038383128 true .nil (.node 1659729205902240029738291187083544998588791655554383091812287984992503724317386122891085684086136421118753089008671 true .nil .nil)) .nil)) (.node 42704515408899 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 268568717837476825820244550745856613934917800524506312962122711645540297460364528067412329074190605514711765891654142362701579631931522579588480332841 false (.node 63391635009076978539172515142227294126798461184872760261232614301695309490554743831 false (.node 1896239249031551879259373300051700547908233456285954834114866411642605762725356328595289075543497165387375015294222378084859399346681505951964270063278890102742061 false (.node 13961594183865616945662982830614470306932829962392207687970373703825019866665666270730407560151554424592060311797218680215822065225745624267786085936468911197663679221525851392761060342229871641158394414355992442561252255476491972868310082 false (.node 33557506 true .nil (.node 319720211447957622988713341427557698328456111117 false (.node 183401303215268470056065121842813795229511110784322351568627662832193783083772496035414256436293733250728442229317975731517435606362600338598510440935103443360981266637637731607285064227807408175513998842676471881915889661833865593150328680442529978804678749699789162191310294067234514360483040092181065440362259189830545836726021402803579825525826748410631590269934580199324801875053675 true .nil (.node 10518205442 true .nil .nil)) .nil)) (.node 1477633 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393816955914 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640951704976255931031952059905630303141068768721825593363477 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 4191347714 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525503464448595511233795987390387952024304206110794717291477145023292226481947675 false (.node 33557506 true .nil (.node 19056809630868293225092490996572836799499 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068331492618304457477659842362085070648557173219822611 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 12115352986627 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525572230151026423557318531685945654040561727228370486502697129610783172503579675 false (.node 258498439954104162967651015506423589552978553599108749607221483238737488252429135776792 true .nil (.node 43116958137347 true .nil .nil)) (.node 11265 true (.node 1823522621099922658218239973819079221657770128141125850268972098885791273706591477515347190475388412714305973578102457547751484496800147255008119888291886717933798561802611830942657002554824805524709214828317299734414801229970917064290530839017606483927816389768843792687199497856453809086474074516563504620398134483175143414350710482930782 true .nil .nil) .nil)) .nil)) .nil) .nil)) .nil)))
def atlas40Trie_13 : WordTrie := (.node 3908189214962139170096554891582587354567917653541463557661666878928958576003271854532247075610075342624794079043991839901741772123130235942 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393815348234 true (.node 4836884158379996202677255 true .nil (.node 15382330907934698599750152303782581254951634708031107939138561208644977079827478 false (.node 301038477722982295731649221688251751761910927585191036406850821507471889647846484356056097826096331885597 true .nil (.node 12691526658 true .nil .nil)) (.node 123251639064677380 true .nil .nil))) (.node 11265 true (.node 3619386427930762640951704976255931031952059905630303141068768721825593363477 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949974156497608300432270745206704746068708344337828882 true (.node 4836884158379996202677255 true (.node 12858643671374503870670889077720532489357505300569623514860561 true .nil .nil) .nil) (.node 72375589813314152105942298934044350572464772755902329562245671196244047048316895038383128 true .nil (.node 1659729205902240029738291187083544998588791655554383091812287984992503724317386122891085684086136421118753089008671 true .nil .nil))) .nil) (.node 712988193963438899579270383894543424239930483334162055089439567974979059688469 true .nil (.node 15331021898452113562139419042776511852494701401471235332409787096767129990539168554302604521204455846940 true .nil (.node 13532780074617434626391707235711392002898131580628547870436786856260698223699842744907982725661622925473600434798488266289554374577919436963562190802998316801727653310310434742839957893017053909553227339082791886687955587676951614579142749659134134869784847715400 true .nil .nil)))) (.node 23484628094321599088616573523706430808769642060141487886638810880581536246638583408256201091754377577360971552908702468422337076136997 true .nil .nil)) .nil) .nil)) .nil)) .nil) (.node 221124334153693463562617927596863657830198815416841801250091214952129377511758304174799608814618 false (.node 4377630854336939615123402639793471609457426481055465159654209150004507110062936793146469227546 false (.node 20792880479041373819028957583638283561133480733186661408582315783517148494949726194287279388536958621340013922452512 false (.node 951784753959884554507570126003127963655020017986578362268523167227586353739065563527871345642102210756082558731540092012208485105541604428840152857943927638768028392613480649798259620978266265923351899817547562669035590935624025883054358060936406085 false (.node 118242625892156348465184051825815560978807550060080863507708691385418742530205493115617451225847278410098732205099309020262422196517381289739753392055821967017898208422938612549441848509463237485359507139829094226306724133767825460630479266944347775342236882280743675754006976218066798322456428391356305603755227493504239024100957276 false (.node 25770010925538721541596035491591588682886435796132171514335258909794702430761247484773642488590197840255501988114954583735712923712531920269379160203080820839301527666446754821875985520284615608588803046393596384238619420841092443444617223242495256871617375156955947624210022017209536958292072509232346883750152574494529173360517670136260790995870496726551056554791399313933439259617422133668308028597173612754284815705558545532399982297462915976662133971731788679046082074641594526108807 true .nil (.node 2630657 true (.node 17213426691 true .nil .nil) .nil)) (.node 1833985 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393817707530 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 4333986818 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208482080219591427657297423822123830567484900112582803599142039687368891464191215201111189368932708622316723439156989591779193768686697172271283156768308832029991296306227 true .nil (.node 11265 true (.node 1823522621099922658218239973819079221657770128141125850268972098885791273706591477515347190475388412714305973578102457547751484496800147255008119888291886717933798561802611830942657002554824805524709214828317299734414801229970917064290530839017606483927816389768843792687199497856453809086474074516563504620398134483175143414350710482930782 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 3041758210 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 659127864029497838874497349401759456775330578132353138750427629207801922265802115050896839099262600443975087330689780352199165426724744660147694332107162301484 true .nil (.node 11265 true (.node 162298900584238812321398311205897 true (.node 4836884158379996202677255 true (.node 162298900584238812321845105273865 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 2185864194 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393815141386 true (.node 4836884158379996202677255 true .nil (.node 15382330907934698599750152303782581254951634708031107939138561208644977079446550 false (.node 301038477722982295731649221688251751761910927585191036406850821507471889647846484356056097826096331885597 true .nil (.node 10820287490 true .nil .nil)) (.node 104387660103570436 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640951704976255931031952059905630303141068768721825593363477 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949974156497608300432270745206704746068708344337828882 true (.node 4836884158379996202677255 true (.node 12858643671374503870670889077720532489357505300569623514860561 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) (.node 72375589813314152105942298934044350572464772755902329562245671196244047048316895038383128 true .nil (.node 1659729205902240029738291187083544998588791655554383091812287984992503724317386122891085684086136421118753089008671 true .nil .nil))) .nil) (.node 712988193963438899579270383894543424239930483334162055089439567974979059688469 true .nil (.node 15331021898452113562139419042776511852494701401471235332409787096767129990539168554302604521204455846940 true .nil (.node 13532780074617434626391707235711392002898131580628547870436786856260698223699842744907982725661622925473600434798488266289554374577919436963562190802998316801727653310310434742839957893017053909553227339082791886687955587676951614579142749659134134869784847715400 true .nil .nil)))) (.node 1399792915244197791136298985702182698772528294332501287030942012734327688603127420596810389703198252920642375062604813527155747 false (.node 33557506 true .nil (.node 102554495838014226614298642685307750281743165318574783489696920357444248234767892869320141688906779 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 475990946355646747586864307201899137991792872912532374796373949674973914283782032174064649314472557762911613788678019941426191381126713258193224917066033652932511063768460091252087032883 false (.node 2455168022943581948934 false (.node 63391635009076978539172515142227294126798461184872760261232614301695309490555124759 false (.node 1896239249031551879259373300051700547908233456285954834114866411642605762725356328595289075543497165387375015294222378084859399346681505951964270063278890103305261 false (.node 13961594183865616945662982830614470306932829962392207687970373703825019866665666270730407560151554424592060311797218680215822065225745624267786085936468911197663679221525851392761060342229871641158394414355992442561252255476491972868310082 false (.node 33557506 true .nil (.node 106484041024451434073949146944859528467508225495577232896268541766044262380873554107609897617029272509061282635736042714988800088998151303446812761559909468615419605612414052480549601773848544851468996526309815239816345615143480850191418934733446659179640917314681611464916268662757314475298679590216258076498561750884475719910031230447902485485691437760683518974782175374936913788970453865357812187087432655463391535665329176410328184 true .nil .nil)) (.node 2147329 true (.node 17213426691 true .nil .nil) .nil)) (.node 6087736322 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 430100999613400620631909131802407788599821780381814994909388915629322903658047021119098714808555824745501 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 17305234224131 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208482080219591427657297423822123830567484900112582803599142039687368891464191453534320420503804802030462267336401832613581252683228021600703857619380381142424614753799219 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 12252825502723 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393816017930 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640951704976255931031952059905630303141068768721825593363477 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949974156497608300432270745206704746068708344337828882 true .nil (.node 72375589813314152105942298934044350572464772755902329562245671196244047048316895038383128 true .nil .nil)) .nil) (.node 712988193963438899579270383894543424239930483334162055089439567974979059688469 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 3734843581733813095666659719083241763852653500295770504299717885102336211184254925679835538130471960630634423803515904060493467922481224295564943884511755143886950688628570350396278785403152822839921280525106835088921943913673462113860481541187 false (.node 2455168022943582329862 false (.node 63391635009076978539172515142227294126798461184872760261232614301695309490555687959 false (.node 1896239249031551879259373300051700547908233456285954834114866411642605762725356328595289075543497165387375015294222378084859399346681505951964270063278890104093741 false (.node 234236681327057170470648126153510381064998385770325945097939561229792384507341082807958525404695621317136707736049285997215773405858423099395489005550701200448022241654251058400253145750624478175988873302843986103217722320616288751077776726953028 true .nil (.node 3118081 true .nil .nil)) (.node 8831599618 true (.node 17213426691 true .nil .nil) .nil)) (.node 25072842632195 true (.node 17213426691 true .nil .nil) .nil)) (.node 17442706740227 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393816988682 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640951704976255931031952059905630303141068768721825593363477 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 3299256517635 false (.node 19811877512724464394605431816 true .nil (.node 232449 true (.node 4836884158379996202677255 true .nil (.node 17526474248858628 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 548140921402160698534110624468336887813446275482369863246000284548710846475950792286769741097375437546823766582028614406623934823424140188668693967976806048610567409709917648852651991070966841383969663531492946319851922802727181601776348697191008331955289625756886085479736123437008243543821904956674732842151673629761853345389522609427478491028677379433140994220251078367092472499832228198562466157305045160857628310879917351214962722215469633567868 true (.node 4836884158379996202677255 true (.node 19705814087964809140263423741143741630146623221453369294716259217295634965045477922615000066736543346655935770659872 true .nil .nil) (.node 168400286554883298668966733415433 false (.node 274104037236765677401604327139374358543446260749 false (.node 301038477722982295731649221688251751761910927585191036406850821507471889647846484356056097826096331885597 true .nil (.node 14017311746 true .nil .nil)) (.node 19056809630868293225092481564824788747275 true (.node 4836884158379996202677255 true (.node 19705814087964809140330173336009893953345995399812008292446051316480344134825402480236910371917312332529792144378912 true .nil .nil) (.node 17801369689602631561921518047394584340148937005537135289306079421126306876038367841877886781885467 true .nil .nil)) .nil)) (.node 113256424643709956 true (.node 17213426691 true .nil .nil) .nil))) (.node 312672476763668785619986909791503648059434532131412853672057849526238740966119441730572871853990887885046354726446563963548394088114557444099998209730622518558048238680746569968567563728644491089852581837380501274403893160520164920015797552848053015870380307342547988318297279516350570346152080803416133245284448337727857097781064081735807282538681545213515882754525705293186152 true (.node 4836884158379996202677255 true (.node 19705814087964809140263423741143741630146623221453369294716259217295634965045477922615000066736543346655935770659872 true .nil .nil) (.node 168400286554883298668966733415433 false (.node 274104037236765677401604327139374358543445392397 false (.node 301038477722982295731649221688251751761910927585191036406850821507471889647846484356056097826096331885597 true .nil (.node 9611975682 true (.node 17213426691 true .nil .nil) .nil)) (.node 19056809630868293225092481564824787878923 true (.node 4836884158379996202677255 true (.node 19705814087964809140330173336009893953345995399812008292446051316480344134825402480236910371917312332529792144378912 true .nil .nil) (.node 17801369689602631561921518047394584340148937005537135289306079421126306876038367841877886781885467 true .nil (.node 161402978010342404 true .nil .nil))) .nil)) (.node 79047110290181124 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil))) (.node 11283782982726781383046649670982485515295401409631302877808086008539975819815422081645378298630401457850993051055919496755536219192865346395254058465340795873975901251592377005563375822159089114896149701507138193841462465737386887993784911565498839268757788388839110138197552756306739065845845757010 true (.node 4836884158379996202677255 true (.node 187117892657617687229342781227092494116455385662478 false (.node 316020439029823094991959120210190626543986108043108892756655551506 false (.node 1063535153140446429579061747804418034660829171766226231418915996384231373509918452478727193 true .nil (.node 38236457171971 true .nil .nil)) (.node 368612307235798563907685843073834268087868550344325998836988251154 true .nil .nil)) .nil) (.node 168400286554883298668966733415433 false (.node 274104037236765677401604327139374358543444790285 false (.node 301038477722982295731649221688251751761910927585191036406850821507471889647846484356056097826096331885597 true .nil (.node 6691871746 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393818004490 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092481564824787276811 true (.node 4836884158379996202677255 true (.node 19705814087964809140330173336009893953345995399812008292446051316480344134825402480236910371917312332529792144378912 true .nil .nil) (.node 17801369689602631561921518047394584340148937005537135289306079421126306876038367841877886781885467 true .nil (.node 112411759128284164 true (.node 17213426691 true .nil .nil) .nil))) .nil)) (.node 55677847596227588 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil))) (.node 1354306301010302882258654215 false (.node 19811877512724464394605431816 true .nil (.node 312321 true (.node 4836884158379996202677255 true .nil (.node 22594123626576900 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 24004588003522518659298852546270604668141501314766372204847422443033713147621655062727725187669867119776725039337115381772167149239933486787939007795066042822193176323655272998730636323185839427173237121117301818 true (.node 4836884158379996202677255 true (.node 187117892657617687229342781227092494116455385662478 false (.node 316020439029823094991959120210190626543986108043108892756654973970 false (.node 63391635009076978539172515142227294126798461184872760261232614301695309490555788311 false (.node 2943945741452193856750755109244584962692818134743192909821337056176960798814288096187453808980313799932075791776419100417390456368653142441844031463037461450156558713893848953483436331822957378038946958048371172938242814122140596784623718701656517847033005318878556773085576156692185308511221709891086962225576109967742715779719532650977327098480924796547106268036516833427401924091191752658029 true .nil (.node 9301509122 true (.node 17213426691 true .nil .nil) .nil)) (.node 26619442015235 true (.node 17213426691 true .nil .nil) .nil)) (.node 368612307235798563907685843073834268087868550344325998836988251154 true .nil .nil)) .nil) (.node 168400286554883298668966733415433 false (.node 274104037236765677401604327139374358543444382733 false (.node 301038477722982295731649221688251751761910927585191036406850821507471889647846484356056097826096331885597 true .nil (.node 4652837890 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393816687626 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640951704976255931031952059905630303141068768721825593363477 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092481564824786869259 true (.node 4836884158379996202677255 true (.node 19705814087964809140330173336009893953345995399812008292446051316480344134825402480236910371917312332529792144378912 true .nil .nil) (.node 17801369689602631561921518047394584340148937005537135289306079421126306876038367841877886781885467 true .nil (.node 78202444774755332 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil))) .nil)) (.node 39910608942834692 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140263423741143741630146623221453369294716259217295634965045477922615000066736543346655935770659872 true .nil .nil) .nil)) .nil) .nil))) (.node 3192231166649657648323823081418402413834133654693637750787314924566125484628475160833595074421288566386768746429946912 true (.node 4836884158379996202677255 true (.node 187117892657617687229342781227092494116455385662478 false (.node 316020439029823094991959120210190626543986108043108892756654568466 false (.node 63391635009076978539172515142227294126798461184872760261232614301695309490555210775 false (.node 113024666847679130986891585591536792988075819986221482402972365119612560434660692727284972402065823399268091636562897082235124203908819188257687001448119339 false (.node 832363804186633434055272263325681321678667467115958779029779632528512111776038536036654026629808667100783445338925300120911618915688491943227473946402340441607490529248662551165878201342314993678139302596665209501302204249011127360 false (.node 33557506 true .nil (.node 378307309121522316082849879652128523118395978691519736780935210877157247696103746401656364433905109896548253267167257861523155326716300506659178524064099064019519242623771703572987288636899661790895756659474020617059037750163876813281977235464887833581898480637142479340210588915510642135452871556312839577383424676820492950854938538600100630742738065170154116862694039800929892813711485019608627377299444392765285207156 true .nil .nil)) (.node 37995880268803 true .nil .nil)) (.node 6465324034 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 430100999613400620631909131802407788599821780381814994909388915629322903658047021119098714808555824745501 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 18576896957443 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208482080219591427657297423822123830567484900112582803599142039687368891464191545200939355555678684110518245758419079929658967650359300227024078566538870492576393006681139 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685843073834268087868550344325998836988251154 true .nil .nil)) .nil) .nil) .nil)))))))))))
def atlas40Trie_14 : WordTrie := (.node 3192231166649657648323823081418402413834133654693637750787314924566125484628475160833595074421288566386768746429946912 false (.node 168400286554883298668966733415433 false (.node 274104037236765677401604327139374358543444106253 false (.node 301038477722982295731649221688251751761910927585191036406850821507471889647846484356056097826096331885597 true .nil (.node 3259921410 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393815819274 true (.node 4836884158379996202677255 true (.node 19705814087964809140263423741143741630146623221453369294716259217295634965045477922615000066736543346655935770659872 true .nil .nil) (.node 916858369584959661945709723459638766713490837811034622668898756371667988 true (.node 4836884158379996202677255 true .nil .nil) (.node 160417575014945796 true .nil .nil))) (.node 11265 true (.node 3619386427930762640951704976255931031952059905630303141068768721825593363477 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949974156497608300432270745206704746068708344337828882 true (.node 4836884158379996202677255 true .nil .nil) (.node 72375589813314152105942298934044350572464772755902329562245671196244047048316895038383128 true .nil (.node 1659729205902240029738291187083544998588791655554383091812287984992503724317386122891085684086136421118753089008671 true .nil (.node 360961389646071760173792122514493310111905293038719355660652933779256291168902382903247372292210733423976684994524730010346260703948552999866743923944000893230531275155794024080478066119817387153105075627844681337915 true .nil .nil)))) .nil) (.node 712988193963438899579270383894543424239930483334162055089439567974979059688469 true .nil (.node 15331021898452113562139419042776511852494701401471235332409787096767129990539168554302604521204455846940 true .nil (.node 1406787941440027878491060938937994132871311870479085786421844133261339891130936746306146976740868158629842961687257977393821567727843415206596144872489 true .nil .nil)))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092481564824786592779 true (.node 4836884158379996202677255 true (.node 19705814087964809140330173336009893953345995399812008292446051316480344134825402480236910371917312332529792144378912 true .nil .nil) (.node 17801369689602631561921518047394584340148937005537135289306079421126306876038367841877886781885467 true .nil (.node 54833182080801796 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140330173336009893953345995399812008292446051316480344134825402480236910371917312332529792144378912 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 30196560210586628 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140263423741143741630146623221453369294716259217295634965045477922615000066736543346655935770659872 true .nil .nil) .nil)) .nil) .nil)) (.node 22945503298012164 true (.node 4836884158379996202677255 true (.node 187117892657617687229342781227092494116455385662478 false (.node 316020439029823094991959120210190626543986108043108892756654296082 false (.node 63391635009076978539172515142227294126798461184872760261232614301695309490554805271 false (.node 113024666847679130986891585591536792988075819986221482402972365119612560434660692727284972402065823399268091636562897082235124203908819188257687001447541803 false (.node 832363804186633434055272263325681321678667467115958779029779632528512111776038536036654026629808667100783445338925300120911618915688491943227473946402340441607490529248662551165878201342314993678139302596665209501302204249011127360 false (.node 33557506 true .nil (.node 319720211447957622988713341427557698329118927885 false (.node 662983005529460765218107770291618074058679483927533522285969907482709638587569578990890913955225790016160155013299898159095696850185475696006799993537580842915577096364734939454036704117062006511292664128593481132847736097048556592706015582238304538518729888203677491592581416908219432811998492753709198225604072224795220838852060665187327955115904038049162855205943905383 true .nil (.node 11147547650 true .nil .nil)) .nil)) (.node 26378865112067 true (.node 1025 false (.node 33557506 true .nil (.node 430533571248138029951258373885048891828610402665147230755321093735009081905767411452410981493728848784986705524460960271834699220415122020555641635055698947204267062631428184149366335856607548284230301232940826481139361316475282594396535340535890975738495503432 true .nil .nil)) .nil) .nil)) (.node 4501812226 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525503464448595511233795987390387952024304206110794717291477145023292226481947675 false (.node 33557506 true .nil (.node 19056809630868293225092490996572836994059 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068331492618304457477659842362085070648557173219822611 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 12940238441475 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525572230151026423557318531685945654040561727228370486502697129610783172503698459 false (.node 258498439954104162967651015506423589552978553599108749607221483238737488252429135776792 true .nil (.node 45694735676419 true .nil .nil)) (.node 11265 true (.node 1018766710508675825351357510292230813800853554645558258993864127060486460442345416689714201 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258373885048891828610402665147230755321093735009081905767411452410981493728848784986705524460960271834699220415122020555641635055698947204267062631428184149366335856607548284230301232940826481139361316475282594396535340535890975738495503432 true .nil .nil)) (.node 941281644202388056904848171871377245920130589704079357104942288729838627770179503720431254710797572514652650047543670247483781727489733123202387743455836060604651179670819647522790636439996821928017760613209579993109619701081255622741057 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685843073834268087868550344325998836988251154 true .nil .nil)) .nil) (.node 168400286554883298668966733415433 false (.node 274104037236765677401604327139374358543443917837 false (.node 301038477722982295731649221688251751761910927585191036406850821507471889647846484356056097826096331885597 true .nil (.node 2320120834 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393815217162 true (.node 4836884158379996202677255 true (.node 19705814087964809140263423741143741630146623221453369294716259217295634965045477922615000066736543346655935770659872 true .nil .nil) (.node 916858369584959661945709723459638766713490837811034622668898756370592788 true (.node 4836884158379996202677255 true (.node 19705814087964809140330173336009893953345995399812008292446051316480344134825402480236910371917312332529792144378912 true .nil .nil) (.node 17801369689602631561921518047394584340148937005537135289306079421126306876038367841877886781885467 true .nil .nil)) (.node 111426356132887556 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640951704976255931031952059905630303141068768721825593363477 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949974156497608300432270745206704746068708344337828882 true (.node 4836884158379996202677255 true (.node 12858643671374503870670889077720532489357505300569623514860561 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) (.node 72375589813314152105942298934044350572464772755902329562245671196244047048316895038383128 true .nil (.node 1659729205902240029738291187083544998588791655554383091812287984992503724317386122891085684086136421118753089008671 true .nil (.node 360961389646071760173792122514493310111905293038719355660652933779256291168902382903247372292210733423976684994524730010346260703948552999866743923944000893230531275155794024080478066119817387153105075627844681337915 true .nil .nil)))) .nil) (.node 712988193963438899579270383894543424239930483334162055089439567974979059688469 true .nil (.node 15331021898452113562139419042776511852494701401471235332409787096767129990539168554302604521204455846940 true .nil (.node 1406787941440027878491060938937994132871311870479085786421844133261339891130936746306146976740868158629842961687257977393821567727843415206596144872489 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 4810989767569534190653285938087050806125764579284958471904614357483249076797174529777244474854512126478149225503 true .nil (.node 546769950595448976017454931139645578368266285921578512206916553247325799377411013054664593769739941655740322875490706577164686245494616050043681497718046053238396035970940088497674445642559846316448864526685073949459260373300199652401389217379271376510662567417222757210082543072107854799384358964471471526555559390357387974814808447518274399278331619777048138939065970986087 true .nil .nil)) .nil) (.node 4606565494432400978058442499582736965421424997069276998134737560475036396980150789161957769639809983890781447785240926511505859757496483804976526080259528217750842985401168899406305409711113514809784838192414074828268643215564234515925570323447223047672741828492434522916547144490468514503381540546183330974643237826634228820455143931753600309743005787549895494756 true .nil .nil)) (.node 17801369689602631561921518047394584340148937005537135289306079421126306876038367841877886781885467 true .nil .nil)) (.node 810909979706194154528974431581555061452888432800573548138532673646810623846300446652737018145977962971934316374329422803852298289429984286902785182002098340547580093194435994755366614539386784357036439370350228731333692 true .nil (.node 12047220958685887119910024435988754024134544837822551364847878305071474216439765027222750989125029420659855604339988977965036895376064840595048252086759850130003744169552553383460245657071300626370590513130508631220128272696651141045574175810 true .nil .nil)))))) (.node 1399792915244197791136298985702182698772528294332783530248457970960672642879086097372202735290820751795488552923624101780653091 false (.node 33557506 true .nil (.node 102554495838014226614298642685307750281743165318574783489696920357444248234767892869320141688906779 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092481564824786404363 true (.node 4836884158379996202677255 true (.node 19705814087964809140330173336009893953345995399812008292446051316480344134825402480236910371917312332529792144378912 true .nil .nil) (.node 17801369689602631561921518047394584340148937005537135289306079421126306876038367841877886781885467 true .nil (.node 39065943427408900 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140330173336009893953345995399812008292446051316480344134825402480236910371917312332529792144378912 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 25128292063874052 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 187117892657617687229342781227092494116455385662478 false (.node 316020439029823094991959120210190626543986108043108892756655584274 false (.node 1063535153140446429579061747804418034660829171766226231418915996384231373509919449229990937 true .nil (.node 39061334240259 true .nil .nil)) (.node 368612307235798563907685843073834268087868550344325998836988251154 true .nil .nil)) .nil) .nil)) .nil) .nil))) (.node 655085968511461199448078748533283274956847525511084038601922972986950824633365 false (.node 343603363253721297203492033357875296201266952931765749869549239568225745603193907171369010644687240391715810797888918326306 false (.node 533372691621900761439487391701198136002364627618432192629485981104511834595338195803862613728368505390053763710749262001848215579370149258565279534596491232287369064730409616433 false (.node 42963555947194612303616043941518071922542918270190505286189281605615841114048057222641064789629975522393246829089070722543112038309287402075186595922094888442876373026247121462557253584973787860102608323641 false (.node 1122730136521792214636971323962877372593947689724942 false (.node 7120527176603999199354389854536828961140069344157519455761719294481101208505977859098924613727917790036744148796096321431723822570855672348166219865364164421791634714519173617779643121004156596757838673755437640989127012574759836985092393360558768380114802898446643735929389210546611882175926346667075841058176144247760094298 false (.node 33557506 true .nil (.node 44755728909908680782721978223884217699296170681247712768659242460367238029459556899427751494073670440428740296654968500428224818214413694033518255145 false (.node 13237794583266701167385673198664765334760665764427164447221332221539379764203293681469509893107566201526731149152578828735386881009124429052557445192280037676249821705354681082771711008347664828561998644413849008151600458392896861344724092204003517097364636468590164275319987788689849299648692747946530188220952598904322101116132568164287513136559984320139911982952659637313218195642308328578018613679261309785657458506970140866192578525270161491720360440188066925529938828315535000447671628606419508503426906213863467996789997505968753875025116002287601467672924831698914463 true .nil (.node 12204821506 true .nil .nil)) .nil)) (.node 1723393 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143512980393817461770 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 78056692248036529049978804489522326514545676 false (.node 424509961077314227224954938205695724956161561446713492350902426904091855552107079328853575851269473156880568942341739163223298793062786573957593405090489280220273776080788363608844836722572221383230280333060226542425045015710171485200482615420164732523338521875590647085459154687655144371013248944685062323418613941336 false (.node 33557506 true .nil (.node 44755728909908680782721978223884217699296170681247712768659242460367238029459556899427751494073670440428740296654968500428224818214413694034457781289 false (.node 48156305539215184186953842936831975247358854357950876074855177566087712108958325937648034236082439434302876759037071326813128766517166759899639191956436886819458902354696735987679844859931978044488398631903893772746501487912311343875370585812130774865718422650005599277471765657429385629682592198549126931596417296833580595105738848497336480514834824217963012776954159614201941032649713519242610298976346083223056904908654634937284927505013486654555904498683406400701625754149801151418702442150150579777495933429710751289385727679016733863838833885468382203035 true .nil (.node 12213214210 true .nil .nil)) .nil)) (.node 28956541971459 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 4048696322 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346916530159304443695149100970342553659275113105091302466695880123382498329 false (.node 33557506 true .nil (.node 2667649323338787602348445548050654989439020793512327240029528287671043755379888826574549167995075609709545391598639994885219622743988855735335 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 12858643671374503870670889077720532489357505300569623514860561 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 11771646516227 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 213899221110820790037978874591162158704649776067831230380105698635178106011730056593497882479316582217148346547266425048903416564372424076986321926778213694689403451784938197601457273971903541 false (.node 15349803693026572289701252328946298172862654322890070938044951255311483616103446 true .nil (.node 41742132245507 true .nil .nil)) (.node 11265 true (.node 187117892657617687229342781227092494116455385662478 false (.node 14543559007234254101624067696587653204559248171987066609881697939078917215918777105420266993745309341966382030471713028750225501429746501638223860487760555623253859606513398218960648041231614259561094736829303403533485498901823824994329592809926494885748460731584353894731545859302372261827690170647540812661679476611476553907826766647741047621158159067836540224578106890914920 true .nil (.node 19056809630868293225092481564824785912843 false (.node 4836884158379996219444231 true .nil (.node 645223205311753702746298493538255782280300254836236963864594354216389478262648624486579195983143841513200699690420922592582660487408280653442090599275005882451503143592896262889188288432343310826600625177175519517213904568702774048469992762375928670220353614232028788057849429684826809593710936130081142147609296797970730073 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 7475319870467 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 139575754321584322178383920752140288607341528098961707494752834910677775108633600654792818751903884497965103297421610300698213347008822310 true (.node 4836884158379996202677255 true (.node 19705814087964809140263423741143741630146623221453369294716259217295634965045477922615000066736543346655935770659872 true .nil .nil) (.node 168400286554883298668966733415433 false (.node 157164307509953276671437413870246185331374490009324207502946169635464611910922390396422634473960270136003226563852156688778100774605689596158612498025514 true .nil (.node 19056809630868293225092481564824788902923 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 118746802151074820 true .nil .nil))) (.node 11265 true (.node 215732242341683068331492618304457477659842362085070648557173219822611 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666335192338991231669179881350307280832449552 true (.node 4836884158379996202677255 true (.node 766434888325602046885222179386660680929586371304358927 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) (.node 836299643734044870834308991796368873932694680635490182933138268112561745809986780986312543365997327920336969088189241856848505410918481422244008515591647377964245854819648879423046706 true .nil (.node 19267152112400804888526879328625046079903213790207031834435858162606872671759131236286124542711633312868974984433751784550506850529448663966391752739199313546873633048562966437245357640977472234320210658604089 true .nil .nil))) .nil) (.node 7458426154401160465051734952949732136284395731745328124628048783747806429700599346365396325800982278178919645135110129801437797683480004436089887649064433773590324879737903 true .nil (.node 168210631589195035413822993781151592915520134174045062055747186175925256755962640647684003606438320651327258877837974590405568142279848630746992644570104487766609370118537300092165690654261646472246 true .nil (.node 15418351208217654123900441732156191431458907838072025516703108722297496932898941926349625290807688540387242157714193057961180690566709171312925938354181015804886859579341759323475766800551897962825706719033821578558013445624800886013761793342531 true .nil .nil)))) (.node 83256850444355110669368309185273294627427227766396980316584518574765735252799249064934964783286843105085246132046531617 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 1751964267960373619369195046293377145964300528681673774110764055518060057860296968645288068997902266753808273961999617380316064928702420091420506473587523369873514217318388269696157740855753130378796633280587823986811052116665799676682953028900016770854361937833001946509626292662188885937910888667263026170529565764216691806029167711597415866856294347027194157085608774814572520101979390834803681670940879927683917464279735313146762311300751129564312302743158315449238389208108429315841983054752925007788980398024852211731694055520372818505602492343378516427813011363727486722442776563827434023972983989266575369251097080232910767735718076715243439468791496478696410194141304505601970789382362993097275430651878867606476521928994017594630926870621842015239876964705977129416391298272722351934291697535235161484686191704414846733553790731412758682917543785426924189067830724172456168212667875631317001607885550971171502840527903599241112032283520818035868324637359332103779407096267421432672607737402556683420007419589385856132321222982980489746662600092125065709332657467891424973342867512281312631218245531721991115491425938616585068949809471391527318998982657308996993741416707719688160975239292864691995973693999840688888179712653882381153152119652311439628318766117214079510623554811151886645713482666175983177788803480439178973520620964859594392903748492701919594771202234861570092141516200718523960709 true .nil .nil))))
def atlas40Trie_15 : WordTrie := (.node 6552741553950848555561090979726731154886627114050377071651572809145097064736555624769195399155944641444758942936574373744291989528789741345640871325149908299355076994511919 false (.node 2856148924013421885792852203744981294524764143927839236999689740434765532764766209201262763340600069639497912536792790012062328738871133721674953926404123818461027558310281959699511694673424987086433375614146150435900 false (.node 269502242082450978662657519378973175958727747897067408942023718022203386652726149875358167666470643254805959178288621651606332063734560322897944933506545731342698522754160370977077170495391251661623757773490931420013129693536479300228632374063183053420182075733065 false (.node 21912502755286317860761724636639770715411424969379379994307129597246865857545612568532390119267172848882698199778412729473497325844156977395740391599437354425365210484332285300581352992692512065281066199017796399003563612577977773726921681698552219137940446691906964399066620056248108984566865 false (.node 4598702639193260911153034542951945718144815443290170383 true (.node 17213426691 true .nil .nil) (.node 78056692248036529049978804489522327907654668 false (.node 218899612217058073256499219461976621582801623710789212375269432150054678501355146501484471091929860324163618413009033896758607076280478515709023844484122413309634944997249676727240645526507950848676627448037161065754201965892104895536282018365255831281491395224937066134538705673760236690215053371933388802313493401671414388710141984998536703128568852309128977005415305559736603486695900509036259814935664 true .nil (.node 40882945799171 true .nil .nil)) .nil)) (.node 5718526978 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346914804038187850208558646662561642213395266115277878138728763910329994265 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 16411604112387 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 187951983690921276985664576621598950376534348457222322376932482378098039640335042733369687897933601875809011908000139573484182483246480185415563989647435734863521916620304541137667646823967207415629859322194595453637844328290676916186762142687694068703893150544074118093639455441194180303502688339780735521096858520456901787331631508431933850678987873 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 9846913799171 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1164578131874164266579121668904449022273807467045221559197370476726673734270869991583762151390269955990488442514231245092743879417968639263347679469088462091783495591995652674476706759353925866889678886582597162889381876141140141120 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 12858643671374503870670889077720532489357505300569623514860561 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 187117892657617706048665811506089120216810212557838 true (.node 4836884158379996202677255 true .nil .nil) (.node 587228252748860614918035355598132055248292246535544371879474985842302079131783825940358040586520437675197234528640125320552365898722441095346338962212304326568633444523616876686624687844482511569652062325207463684995276904140753022438302324725469029658440619560373120074 true .nil .nil)) .nil) (.node 5090602392258081781284320610474195629710857252055516403862785754390698732731343196011534190894576831279683873613961873002968221544574319956464152597360622859100060926350028521002117579105801821779508220697178803094997368125167188068686824237161289876266085447 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 4294867959342779178639147100520290828932831986074939913770907473637020933536474032908430806176859716469006602350763370635357562059347414532156199534677413370043063581912760407033821635684500582475838478885226115257868854131998133216365233734752516070928192583 false (.node 1417749392295671067358943139849146578189248123156932834115502417405029086397882205637713394395280822774678848871593074194950222319500138434640986553035453474803429966704023942348685136815547135174992764492963186839873118741887378940795732622870147298709945050384562392586592194541368324728866910237736020 false (.node 8192978953822717323698290698332978880081686592885046777985780720304059413957681342942668960268141706860860578083639431923777813736416512808228042904948912001284655827581852554480684594753813003084705657891086771362770449329553546529463734085388145482055455752023389385784666919923363203924580458986991438248693401198120848641168143633331358815 false (.node 673523954449960047527162036866308531011977832792726092923348423593536552336062118031324358426748521004190052885046791993487562876709454232065480568183882981156449303893066289591298525274541334992440313578820130027183215593721881106898344382493252569806259134196734193891761261459655588947919822057980591960046708872954178941928255805935301169755346157432449387368246412391 false (.node 1122730136521792214636971323962877372593951122138126 false (.node 6825050483106344718654247970109205904283941485614071885537473250745576066860672529862021061201380702702592230087203535824883311871001365730832636108929171552925585623741246008772184621621734090696897416271820057313900625487301570277656401316768143332843081796691097527481493641276881816068989636975178388553564944530905286717098498671366040343007292246683167005179922595049612743447738663382475107813809629230889165104888414214024841416163770775187584279175981158495524131676677475462 true .nil (.node 3501057 true .nil .nil)) (.node 52956987908272679933042949595548258423938045723425193011628933810058725124082278985645236121578641584522156185555075470113629101572419871515072039235872802148546002048713102871229951122179327317087899126931346278161767816098128920089185573564800369040161905904129361041814207995088764394111768861143712955368855634503402549517745852817424896398280613973748738578758471238325679519953327173121132672822083538541636809253486440896981289720305194186883570700066839274456968258087185093418464956856233676654474444868979526800 true .nil .nil)) (.node 8177099778 true (.node 17213426691 true .nil .nil) .nil)) (.node 23251231079427 true (.node 17213426691 true .nil .nil) .nil)) (.node 13696337298435 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 579171765595722680038342891636496118601002693266502203889927845536178931850969380299237690262608910637419683796916671007092793728139443945749604817050404301846157015810607722395125693185766181949845774277231833221203855764978784010422819161238547502870108054408623533602034780742144845743557010779305806398297339606104 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 766434888325602046885222179386660680929586371304358927 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 1251177913392270554499025403186270296465849920678776491210569717218336641719492175740441955871653786252373467256626771975834169020161858475772467322710933675558793458396955571934270531229531277703011605198753907677884188141892517193199142105080647993289746551484883823033419 false (.node 533372691621900761439487391701198136002364627618432192629485981104511834595338195803862613728368505390053763710749262001848215579370149258565279534596491232287369064730409995313 false (.node 958119314001202048929583207262250462938310035635075908061461236523751297604432321109868198498167928993593628541091076017733898007219783787586651707297618553877843898961334224384794280236278660813391594978404572169396452873489733917092330402609804357 false (.node 447133992015303066221269309626717412684805755993720851056422804214693925316809630064259241014594042199273472176869135053338496250878870949761796371160012296386197314594673969262689709759947974006540554368891055431874774075838762929501559791365288962273024391692804840096824244125390002409474223166576077890911025711382223970045270389839221318577383376780625816388789129319829591279260869042853956562621730785193951190119796315277597032931183076138237679035041826769793581913638406264436403240516980003937113326073950925215721912058671486847279301909548098791941752320792167098970746108612597620990980788868343814138996135722574153239070921473303492570842570464898362314255356147791320927620436996163706621686298656837998189102250908276533331922169027309821837639875310142289797795698802118849924448178822459293928961064201761517783417341435031030617359523827002668500862958569083715693624205490790547659196821064768415453719045872802961594460564185022024884180896928158578879468208341784677071328194344135457975754196560907548 true .nil (.node 35074387874819 true .nil .nil)) (.node 5928303618 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 16892799884291 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 3056962995723800296784679236703798453263871026888524232064890161634805084070658718509072106148654706076097274918293906601600562926935389215215959992312204126702533411933975064870566163262032507739797417016 false (.node 20792880479041373819028957583638283561133480733186661408582315783517148494949726194287279388536958621340013922632736 false (.node 951784753959884554507570126003127963655020017986578362268523167227586353739065563527871345642102210756082558731540092012208485105541604428840152857943927638768028392613480649798259620978266265923351899817547562669035590935624025883054358060936733765 false (.node 484321795654272403313393876278540537769195725046091216927574799914675169403721699801569080221070452367764407112086769746994881316935193762774029893860646776905311061700356557002513811494761420740032541244739969950952342051913013086742443077404048487801802269821926095888412574589201605928781530690995427752981411813393363042719444814941 true .nil (.node 2200577 true (.node 17213426691 true .nil .nil) .nil)) (.node 5248601090 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 3662695426 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 162298900584238812321398311205897 true (.node 4836884158379996202677255 true (.node 162298900584238812321845105273865 true .nil .nil) .nil) .nil) .nil)) .nil) .nil)) (.node 177161577250618661752462496803344374194543445869490628095391931826208738179486013638957744370658548780927817487349068515751625352313754626353696304176177425040585624220070662295698672628619722177322385826765147117248110259558825331339799686408032922270847903212930022976493501797215323699626845462665159245453778190796716475599149293554781 false (.node 41936691600231796259669936411271958077667311996995832694418531570423567866096288897438736802380838023817859298468435312679786277842430762088455102845483664066186146481687979926267750200648088579539033911720323858265636772743101841086456977809427579417584565572121798546629935442165595391865279672544694051487795343372350962933052002106652983929583325819101541136679415064489870578794 false (.node 251833448659907462949217704751728068736051987652537236910411443295722522681481489048750542441379150880357277818419894622773758907149149068205159410273670463353624819102562195744100729725739831361984514246395438943673074577857079119517179397766166540862345336064394873027634417908515563760173520022989914502943002675213397666823227580936531822004072051131683383714687150841630229391299397798270071475153082609938955039468661 true .nil (.node 33321546140675 true .nil .nil)) (.node 19401723698179 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 120057142127287682288350810460375585917628150481593399338075864208136603926778104234906658709544956765603296042238300069348814701361805105098928002031242148989823494933268050454463220233694136612344159658312170406077757087947058035982479175002399348454430254703795397317415918251278939654358109811666049439439472362714893433727956965062275680773790146428500212649308456192478050959534477755688414931123288788137582600463727704977351402687420719631741384003824767 false (.node 4521497327901569878434796336645218831265582511662645686380663394381599013804303605307257056304593939544822615221330715791276180001000485202288568105544955148614423139127463442522554738070006033637420694897536430474746999704475317099464614724250819734769933452911403439179 true (.node 17213426691 true .nil .nil) (.node 23732426851331 true (.node 17213426691 true .nil .nil) .nil)) (.node 443559999080644073216276116097709683488856868338720022102384488484903739081226200054034087837677513576958118371722234177733110033518754215965547610860798855461416364017620720438241522544928328554174621539065648408711641329313818310199561548850286066422620033285425194715881123169137787206804037567641505424917145916366401925114451081238461550980222851723968426457246986324238885026635716681154609236738963735665 false (.node 5090607803420105445020084745727014361443341874007412894414104729729938272539019544119598913608101311786521230863440330741078083267774687772839229275706462117776116293329441090618149578961494570680057351803191652994145623871320793203379448101361235509719414831106018584812189743410204780787904403775858063673957341801655010630516142397841722767293134331126807241839298953946110523894458255245438337732075374554658423258606112613864820876595239687417097227028683279489 true .nil (.node 27753598694403 true (.node 17213426691 true .nil .nil) .nil)) (.node 41773838251595997466541260749219389171628291774944589726866758264085104312447616407614876416674677237713591214771730234789283074122512823261854827968817607372201359943397578774045326455818751197519598617455991648970755437551326876263111250810191919177210215246592506658525600952797724635524261490781676233138622873535411345970173747495651875402647291482833763629967372371961917600829876723920502629406235211913828666768655019486598255011416623821985185667474261464938423522283965405883124886504919802447052390177771953893747998859079241568538020598321729483001678358693341025530818013606682870310005547116886332343594192641113116492975 false (.node 137455377591737754246628141876723226594568553613136492964371488073176790464801434749719232762914031334613339864394084815502515917063626901350408453073595365610544948304999497986674213274057187576360773118860867237895814186818975033690863430917119360591868505130138840777416686403608967918694734069803896549648990909675532271756184438055437592444656737 true .nil (.node 33802741912579 true .nil .nil)) (.node 43679593589978776828897246689128847388420768068401150711182113735240666027365668735703128162095436655039957357571405075572325461123571987202490615451480600803138707053817050150780234594429677268984385868862999865129728749418229147298440504522058855841247847331005465862997055827021 false (.node 63391635009076978539172515142227294126798461184872760261232614301695309490556046359 false (.node 7766995964033236497446393037011765444232124236947271000534492822088113204123059521926304053426164389426688062645134860635584099724007448379245650179190333868594560046 true .nil (.node 10652470274 true .nil .nil)) (.node 30503149745155 true (.node 17213426691 true .nil .nil) .nil)) (.node 1121339157551671733838786367262132855671653231520613238600168342790729408603279302195820078522024171608601479367188975342427745480530968532983984217801607575378291381611687524750614722736135572456407717319108862317299262919471986528805718748106587333655744818011033027665336767563379458578784330134336384813992515545894568498490019699986669025262436568410480685021427340741154182951042414973246232927467604690459878428986303420713766369637828038637925175084191756371593503148087444613 false (.node 4598702639193260911153034542951945718144694740910898191 true .nil (.node 19056809630868293225092481564824419181579 true (.node 4836884158379996202677255 true (.node 194548402498834978737072177349270156371150291763037744086726302877742889218852258338201822228396996013007532438291135180545806414045911264960673873122554338814149596529388304971181899658718458428163370446527919529787210014724734244619664282640292615336780900067354760885835571485103336625292861293794209448856890445743691564964078290299796159042274363348695263110197977670019755312738223050684795025117894677768654991612145136874791184188267721064025760929979547852782170787874254760118469075359673730172014860405290406204124134051171614107953114148297706027496662651211780727248033 true .nil .nil) .nil) .nil)) (.node 18645985104832364901959175589484948058498592425046047194004176993892929568531164979677655615712070104134298309144478709770126099300281794975769653118499736513677610116224785691666459684057838521640786134229651850483718062834483320984819138204165766452090472560908822107666658502063734301782046660631733456381537736648175251643387515919417293084407576388989833265189303880339838496613415969575053515572959901157784404909549067605619971931112759234720465695355367137101959686405711203457043590755641175027620763719199247856253928987169694598498278269021849945308459653861755776315144320767447313572 true (.node 4836884158379996202677255 true .nil .nil) .nil)))))))))))

def atlas40Trie : Fin 16 → WordTrie
  | ⟨0, _⟩ => atlas40Trie_0
  | ⟨1, _⟩ => atlas40Trie_1
  | ⟨2, _⟩ => atlas40Trie_2
  | ⟨3, _⟩ => atlas40Trie_3
  | ⟨4, _⟩ => atlas40Trie_4
  | ⟨5, _⟩ => atlas40Trie_5
  | ⟨6, _⟩ => atlas40Trie_6
  | ⟨7, _⟩ => atlas40Trie_7
  | ⟨8, _⟩ => atlas40Trie_8
  | ⟨9, _⟩ => atlas40Trie_9
  | ⟨10, _⟩ => atlas40Trie_10
  | ⟨11, _⟩ => atlas40Trie_11
  | ⟨12, _⟩ => atlas40Trie_12
  | ⟨13, _⟩ => atlas40Trie_13
  | ⟨14, _⟩ => atlas40Trie_14
  | ⟨15, _⟩ => atlas40Trie_15
  | ⟨_ + 16, h⟩ => False.elim (by omega)

def W_Atlas40 (w : Word) : Prop := ∃ (c : Fin 16) (ns : List Nat), TrieMem ns (atlas40Trie c) ∧ w = decWord ns
def B_Atlas40 (w : Word) : Prop := ∃ (c : Fin 16) (ns : List Nat), TrieMem ns (atlas40Trie c) ∧ w = invWord (decWord ns)

theorem Atlas40_inv_iff (w : Word) : B_Atlas40 w ↔ W_Atlas40 (invWord w) := by
  constructor
  · rintro ⟨c, ns, hm, rfl⟩; rw [invWord_invWord]; exact ⟨c, ns, hm, rfl⟩
  · rintro ⟨c, ns, hm, hw⟩; exact ⟨c, ns, hm, by rw [← hw, invWord_invWord]⟩

def atlas40ObsU : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 116, .neg 86, .neg 96, .pos 1, .pos 86, .neg 95, .neg 128, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 154, .neg 86, .neg 96, .neg 106, .neg 118, .neg 131, .neg 140, .pos 1, .pos 131, .pos 118, .pos 106, .pos 96, .pos 86, .neg 139, .neg 162, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 139, .neg 86, .neg 96, .neg 106, .neg 118, .neg 131, .pos 1, .pos 118, .pos 106, .pos 96, .pos 86, .neg 130, .neg 146, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 130, .neg 86, .neg 96, .neg 106, .neg 118, .pos 1, .pos 106, .pos 96, .pos 86, .neg 117, .neg 138, .pos 1, .pos 117, .neg 86, .neg 96, .neg 106, .pos 1, .pos 96, .pos 86, .neg 116, .neg 129, .neg 326, .neg 384, .neg 460, .neg 550, .neg 1, .pos 7, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 116, .neg 86, .neg 96, .pos 1, .pos 86, .neg 95, .neg 128, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas40ObsV : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 16, .neg 25, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨1, _⟩ => [.pos 1159, .pos 967, .pos 808, .pos 673, .pos 128, .pos 95, .neg 86, .neg 1, .pos 96, .pos 86, .neg 116, .neg 1, .pos 129, .pos 116, .neg 86, .neg 96, .neg 1, .pos 106, .pos 96, .pos 86, .neg 117, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 138, .pos 117, .neg 86, .neg 96, .neg 106, .neg 1, .pos 118, .pos 106, .pos 96, .pos 86, .neg 130, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 146, .pos 130, .neg 86, .neg 96, .neg 106, .neg 118, .neg 1, .pos 131, .pos 118, .pos 106, .pos 96, .pos 86, .neg 139, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 162, .pos 139, .neg 86, .neg 96, .neg 106, .neg 118, .neg 131, .neg 1, .pos 140, .pos 131, .pos 118, .pos 106, .pos 96, .pos 86, .neg 154, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 163, .pos 154, .neg 155, .neg 564]
  | ⟨2, _⟩ => [.pos 174, .pos 165, .pos 159, .pos 152, .pos 128, .pos 95, .neg 86, .neg 1, .pos 96, .pos 86, .neg 116, .neg 1, .pos 129, .pos 116, .neg 86, .neg 96, .neg 1, .pos 106, .pos 96, .pos 86, .neg 117, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas40ObsM1 : Word := [.pos 1]
def atlas40ObsM2 : Word := [.pos 95]
def atlas40ObsM3 : Word := [.neg 86]
def atlas40ObsPre : Word := [.pos 3, .neg 5]
def atlas40ObsTail : Word := [.neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
def atlas40ObsP1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 130, .neg 86, .neg 96, .neg 106, .neg 118, .pos 1, .pos 106, .pos 96, .pos 86, .neg 117, .neg 138, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 86, .neg 95, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 128, .pos 95, .neg 86, .neg 1, .pos 96, .pos 86, .neg 116, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 129, .pos 116, .neg 86, .neg 96, .neg 1, .pos 106, .pos 96, .pos 86, .neg 117, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas40ObsQ1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 16, .neg 25, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨1, _⟩ => [.pos 569, .pos 475, .pos 399, .pos 339, .pos 138, .pos 117, .neg 86, .neg 96, .neg 106, .neg 1, .pos 118, .pos 106, .pos 96, .pos 86, .neg 130, .neg 1, .pos 146, .pos 130, .neg 86, .neg 96, .neg 106, .neg 118, .neg 1, .pos 131, .pos 118, .pos 106, .pos 96, .pos 86, .neg 139, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 162, .pos 139, .neg 86, .neg 96, .neg 106, .neg 118, .neg 131, .neg 1, .pos 140, .pos 131, .pos 118, .pos 106, .pos 96, .pos 86, .neg 154, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 163, .pos 154, .neg 155, .neg 286]
  | ⟨2, _⟩ => [.pos 211, .pos 191, .pos 177, .pos 167, .pos 138, .pos 117, .neg 86, .neg 96, .neg 106, .neg 1, .pos 118, .pos 106, .pos 96, .pos 86, .neg 130, .neg 1, .pos 146, .pos 130, .neg 86, .neg 96, .neg 106, .neg 118, .neg 1, .pos 131, .pos 118, .pos 106, .pos 96, .pos 86, .neg 139, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas40ObsP2 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 128]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 117, .neg 86, .neg 96, .neg 106, .pos 1, .pos 96, .pos 86, .neg 116, .neg 129, .pos 1, .pos 116, .neg 86, .neg 96, .pos 1, .pos 86, .neg 95, .neg 128, .neg 152, .pos 1, .pos 128]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 86, .neg 95, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 128]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas40ObsQ2 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 86, .neg 1, .pos 96, .pos 86, .neg 116, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 129, .pos 116, .neg 86, .neg 96, .neg 1, .pos 106, .pos 96, .pos 86, .neg 117, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 138, .pos 117, .neg 86, .neg 96, .neg 106, .neg 1, .pos 118, .pos 106, .pos 96, .pos 86, .neg 130, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 146, .pos 130, .neg 86, .neg 96, .neg 106, .neg 118, .neg 1, .pos 131, .pos 118, .pos 106, .pos 96, .pos 86, .neg 139, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 162, .pos 139, .neg 86, .neg 96, .neg 106, .neg 118, .neg 131, .neg 1, .pos 140, .pos 131, .pos 118, .pos 106, .pos 96, .pos 86, .neg 154, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 163, .pos 154, .neg 155, .neg 672]
  | ⟨1, _⟩ => [.neg 86, .neg 1, .pos 96, .pos 86, .neg 116, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.neg 86, .neg 1, .pos 96, .pos 86, .neg 116, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 550, .pos 460, .pos 384, .pos 326, .pos 129, .pos 116, .neg 86, .neg 96, .neg 1, .pos 106, .pos 96, .pos 86, .neg 117, .neg 1, .pos 138, .pos 117, .neg 86, .neg 96, .neg 106, .neg 1, .pos 118, .pos 106, .pos 96, .pos 86, .neg 130, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 146, .pos 130, .neg 86, .neg 96, .neg 106, .neg 118, .neg 1, .pos 131, .pos 118, .pos 106, .pos 96, .pos 86, .neg 139, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 162, .pos 139, .neg 86, .neg 96, .neg 106, .neg 118, .neg 131, .neg 1, .pos 140, .pos 131, .pos 118, .pos 106, .pos 96, .pos 86, .neg 154, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas40ObsP3 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 128, .pos 95]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 117, .neg 86, .neg 96, .neg 106, .pos 1, .pos 96, .pos 86, .neg 116, .neg 129, .pos 1, .pos 116, .neg 86, .neg 96, .pos 1, .pos 86, .neg 95, .neg 128, .neg 152, .pos 1, .pos 128, .pos 95]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 86, .neg 95, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 128, .pos 95]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas40ObsQ3 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 1, .pos 96, .pos 86, .neg 116, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 129, .pos 116, .neg 86, .neg 96, .neg 1, .pos 106, .pos 96, .pos 86, .neg 117, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 138, .pos 117, .neg 86, .neg 96, .neg 106, .neg 1, .pos 118, .pos 106, .pos 96, .pos 86, .neg 130, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 146, .pos 130, .neg 86, .neg 96, .neg 106, .neg 118, .neg 1, .pos 131, .pos 118, .pos 106, .pos 96, .pos 86, .neg 139, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 162, .pos 139, .neg 86, .neg 96, .neg 106, .neg 118, .neg 131, .neg 1, .pos 140, .pos 131, .pos 118, .pos 106, .pos 96, .pos 86, .neg 154, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 163, .pos 154, .neg 155, .neg 672]
  | ⟨1, _⟩ => [.neg 1, .pos 96, .pos 86, .neg 116, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.neg 1, .pos 96, .pos 86, .neg 116, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 274, .pos 237, .pos 210, .pos 190, .pos 129, .pos 116, .neg 86, .neg 96, .neg 1, .pos 106, .pos 96, .pos 86, .neg 117, .neg 1, .pos 138, .pos 117, .neg 86, .neg 96, .neg 106, .neg 1, .pos 118, .pos 106, .pos 96, .pos 86, .neg 130, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 146, .pos 130, .neg 86, .neg 96, .neg 106, .neg 118, .neg 1, .pos 131, .pos 118, .pos 106, .pos 96, .pos 86, .neg 139, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private theorem atlas40Trie_0_ok : checkTrieNfa4 m4_1 atlas40Signed atlas40Trie_0 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas40Trie_1_ok : checkTrieNfa4 m4_1 atlas40Signed atlas40Trie_1 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas40Trie_2_ok : checkTrieNfa4 m4_1 atlas40Signed atlas40Trie_2 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas40Trie_3_ok : checkTrieNfa4 m4_1 atlas40Signed atlas40Trie_3 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas40Trie_4_ok : checkTrieNfa4 m4_1 atlas40Signed atlas40Trie_4 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas40Trie_5_ok : checkTrieNfa4 m4_1 atlas40Signed atlas40Trie_5 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas40Trie_6_ok : checkTrieNfa4 m4_1 atlas40Signed atlas40Trie_6 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas40Trie_7_ok : checkTrieNfa4 m4_1 atlas40Signed atlas40Trie_7 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas40Trie_8_ok : checkTrieNfa4 m4_1 atlas40Signed atlas40Trie_8 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas40Trie_9_ok : checkTrieNfa4 m4_1 atlas40Signed atlas40Trie_9 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas40Trie_10_ok : checkTrieNfa4 m4_1 atlas40Signed atlas40Trie_10 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas40Trie_11_ok : checkTrieNfa4 m4_1 atlas40Signed atlas40Trie_11 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas40Trie_12_ok : checkTrieNfa4 m4_1 atlas40Signed atlas40Trie_12 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas40Trie_13_ok : checkTrieNfa4 m4_1 atlas40Signed atlas40Trie_13 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas40Trie_14_ok : checkTrieNfa4 m4_1 atlas40Signed atlas40Trie_14 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas40Trie_15_ok : checkTrieNfa4 m4_1 atlas40Signed atlas40Trie_15 true [0] m4_1 false [] = true := Eq.refl true

private theorem atlas40Trie_all_ok : ∀ c : Fin 16, checkTrieNfa4 m4_1 atlas40Signed (atlas40Trie c) true [0] m4_1 false [] = true
  | ⟨n, hn⟩ => by
    match n, hn with
    | 0, _ => exact atlas40Trie_0_ok
    | 1, _ => exact atlas40Trie_1_ok
    | 2, _ => exact atlas40Trie_2_ok
    | 3, _ => exact atlas40Trie_3_ok
    | 4, _ => exact atlas40Trie_4_ok
    | 5, _ => exact atlas40Trie_5_ok
    | 6, _ => exact atlas40Trie_6_ok
    | 7, _ => exact atlas40Trie_7_ok
    | 8, _ => exact atlas40Trie_8_ok
    | 9, _ => exact atlas40Trie_9_ok
    | 10, _ => exact atlas40Trie_10_ok
    | 11, _ => exact atlas40Trie_11_ok
    | 12, _ => exact atlas40Trie_12_ok
    | 13, _ => exact atlas40Trie_13_ok
    | 14, _ => exact atlas40Trie_14_ok
    | 15, _ => exact atlas40Trie_15_ok
    | _ + 16, h => exact False.elim (by omega)

private theorem atlas40_obs_diag : ∀ i : Fin 3, W_Atlas40 (atlas40ObsU i ++ atlas40ObsV i)
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨5, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas40_obs_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas40 (atlas40ObsU i ++ atlas40ObsV j) :=
  fin3_lt_cases
    ⟨⟨15, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))), by rfl⟩

private theorem atlas40_obs_ann : ∀ i : Fin 3, B_Atlas40 (atlas40ObsU i ++ ((List.replicate (4 + 1) atlas40ObsM1 ++ [atlas40ObsM2, atlas40ObsM3]).flatten ++ atlas40ObsTail))
  | ⟨0, _⟩ => ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas40_obs_pre : W_Atlas40 (atlas40ObsPre ++ atlas40ObsTail) :=
  ⟨⟨9, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))), by rfl⟩

private theorem atlas40_obs_p1_diag : ∀ i : Fin 3, W_Atlas40 ((atlas40ObsP1 i ++ atlas40ObsM1) ++ atlas40ObsQ1 i)
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas40_obs_p1_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas40 ((atlas40ObsP1 i ++ atlas40ObsM1) ++ atlas40ObsQ1 j) :=
  fin3_lt_cases
    ⟨⟨15, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))), by rfl⟩
    ⟨⟨5, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
    ⟨⟨5, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))), by rfl⟩

private theorem atlas40_obs_p2_diag : ∀ i : Fin 3, W_Atlas40 ((atlas40ObsP2 i ++ atlas40ObsM2) ++ atlas40ObsQ2 i)
  | ⟨0, _⟩ => ⟨⟨13, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas40_obs_p2_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas40 ((atlas40ObsP2 i ++ atlas40ObsM2) ++ atlas40ObsQ2 j) :=
  fin3_lt_cases
    ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
    ⟨⟨5, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))))), by rfl⟩
    ⟨⟨5, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))))))))))), by rfl⟩

private theorem atlas40_obs_p3_diag : ∀ i : Fin 3, W_Atlas40 ((atlas40ObsP3 i ++ atlas40ObsM3) ++ atlas40ObsQ3 i)
  | ⟨0, _⟩ => ⟨⟨13, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas40_obs_p3_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas40 ((atlas40ObsP3 i ++ atlas40ObsM3) ++ atlas40ObsQ3 j) :=
  fin3_lt_cases
    ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
    ⟨⟨4, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))), by rfl⟩
    ⟨⟨4, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))))))))), by rfl⟩
end

/-- Concrete `EmThreeFactorObsSchema 4` (`1^5`, 3-way coupled active `e4`) instantiation on `Cpl_3way_R5L7R2_zc6e4(9876)`! -/
def atlas40ObsE4Schema : EmThreeFactorObsSchema 4 W_Atlas40 B_Atlas40 where
  u := atlas40ObsU; v := atlas40ObsV; hdiag := atlas40_obs_diag; hupper := atlas40_obs_upper
  m1 := atlas40ObsM1; m2 := atlas40ObsM2; m3 := atlas40ObsM3; pre := atlas40ObsPre; tail := atlas40ObsTail
  hann := atlas40_obs_ann; hpre := atlas40_obs_pre
  p1 := atlas40ObsP1; q1 := atlas40ObsQ1; hdiag1 := atlas40_obs_p1_diag; hupper1 := atlas40_obs_p1_upper
  p2 := atlas40ObsP2; q2 := atlas40ObsQ2; hdiag2 := atlas40_obs_p2_diag; hupper2 := atlas40_obs_p2_upper
  p3 := atlas40ObsP3; q3 := atlas40ObsQ3; hdiag3 := atlas40_obs_p3_diag; hupper3 := atlas40_obs_p3_upper

theorem atlas40NFA4_certifies : NFAPromiseCertifies atlas40NFA4 W_Atlas40 B_Atlas40 := by
  constructor
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_1 atlas40Signed rfl (atlas40Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact (evalNfa4Nat_iff m4_1 atlas40Nfa4OpNat ns hpd.1).mp hc.2.1
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_1 atlas40Signed rfl (atlas40Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    intro hacc
    rw [← decWord_invWordNat hpd.1] at hacc
    have ht := (evalNfa4Nat_iff m4_1 (signedOpAt atlas40Signed) (invWordNat ns) (invWordNat_ge_one hpd.1)).mpr hacc
    rw [hc.2.2] at ht; cases ht

/-- Concrete `ActiveEmSideBSchema 4` instantiation for `Cpl_3way_R5L7R2_zc6e4(9876)`! -/
def atlas40SideBSchema : ActiveEmSideBSchema 4 W_Atlas40 B_Atlas40 where
  obs := atlas40ObsE4Schema
  A4 := atlas40NFA4Dec
  hA4 := atlas40NFA4_certifies

/-- `[机证]` 40TH ATLAS FAMILY `Cpl_3way_R5L7R2_zc6e4(9876)` (`52`c / `60` AST, `4,096` UNFILTERED WORDS):
    Direct instantiation of `theorem_general_em_3factor_obs_forces_rK_ge_4_every_field` at `m = 4` (`1^5`)
    proves `4 <= r_K` over EVERY `[FieldK K]` (char 0 AND every finite characteristic), 100% constructively! -/
theorem theorem_Atlas40_Cpl3wayR5L7R2Zc6E4_rK_ge_4_every_field (K : Type) [FieldK K] :
    utCpl3wayR5L7R2Zc6E4.isClosed 0 = true ∧
    utCpl3wayR5L7R2Zc6E4.astSize = 60 ∧
    (∀ w, B_Atlas40 w ↔ W_Atlas40 (invWord w)) ∧
    (∀ w, W_Atlas40 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas40 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas40 B_Atlas40) := by
  refine ⟨utCpl3wayR5L7R2Zc6E4_isClosed, utCpl3wayR5L7R2Zc6E4_astSize, Atlas40_inv_iff, ?_, ?_,
    theorem_general_em_3factor_obs_forces_rK_ge_4_every_field K 4 W_Atlas40 B_Atlas40 atlas40ObsE4Schema⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_1 atlas40Signed rfl (atlas40Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_1 atlas40Signed rfl (atlas40Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩

/-- `[机证]` 40TH ATLAS FAMILY CROWN JEWEL (`Cpl_3way_R5L7R2_zc6e4(9876)`, `52`c / `60` AST, `4,096` UNFILTERED WORDS):
    Direct instantiation of `theorem_universal_dormant_vs_active_em_dichotomy` at `m = 4` proves
    EXACT Side-B `4 = r_K = r_+ = r_NFA` over EVERY `[OrderedFieldK K]` (pushing cumulative Atlas
    to `40 / 40` and `72,180 > 70,000` unfiltered words!), 100% constructively! -/
theorem theorem_Atlas40_Cpl3wayR5L7R2Zc6E4_exact_rK_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utCpl3wayR5L7R2Zc6E4.isClosed 0 = true ∧
    utCpl3wayR5L7R2Zc6E4.astSize = 60 ∧
    (∀ w, B_Atlas40 w ↔ W_Atlas40 (invWord w)) ∧
    (∀ w, W_Atlas40 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas40 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas40 B_Atlas40) ∧
    SignedPromiseCertifies (decNfaToNonNeg K atlas40NFA4Dec).rep W_Atlas40 B_Atlas40 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_Atlas40 B_Atlas40) ∧
    NonNegPromiseCertifies (decNfaToNonNeg K atlas40NFA4Dec) W_Atlas40 B_Atlas40 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_Atlas40 B_Atlas40) ∧
    NFAPromiseCertifies atlas40NFA4 W_Atlas40 B_Atlas40 := by
  have hbase := theorem_Atlas40_Cpl3wayR5L7R2Zc6E4_rK_ge_4_every_field K
  have hdich := (theorem_universal_dormant_vs_active_em_dichotomy K).2 4 W_Atlas40 B_Atlas40 atlas40SideBSchema
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1,
    hdich.1, hdich.2.1, hdich.2.2.1, hdich.2.2.2.1, hdich.2.2.2.2.1, hdich.2.2.2.2.2⟩

end Track72C1Atlas40SideB
