/-!
# Sprint 67E2 Pillar 2 (28/28 Global Unfiltered Atlas Milestone — `41,186 > 40,000` Unfiltered Words!):
#   `ZeroC_k6_d7_e4(6734)` (`38`c / `46` AST, `2,936` Unfiltered Words)
#   First Standalone Active-`e4` `1^5` Side-B Closure `omega = 3 < 4 = r_K = r_+ = r_NFA` — Pure-Kernel Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  clean standard Lean foundations.
* **28TH ATLAS FAMILY (`ZeroC_k6_d7_e4(6734)`) — CROSSES `28 / 28` & `40,000+` UNFILTERED WORDS (`41,186` TOTAL!)**:
  `utZeroCK6D7E4 = (D_L(7) zc6_e4)` (`38`c / `46` AST, zero Church numerals, `K_4`-free `omega = 3`!)
  instantiates `ActiveEmSideBSchema 4` (`m = 4`, `mid = [1, 1, 1, 1, 1, 38, -33]`,
  `1,468` pos + `1,468` neg = `2,936` unfiltered words, verified via pure-kernel `3.13x`-compressed
  Radix Prefix Trie `WordTrie` + zero-check signed-pair `T2048` NFA4 table!) and proves:
  1. `theorem_Atlas28_ZeroCK6D7E4_rK_ge_4_every_field`: `4 <= r_K` over EVERY `[FieldK K]`;
  2. `theorem_Atlas28_ZeroCK6D7E4_exact_rK_rplus_rNFA_4`: exact Side-B `4 = r_K = r_+ = r_NFA` over EVERY `[OrderedFieldK K]`!
-/

namespace Track67E2Atlas28SideB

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

/-- Abstract schema for ANY Side-A dormant-`e_m` onset promise language `(W, B)`:
    a non-3-colorable conflict graph + a `3 x 3` triangular block + an exact dim-3 `M_3(Z)`
    integer-matrix representation + a certifying `PromiseSafeNFA 4`. -/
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
  A4 : PromiseSafeNFA 4
  hA4 : NFAPromiseCertifies A4 W B

/-- Abstract schema for ANY Side-B active-`e_m` (`1^(m+1)`) promise language `(W, B)`:
    an `EmThreeFactorObsSchema m W B` + a certifying `PromiseSafeNFA 4`. -/
structure ActiveEmSideBSchema (m : Nat) (W B : Word → Prop) where
  obs : EmThreeFactorObsSchema m W B
  A4 : PromiseSafeNFA 4
  hA4 : NFAPromiseCertifies A4 W B

/-- `[机证]` PILLAR 3 CROWN META-THEOREM — UNIVERSAL DORMANT-VS-ACTIVE `e_m` DICHOTOMY:
    Over EVERY `[OrderedFieldK K]`:
    1. **Side A (Dormant `e_m` Invariance)**: ANY `(W, B)` satisfying `DormantSideASchema W B`
       satisfies exact separation `r_K = 3 < 4 = r_+ = r_NFA` (invariant to dormant syntactic `e_m` subterms!).
    2. **Side B (Active `e_m` Rank-4 Collapse)**: For EVERY `m : Nat`, ANY `(W, B)` satisfying
       `ActiveEmSideBSchema m W B` satisfies exact collapse `4 = r_K = r_+ = r_NFA` (with `4 <= r_K`
       holding over EVERY finite-characteristic `[FieldK K]` as well!). -/
theorem theorem_universal_dormant_vs_active_em_dichotomy (K : Type) [OrderedFieldK K] :
    (∀ (W B : Word → Prop) (DA : DormantSideASchema W B),
      (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
      SignedPromiseCertifies (intMat3Rep K DA.opM) W B ∧
      (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
      NonNegPromiseCertifies (nfaToNonNeg K DA.A4) W B ∧
      (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B) ∧
      NFAPromiseCertifies DA.A4 W B) ∧
    (∀ (m : Nat) (W B : Word → Prop) (AB : ActiveEmSideBSchema m W B),
      (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
      SignedPromiseCertifies (nfaToNonNeg K AB.A4).rep W B ∧
      (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
      NonNegPromiseCertifies (nfaToNonNeg K AB.A4) W B ∧
      (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B) ∧
      NFAPromiseCertifies AB.A4 W B) := by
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
      rcases theorem_nonneg_promise_ge_chromatic K nn W B DA.uG DA.vG DA.Edge hcert DA.hdiagG DA.hedgeG with ⟨c, hc⟩
      exact DA.hnot3 (fun i => ⟨(c i).val, by have := (c i).isLt; omega⟩)
        (fun i j hij heq => hc i j hij (Fin.ext (by simpa using congrArg Fin.val heq)))
    have hnfa4 : ∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B :=
      fun r hr A hA => hnn4 r hr (nfaToNonNeg K A) (theorem_nfa_compiles_to_nonneg K A W B hA)
    exact ⟨hrk3, hrep3, hnn4, theorem_nfa_compiles_to_nonneg K DA.A4 W B DA.hA4, hnfa4, DA.hA4⟩
  · intro m W B AB
    have hall := theorem_general_em_3factor_obs_forces_all_ranks_ge_4 K m W B AB.obs
    have hnn := theorem_nfa_compiles_to_nonneg K AB.A4 W B AB.hA4
    exact ⟨hall.1, hnn, hall.2.1, hnn, hall.2.2, AB.hA4⟩


-- ============================================================================

-- ============================================================================

-- ============================================================================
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
  | zero => omega
  | succ k' =>
      constructor
      · dsimp only [signedOpAt]; rw [he]
      · have hnz : Nat.beq (k' + 1) 0 = false := rfl
        have hinv : invNat (k' + 1) = k' := by
          unfold invNat; rw [hnz, he]; change (k' + 1) - 1 = k'; omega
        rw [hinv]
        cases k' with
        | zero => omega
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
  | zero => omega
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

/-- Fused forward pass sharing ONE `Nat.div/mod 2` between stack step & signed-pair NFA4 lookup! -/
def fwdSignedKilled (fS : Nat → Nfa4SignedOp) :
    List Nat → Bool → Stack → Mask4 → (Bool × Stack × Mask4)
  | [], ok, stk, m4 => (ok, stk, m4)
  | 0 :: rest, _, stk, m4 => fwdSignedKilled fS rest false (fastAtomPos 0 stk) m4
  | 1 :: rest, ok, stk, m4 => fwdSignedKilled fS rest ok (fastAtomNeg1 stk) m4
  | 2 :: rest, ok, stk, m4 => fwdSignedKilled fS rest ok (fastAtomPos1 stk) m4
  | (n + 3) :: rest, ok, stk, m4 =>
      withStrictNat (Nat.div (n + 3) 2) fun q =>
      match Nat.beq (Nat.mod (n + 3) 2) 0 with
      | true => fwdSignedKilled fS rest ok (fastAtomPos q stk) (stepMask4 (fS q).posOp m4)
      | false =>
          withStrictNat (Nat.add q 1) fun a =>
            fwdSignedKilled fS rest ok (fastAtomNeg a stk) (stepMask4 (fS a).negOp m4)

def fwdSignedUnkilled (fS : Nat → Nfa4SignedOp) :
    List Nat → Bool → Stack → Mask4 → List Nfa4Op → (Bool × Stack × Mask4 × Bool × List Nfa4Op)
  | [], ok, stk, m4, ops => (ok, stk, m4, false, ops)
  | 0 :: rest, _, stk, m4, ops => fwdSignedUnkilled fS rest false (fastAtomPos 0 stk) m4 ops
  | 1 :: rest, ok, stk, m4, ops => fwdSignedUnkilled fS rest ok (fastAtomNeg1 stk) m4 ops
  | 2 :: rest, ok, stk, m4, ops => fwdSignedUnkilled fS rest ok (fastAtomPos1 stk) m4 ops
  | (n + 3) :: rest, ok, stk, m4, ops =>
      withStrictNat (Nat.div (n + 3) 2) fun q =>
      match Nat.beq (Nat.mod (n + 3) 2) 0 with
      | true =>
          let stk' := fastAtomPos q stk
          match fS q with
          | ⟨opN, .zero⟩ =>
              let (ok2, stk2, m42) := fwdSignedKilled fS rest ok stk' (stepMask4 opN m4)
              (ok2, stk2, m42, true, [])
          | ⟨opN, .id⟩ => fwdSignedUnkilled fS rest ok stk' (stepMask4 opN m4) ops
          | ⟨opN, invN⟩ => fwdSignedUnkilled fS rest ok stk' (stepMask4 opN m4) (invN :: ops)
      | false =>
          withStrictNat (Nat.add q 1) fun a =>
          let stk' := fastAtomNeg a stk
          match fS a with
          | ⟨.zero, opN⟩ =>
              let (ok2, stk2, m42) := fwdSignedKilled fS rest ok stk' (stepMask4 opN m4)
              (ok2, stk2, m42, true, [])
          | ⟨.id, opN⟩ => fwdSignedUnkilled fS rest ok stk' (stepMask4 opN m4) ops
          | ⟨invN, opN⟩ => fwdSignedUnkilled fS rest ok stk' (stepMask4 opN m4) (invN :: ops)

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
      dsimp only [fwdSignedKilled]
      have ih := fwdSignedKilled_spec fS h1 rest false (fastAtomPos 0 stk) m4
      refine ⟨?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 0 = false from rfl]
      · rw [ih.2.1, fastAtomPos_eq]; rfl
      · rw [ih.2.2, evalNfa4AuxNat_cons]; rfl
  | 1 :: rest, ok, stk, m4 => by
      dsimp only [fwdSignedKilled]
      have ih := fwdSignedKilled_spec fS h1 rest ok (fastAtomNeg1 stk) m4
      refine ⟨?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 1 = true from rfl]
      · rw [ih.2.1, fastAtomNeg1_eq, fastAtomNeg_eq]; rfl
      · rw [ih.2.2, evalNfa4AuxNat_cons]; dsimp only [signedOpAt]; rw [h1]; rfl
  | 2 :: rest, ok, stk, m4 => by
      dsimp only [fwdSignedKilled]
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
          dsimp only
          have hs := signedOpAt_even fS (k := n + 3) (by omega) hp
          have ih := fwdSignedKilled_spec fS h1 rest ok (fastAtomPos (Nat.div (n + 3) 2) stk) (stepMask4 (fS (Nat.div (n + 3) 2)).posOp m4)
          refine ⟨?_, ?_, ?_⟩
          · rw [ih.1]; simp [List.all, hb]
          · rw [ih.2.1, fastAtomPos_eq]; unfold decWord; rw [List.map_cons, evalWord]; unfold decLetter; rw [hp]; rfl
          · rw [ih.2.2, evalNfa4AuxNat_cons, hs.1]
      | false =>
          dsimp only; rw [withStrictNat_eq]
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
      dsimp only [fwdSignedUnkilled]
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
      dsimp only [fwdSignedUnkilled]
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
      dsimp only [fwdSignedUnkilled]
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
                let (ok2, stk2, m42) := fwdSignedKilled fS rest ok stk' (stepMask4 opN m4)
                (ok2, stk2, m42, true, [])
            | .id => fwdSignedUnkilled fS rest ok stk' (stepMask4 opN m4) ops
            | invN => fwdSignedUnkilled fS rest ok stk' (stepMask4 opN m4) (invN :: ops)
          r.1 = (ok && ((n + 3) :: rest).all (fun k => Nat.ble 1 k)) ∧
          r.2.1 = evalWord (decWord ((n + 3) :: rest)) stk ∧
          r.2.2.1 = evalNfa4AuxNat (signedOpAt fS) m4 ((n + 3) :: rest) ∧
          (r.2.2.2.1 = true → ∃ k ∈ (n + 3) :: rest, signedOpAt fS (invNat k) = .zero) ∧
          (r.2.2.2.1 = false → ∀ m, evalNfa4Ops m r.2.2.2.2 = evalNfa4Ops (evalNfa4AuxNat (signedOpAt fS) m (invWordNat ((n + 3) :: rest))) ops) := by
        intro opN invN stk' hstk hfwd hinv
        cases invN with
        | zero =>
            dsimp only
            have ih := fwdSignedKilled_spec fS h1 rest ok stk' (stepMask4 opN m4)
            refine ⟨?_, ?_, ?_, fun _ => ⟨n + 3, List.Mem.head _, hinv⟩, fun hf => by cases hf⟩
            · rw [ih.1]; simp [List.all, hb]
            · rw [ih.2.1, hstk]; rfl
            · rw [ih.2.2, evalNfa4AuxNat_cons, hfwd]
        | id =>
            dsimp only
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
            dsimp only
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
            dsimp only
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
          dsimp only
          have hs := signedOpAt_even fS (k := n + 3) (by omega) hp
          have hstk : fastAtomPos (Nat.div (n + 3) 2) stk = stepLetter (decLetter (n + 3)) stk := by
            rw [fastAtomPos_eq]; unfold decLetter; rw [hp]; rfl
          cases hfe : fS (Nat.div (n + 3) 2) with
          | mk opN invN =>
              rw [hfe] at hs
              have hres := step_op opN invN (fastAtomPos (Nat.div (n + 3) 2) stk) hstk hs.1 hs.2
              cases invN <;> exact hres
      | false =>
          dsimp only; rw [withStrictNat_eq]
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
-- SECTION 8: 28TH ATLAS FAMILY `ZeroC_k6_d7_e4(6734)` (`38`c / `46` AST, `2,936` WORDS)
--   FIRST STANDALONE ACTIVE-`e4` `1^5` OBSTRUCTION SIDE-B CLOSURE (`4 = r_K = r_+ = r_NFA`)
--   COMPLETES `28 / 28` GLOBAL UNFILTERED ATLAS (`41,186 > 40,000` UNFILTERED WORDS!)
-- ============================================================================

def utZc6E4Body : UTerm := (.lam (.lam (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 5)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.app (.var 5) (.app (.var 6) (.var 0))))))) (.app (.var 1) (.var 0)))))))))))
def utDriverL7 : UTerm := .lam (.app (.app (.app (.app (.app (.app (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0))

/-- `38`-cell / `46`-AST zero-Church closed UTLC term `utZeroCK6D7E4` (standalone active-`e4` Side-B family). -/
def utZeroCK6D7E4 : UTerm := .app utDriverL7 utZc6E4Body

theorem utZeroCK6D7E4_isClosed : utZeroCK6D7E4.isClosed 0 = true := rfl
theorem utZeroCK6D7E4_astSize : utZeroCK6D7E4.astSize = 46 := rfl

private def a28_d8 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a28_d64 : T64 Nfa4SignedOp := T64.mk a28_d8 a28_d8 a28_d8 a28_d8 a28_d8 a28_d8 a28_d8 a28_d8
private def a28_d512 : T512 Nfa4SignedOp := T512.mk a28_d64 a28_d64 a28_d64 a28_d64 a28_d64 a28_d64 a28_d64 a28_d64
private def a28_8_0_0_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨(.mat m4_0 m4_13 m4_0 m4_1), .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a28_8_0_0_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_0_0_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_0 m4_2 m4_1), (.mat m4_6 m4_1 m4_3 m4_1)⟩ ⟨.id, .id⟩
private def a28_8_0_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_0_0_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_4 m4_7 m4_2), (.mat m4_4 m4_13 m4_11 m4_11)⟩
private def a28_8_0_0_7 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_8 m4_0 m4_7 m4_12), (.mat m4_9 m4_3 m4_1 m4_1)⟩ ⟨(.mat m4_1 m4_3 m4_6 m4_4), (.mat m4_2 m4_11 m4_8 m4_0)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_5 m4_1 m4_2 m4_8), (.mat m4_9 m4_7 m4_15 m4_3)⟩ ⟨.id, .id⟩
private def a28_64_0_0 : T64 Nfa4SignedOp := T64.mk a28_8_0_0_0 a28_8_0_0_1 a28_8_0_0_1 a28_8_0_0_1 a28_8_0_0_4 a28_8_0_0_5 a28_8_0_0_6 a28_8_0_0_7
private def a28_8_0_1_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_5 m4_2 m4_5 m4_1), (.mat m4_9 m4_12 m4_15 m4_8)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a28_8_0_1_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨(.mat m4_4 m4_1 m4_4 m4_0), (.mat m4_11 m4_6 m4_5 m4_9)⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a28_8_0_1_2 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_4 m4_8 m4_0 m4_5), (.mat m4_7 m4_2 m4_8 m4_0)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a28_8_0_1_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_12 m4_10 m4_12), (.mat m4_12 m4_13 m4_3 m4_3)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a28_8_0_1_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a28_8_0_1_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a28_8_0_1_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a28_8_0_1_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a28_64_0_1 : T64 Nfa4SignedOp := T64.mk a28_8_0_1_0 a28_8_0_1_1 a28_8_0_1_2 a28_8_0_1_3 a28_8_0_1_4 a28_8_0_1_5 a28_8_0_1_6 a28_8_0_1_7
private def a28_8_0_2_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_0_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a28_8_0_2_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a28_8_0_2_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_10 m4_0 m4_11 m4_14), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_0_2_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_14 m4_13 m4_15 m4_3), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_14 m4_9 m4_11 m4_7), (.mat m4_4 m4_4 m4_11 m4_12)⟩ ⟨.id, .id⟩
private def a28_8_0_2_5 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_2 m4_13 m4_0 m4_3), .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨(.mat m4_10 m4_13 m4_9 m4_7), (.mat m4_12 m4_9 m4_9 m4_2)⟩
private def a28_8_0_2_6 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_12 m4_13 m4_11 m4_5), (.mat m4_8 m4_13 m4_11 m4_3)⟩ ⟨(.mat m4_13 m4_9 m4_9 m4_7), (.mat m4_15 m4_13 m4_11 m4_7)⟩ ⟨(.mat m4_8 m4_5 m4_9 m4_6), .id⟩ ⟨(.mat m4_12 m4_13 m4_9 m4_6), .id⟩ ⟨(.mat m4_15 m4_9 m4_0 m4_2), (.mat m4_13 m4_11 m4_1 m4_2)⟩ ⟨(.mat m4_10 m4_0 m4_9 m4_7), .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a28_8_0_2_7 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_9 m4_0 m4_14), (.mat m4_14 m4_3 m4_5 m4_9)⟩ ⟨(.mat m4_14 m4_9 m4_2 m4_2), .id⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, .full⟩ ⟨(.mat m4_9 m4_2 m4_15 m4_5), (.mat m4_2 m4_0 m4_0 m4_7)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_64_0_2 : T64 Nfa4SignedOp := T64.mk a28_8_0_2_0 a28_8_0_2_1 a28_8_0_2_2 a28_8_0_2_3 a28_8_0_2_4 a28_8_0_2_5 a28_8_0_2_6 a28_8_0_2_7
private def a28_8_0_3_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_7 m4_13 m4_0 m4_7), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩
private def a28_8_0_3_1 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_2 m4_0 m4_0 m4_14), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_14 m4_5 m4_2 m4_6), (.mat m4_14 m4_13 m4_0 m4_6)⟩ ⟨.id, .id⟩ ⟨(.mat m4_15 m4_9 m4_9 m4_5), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_0_3_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_6 m4_12 m4_2 m4_7), .id⟩ ⟨(.mat m4_4 m4_13 m4_11 m4_3), .id⟩ ⟨(.mat m4_6 m4_9 m4_1 m4_6), .id⟩ ⟨(.mat m4_15 m4_1 m4_6 m4_3), (.mat m4_6 m4_9 m4_11 m4_1)⟩
private def a28_8_0_3_3 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_8 m4_12 m4_8 m4_7), .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_4 m4_0 m4_11 m4_7), .id⟩ ⟨(.mat m4_13 m4_2 m4_11 m4_2), (.mat m4_14 m4_13 m4_9 m4_1)⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_13 m4_11 m4_7), .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_4 m4_13 m4_12 m4_7), (.mat m4_8 m4_9 m4_9 m4_9)⟩
private def a28_8_0_3_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_2 m4_0 m4_0), .full⟩ ⟨(.mat m4_4 m4_15 m4_0 m4_15), .full⟩ ⟨.zero, .full⟩
private def a28_8_0_3_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩
private def a28_8_0_3_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_12 m4_0 m4_11 m4_7), (.mat m4_7 m4_0 m4_11 m4_7)⟩ ⟨.id, .id⟩ ⟨(.mat m4_4 m4_8 m4_11 m4_6), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_0_3_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_12 m4_13 m4_0 m4_7), .id⟩ ⟨(.mat m4_10 m4_9 m4_3 m4_5), .id⟩ ⟨(.mat m4_10 m4_13 m4_10 m4_2), .id⟩
private def a28_64_0_3 : T64 Nfa4SignedOp := T64.mk a28_8_0_3_0 a28_8_0_3_1 a28_8_0_3_2 a28_8_0_3_3 a28_8_0_3_4 a28_8_0_3_5 a28_8_0_3_6 a28_8_0_3_7
private def a28_8_0_4_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, (.mat m4_14 m4_12 m4_11 m4_7)⟩ ⟨(.mat m4_8 m4_13 m4_8 m4_7), .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_0 m4_9 m4_8 m4_2), (.mat m4_13 m4_15 m4_1 m4_12)⟩ ⟨(.mat m4_0 m4_0 m4_10 m4_4), .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_0 m4_13 m4_11 m4_7), .id⟩ ⟨(.mat m4_2 m4_12 m4_3 m4_7), (.mat m4_9 m4_9 m4_4 m4_3)⟩
private def a28_8_0_4_1 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_11 m4_8 m4_10 m4_10), (.mat m4_10 m4_5 m4_15 m4_7)⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, (.mat m4_14 m4_5 m4_8 m4_5)⟩ ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨(.mat m4_0 m4_1 m4_13 m4_14), .id⟩ ⟨.id, .id⟩
private def a28_8_0_4_3 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_4 m4_13 m4_15 m4_7), .full⟩ ⟨(.mat m4_4 m4_13 m4_1 m4_5), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩
private def a28_8_0_4_4 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_14 m4_0 m4_1 m4_2), .full⟩ ⟨(.mat m4_6 m4_13 m4_2 m4_7), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_0_4_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_0_4_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_10 m4_15 m4_8 m4_7), .id⟩ ⟨(.mat m4_12 m4_13 m4_14 m4_5), .id⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_4 m4_15 m4_11 m4_7)⟩ ⟨(.mat m4_8 m4_5 m4_8 m4_7), .id⟩
private def a28_8_0_4_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, (.mat m4_1 m4_8 m4_12 m4_8)⟩ ⟨(.mat m4_0 m4_0 m4_15 m4_1), .id⟩ ⟨(.mat m4_14 m4_1 m4_3 m4_1), .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_1 m4_0 m4_9 m4_1), (.mat m4_14 m4_5 m4_11 m4_7)⟩ ⟨.full, .id⟩ ⟨(.mat m4_12 m4_7 m4_10 m4_7), (.mat m4_10 m4_9 m4_3 m4_1)⟩ ⟨.zero, .full⟩
private def a28_64_0_4 : T64 Nfa4SignedOp := T64.mk a28_8_0_4_0 a28_8_0_4_1 a28_8_0_0_5 a28_8_0_4_3 a28_8_0_4_4 a28_8_0_4_5 a28_8_0_4_6 a28_8_0_4_7
private def a28_8_0_5_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_13 m4_1 m4_2), .id⟩ ⟨.full, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_0_5_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_15 m4_0 m4_11 m4_0), .full⟩ ⟨.id, .id⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_0_5_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨(.mat m4_1 m4_1 m4_0 m4_5), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_0_5_3 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_2 m4_0 m4_11 m4_2), .full⟩ ⟨(.mat m4_2 m4_2 m4_2 m4_14), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_0_5_4 : T8 Nfa4SignedOp := T8.mk ⟨.full, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_2 m4_5 m4_3 m4_7)⟩ ⟨.id, .id⟩
private def a28_8_0_5_6 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_10 m4_13 m4_11 m4_6), .id⟩ ⟨(.mat m4_0 m4_0 m4_3 m4_0), .id⟩ ⟨(.mat m4_14 m4_13 m4_11 m4_0), .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_13 m4_8 m4_7), .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_0 m4_1 m4_5 m4_8)⟩
private def a28_8_0_5_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨(.mat m4_11 m4_13 m4_8 m4_7), (.mat m4_1 m4_0 m4_1 m4_2)⟩ ⟨(.mat m4_14 m4_12 m4_10 m4_3), (.mat m4_6 m4_5 m4_3 m4_7)⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, .full⟩ ⟨(.mat m4_1 m4_0 m4_15 m4_7), .full⟩
private def a28_64_0_5 : T64 Nfa4SignedOp := T64.mk a28_8_0_5_0 a28_8_0_5_1 a28_8_0_5_2 a28_8_0_5_3 a28_8_0_5_4 a28_8_0_0_1 a28_8_0_5_6 a28_8_0_5_7
private def a28_8_0_6_0 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨(.mat m4_10 m4_13 m4_11 m4_3), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.full, .full⟩
private def a28_8_0_6_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_15 m4_3 m4_7), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_0_6_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_13 m4_11 m4_5), .id⟩ ⟨(.mat m4_14 m4_13 m4_10 m4_10), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_0_6_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_3 m4_14 m4_15 m4_4), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_0_6_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩
private def a28_8_0_6_6 : T8 Nfa4SignedOp := T8.mk ⟨.full, (.mat m4_2 m4_5 m4_3 m4_7)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_14 m4_8 m4_0 m4_7), (.mat m4_10 m4_8 m4_10 m4_7)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_0_6_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_11 m4_12 m4_11 m4_2), .id⟩ ⟨(.mat m4_14 m4_8 m4_3 m4_7), .id⟩ ⟨.zero, .full⟩
private def a28_64_0_6 : T64 Nfa4SignedOp := T64.mk a28_8_0_6_0 a28_8_0_6_1 a28_8_0_6_2 a28_8_0_6_3 a28_8_0_6_4 a28_8_0_0_1 a28_8_0_6_6 a28_8_0_6_7
private def a28_8_0_7_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_12 m4_0 m4_3), .id⟩ ⟨.id, (.mat m4_2 m4_3 m4_7 m4_3)⟩ ⟨.id, (.mat m4_1 m4_6 m4_1 m4_3)⟩ ⟨.id, (.mat m4_2 m4_9 m4_11 m4_3)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩
private def a28_8_0_7_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, (.mat m4_2 m4_0 m4_3 m4_12)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_0_7_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩
private def a28_8_0_7_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_1 m4_8 m4_7), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_0_7_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨(.mat m4_14 m4_9 m4_2 m4_1), .id⟩ ⟨(.mat m4_12 m4_13 m4_15 m4_7), .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a28_8_0_7_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_0_7_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_2 m4_0 m4_0 m4_1), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_0_7_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_10 m4_12 m4_11 m4_0), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_64_0_7 : T64 Nfa4SignedOp := T64.mk a28_8_0_7_0 a28_8_0_7_1 a28_8_0_7_2 a28_8_0_7_3 a28_8_0_7_4 a28_8_0_7_5 a28_8_0_7_6 a28_8_0_7_7
private def a28_512_0 : T512 Nfa4SignedOp := T512.mk a28_64_0_0 a28_64_0_1 a28_64_0_2 a28_64_0_3 a28_64_0_4 a28_64_0_5 a28_64_0_6 a28_64_0_7
private def a28_8_1_0_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_1_0_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_4 m4_11 m4_7), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_1_0_4 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_2 m4_13 m4_11 m4_7), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_13 m4_8 m4_3), .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.full, (.mat m4_2 m4_3 m4_3 m4_3)⟩
private def a28_8_1_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨(.mat m4_0 m4_5 m4_1 m4_3), (.mat m4_9 m4_0 m4_15 m4_10)⟩ ⟨(.mat m4_14 m4_13 m4_0 m4_5), (.mat m4_1 m4_8 m4_1 m4_3)⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨(.mat m4_14 m4_13 m4_0 m4_15), .full⟩ ⟨(.mat m4_0 m4_0 m4_11 m4_3), .full⟩
private def a28_8_1_0_6 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_64_1_0 : T64 Nfa4SignedOp := T64.mk a28_8_0_0_1 a28_8_1_0_1 a28_8_1_0_2 a28_8_0_0_1 a28_8_1_0_4 a28_8_1_0_5 a28_8_1_0_6 a28_8_0_0_1
private def a28_8_1_1_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_1_1_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_13 m4_0 m4_11), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_1_1_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨(.mat m4_8 m4_12 m4_2 m4_7), (.mat m4_12 m4_9 m4_9 m4_9)⟩ ⟨(.mat m4_14 m4_0 m4_10 m4_7), .id⟩
private def a28_8_1_1_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩
private def a28_8_1_1_5 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_2 m4_12 m4_3 m4_7), .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_1_1_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_8 m4_11 m4_7), .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩
private def a28_64_1_1 : T64 Nfa4SignedOp := T64.mk a28_8_1_1_0 a28_8_1_1_1 a28_8_1_1_2 a28_8_1_1_3 a28_8_0_0_1 a28_8_1_1_5 a28_8_1_1_6 a28_8_0_0_1
private def a28_8_1_2_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_1_2_4 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_13 m4_15 m4_15 m4_0), (.mat m4_4 m4_5 m4_2 m4_7)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨(.mat m4_4 m4_12 m4_14 m4_7), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_1_2_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_1_2_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_8 m4_13 m4_3), .id⟩ ⟨.zero, .full⟩
private def a28_64_1_2 : T64 Nfa4SignedOp := T64.mk a28_8_1_2_0 a28_8_0_0_1 a28_8_0_0_1 a28_8_0_0_1 a28_8_1_2_4 a28_8_1_2_5 a28_8_1_2_6 a28_8_0_0_1
private def a28_8_1_3_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a28_8_1_3_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_1_3_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩
private def a28_8_1_3_3 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_2 m4_13 m4_3 m4_7), (.mat m4_12 m4_13 m4_9 m4_4)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_64_1_3 : T64 Nfa4SignedOp := T64.mk a28_8_1_3_0 a28_8_1_3_1 a28_8_1_3_2 a28_8_1_3_3 a28_8_0_0_1 a28_8_0_0_1 a28_8_0_0_1 a28_8_0_0_1
private def a28_8_1_4_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_1_4_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_1_4_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_10 m4_15 m4_10 m4_2)⟩ ⟨(.mat m4_0 m4_9 m4_15 m4_7), (.mat m4_9 m4_9 m4_9 m4_1)⟩ ⟨.full, .id⟩
private def a28_8_1_4_6 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_8 m4_12 m4_11 m4_2), (.mat m4_2 m4_1 m4_2 m4_7)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩
private def a28_8_1_4_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_64_1_4 : T64 Nfa4SignedOp := T64.mk a28_8_1_4_0 a28_8_1_4_1 a28_8_0_0_1 a28_8_0_0_1 a28_8_0_0_1 a28_8_1_4_5 a28_8_1_4_6 a28_8_1_4_7
private def a28_8_1_5_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a28_8_1_5_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_13 m4_1 m4_2), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_1_5_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_1_5_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_1_5_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a28_8_1_5_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a28_64_1_5 : T64 Nfa4SignedOp := T64.mk a28_8_1_5_0 a28_8_0_0_5 a28_8_1_5_2 a28_8_1_5_3 a28_8_1_5_4 a28_8_1_5_5 a28_8_1_5_5 a28_8_1_5_7
private def a28_8_1_6_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a28_8_1_6_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_1_6_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_64_1_6 : T64 Nfa4SignedOp := T64.mk a28_8_1_3_1 a28_8_1_5_0 a28_8_0_0_5 a28_8_0_0_1 a28_8_1_6_4 a28_8_1_6_5 a28_8_1_6_6 a28_8_1_6_4
private def a28_8_1_7_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a28_8_1_7_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, (.mat m4_2 m4_5 m4_10 m4_3)⟩
private def a28_8_1_7_3 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_6 m4_9 m4_7), (.mat m4_8 m4_0 m4_9 m4_1)⟩ ⟨.full, .zero⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a28_8_1_7_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a28_8_1_7_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_1_7_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_1_7_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a28_64_1_7 : T64 Nfa4SignedOp := T64.mk a28_8_1_7_0 a28_8_1_6_4 a28_8_1_7_2 a28_8_1_7_3 a28_8_1_7_4 a28_8_1_7_5 a28_8_1_7_6 a28_8_1_7_7
private def a28_512_1 : T512 Nfa4SignedOp := T512.mk a28_64_1_0 a28_64_1_1 a28_64_1_2 a28_64_1_3 a28_64_1_4 a28_64_1_5 a28_64_1_6 a28_64_1_7
private def a28_8_2_0_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a28_8_2_0_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩
private def a28_8_2_0_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_2_0_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a28_8_2_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a28_8_2_0_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a28_8_2_0_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a28_64_2_0 : T64 Nfa4SignedOp := T64.mk a28_8_2_0_0 a28_8_2_0_1 a28_8_1_6_6 a28_8_2_0_3 a28_8_2_0_4 a28_8_2_0_5 a28_8_2_0_6 a28_8_2_0_7
private def a28_8_2_1_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a28_8_2_1_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a28_8_2_1_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_2_1_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a28_8_2_1_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a28_8_2_1_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_2_1_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a28_64_2_1 : T64 Nfa4SignedOp := T64.mk a28_8_2_1_0 a28_8_2_1_1 a28_8_2_1_2 a28_8_2_1_3 a28_8_2_1_4 a28_8_2_1_5 a28_8_0_0_1 a28_8_2_1_7
private def a28_8_2_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_2_2_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_2_2_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_2_2_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a28_8_2_2_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a28_8_2_2_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a28_64_2_2 : T64 Nfa4SignedOp := T64.mk a28_8_1_7_0 a28_8_2_2_1 a28_8_2_2_2 a28_8_2_2_3 a28_8_2_2_4 a28_8_2_2_5 a28_8_2_2_6 a28_8_0_1_7
private def a28_8_2_3_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_2_3_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a28_8_2_3_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a28_8_2_3_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a28_8_2_3_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_64_2_3 : T64 Nfa4SignedOp := T64.mk a28_8_2_3_0 a28_8_2_3_1 a28_8_2_3_2 a28_8_2_3_3 a28_d8 a28_8_2_2_2 a28_8_2_3_3 a28_8_2_3_7
private def a28_8_2_4_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a28_8_2_4_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a28_8_2_4_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a28_8_2_4_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a28_8_2_4_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_2_4_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a28_8_2_4_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a28_64_2_4 : T64 Nfa4SignedOp := T64.mk a28_8_2_4_0 a28_8_2_4_1 a28_8_2_4_2 a28_8_2_4_3 a28_8_2_4_4 a28_8_2_4_5 a28_8_2_4_6 a28_8_2_4_1
private def a28_8_2_5_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a28_8_2_5_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a28_8_2_5_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a28_64_2_5 : T64 Nfa4SignedOp := T64.mk a28_8_2_4_5 a28_8_2_4_6 a28_8_2_5_2 a28_8_2_4_4 a28_8_2_5_4 a28_8_2_5_5 a28_8_2_5_4 a28_8_2_4_2
private def a28_8_2_6_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a28_8_2_6_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a28_8_2_6_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a28_8_2_6_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a28_8_2_6_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a28_64_2_6 : T64 Nfa4SignedOp := T64.mk a28_8_2_6_0 a28_8_2_6_1 a28_8_2_6_2 a28_8_2_6_3 a28_8_2_6_4 a28_d8 a28_d8 a28_d8
private def a28_512_2 : T512 Nfa4SignedOp := T512.mk a28_64_2_0 a28_64_2_1 a28_64_2_2 a28_64_2_3 a28_64_2_4 a28_64_2_5 a28_64_2_6 a28_d64
private def a28_1024_0 : T1024 Nfa4SignedOp := T1024.mk a28_512_0 a28_512_1
private def a28_1024_1 : T1024 Nfa4SignedOp := T1024.mk a28_512_2 a28_d512
private def atlas28SignedTbl : T2048 Nfa4SignedOp := T2048.mk a28_1024_0 a28_1024_1

def atlas28Signed (a : Nat) : Nfa4SignedOp :=
  match Nat.blt a 512 with
  | true => getT512Unchecked a28_512_0 a
  | false => getT2048 atlas28SignedTbl ⟨.id, .id⟩ a

def atlas28Nfa4OpNat (k : Nat) : Nfa4Op := signedOpAt atlas28Signed k
def atlas28NFA4 : PromiseSafeNFA 4 := nfa4OfOp m4_3 (fun l => atlas28Nfa4OpNat (encLetter l))

def atlas28Trie_0 : WordTrie := (.node 16784386 true (.node 2361759842958982514694 false (.node 1134185939971 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 206212958211 false (.node 26381044737875118564181481258096590329513670435696451789953934324927402150799634329640214146063889017605149 true .nil (.node 19964890433902870970616033399549586366190373803095975908857951236858300751083117469541301167430375353349925869224487580740137953548524959810612083810172271705534642016418378492893207940491643957 true .nil (.node 289135056677956981127491849577536714395810231324420081543104111834690189474493228355028677691577287879544458084586986097267672155939306965515468998312914253747220598536398756275846711849032958871891655273952584072333311728933379517396668175614851769751417171289589678935538214377552350287 true .nil (.node 88776534663780035012627432345795612242211604974736170129529737295508392571672329328323044183295099697717521736777161995781604136021145748007687781489034594749653675733745860261274097785434099105670770449263460485610777832408101981292544379087253299476782170710537675698259454347075680473570644470928090700428496436947894663903066285847319480374037052888543242881764320327850823286882569323 true .nil .nil)))) (.node 6184288298753355439169047621979181243791862492746863043457547396613932052 false (.node 33557506 true .nil (.node 206212958211 false (.node 8474859710879986455415522837155760458262543307384649984454847945808484827161385423043359070137678053765152857394945985569 true .nil (.node 112464011781661406504978600871081453875120579961014885366563014373964346893041525103624313729532300161793726306638123075484154082452427324814107341245468706174933816318709103959157769079814591872033124016085423623227 true .nil (.node 33842929376350355954550038463370149481417214478881820752441963697158285211237725120102495422120061964282011037080654525860156110110023912359956533314313633803018435918589938715546008163289059331880611799819031866053655002435026990928867850437362299904355743720823475700507169049186061452996367662844267838073353538647 true .nil .nil))) (.node 103755140594457574927713973236536636392160435683400848683255257708643976449360918 false (.node 33557506 true .nil (.node 206212958211 false (.node 2794379826468930010527611457256502298260104297067868438979521876864596431116604052958549674273720952196950416360754402951721358788135973 true .nil (.node 779150642942631594412237119621841740386042095541370845908861867710331050110008166186349244161911216374489397911862492208928071621060742795925340012619472843301598868455333249746398543871150048977345085897278161472549747647421900851776577 true .nil .nil)) (.node 1740722404863583137398441779488254561894004105991554990331632360635921221627097089311768 false (.node 33557506 true .nil (.node 2636779534770335456177126361256309161453771073674047265521418283239187798220599869760268404289377782233083943315560520140474027459999253774815337526562530528300 true .nil (.node 29204475782435784830091336876717932100580905875883701774820865715084751210315796379854973174810 false (.node 33557506 true .nil (.node 489969798368694168223965705554415488246429935049472386641825658609894320891595825877306605210230064156 false (.node 33557506 true .nil (.node 19056809630868293225092479453314971661323 true (.node 4836884158379996202677255 true .nil (.node 113960627750079492 true .nil .nil)) .nil)) .nil)) .nil))) .nil))) .nil))) .nil))) (.node 2558051667961606224558614450551723726726454313997 false (.node 33557506 true .nil (.node 206212958211 false (.node 8474859710879986455415522837155760458262543307384649984454847945808484827161385423043359070137678053765152857394945985569 true .nil (.node 112464011781661406504978600871081453875120579961014885366563014373964346893041525103624313729532300161793726306638123075484154082452427324814107341245468706174933816318709103959157769079814591872033124016085423623227 true .nil (.node 33842929376350355954550038463370149481417214478881820752441963697158285211237725120102495422120061964282011037080654525860156110110023912359956533314313633803018435918589938715546008163289059331880611799819031866053655002435026990928867850437362299904355743720823475700507169049186061452996367662844267838073353538647 true .nil .nil))) (.node 103755140594457574927713973236536636392160435683400848683255257708643976449360918 false (.node 33557506 true .nil (.node 206212958211 false (.node 2794379826468930010527611457256502298260104297067868438979521876864596431116604052958549674273720952196950416360754402951721358788135973 true .nil (.node 779150642942631594412237119621841740386042095541370845908861867710331050110008166186349244161911216374489397911862492208928071621060742795925340012619472843301598868455333249746398543871150048977345085897278161472549747647421900851776577 true .nil .nil)) (.node 1740722404863583137398441779488254561894004105991554990331632360635921221627097089311768 false (.node 33557506 true .nil (.node 2636779534770335456177126361256309161453771073674047265521418283239187798220599869760268404289377782233083943315560520140474027459999253774815337526562530528300 true .nil (.node 29204475782435784830091336876717932100580905875883701774820865715084751210315796379854973174810 false (.node 33557506 true .nil (.node 489969798368694168223965705554415488246429935049472386641825658609894320891595825877306605210230064156 false (.node 33557506 true .nil (.node 19056809630868293225092479453314971411467 true (.node 1025 false (.node 1180879921479503852550 true .nil (.node 92092994983464056268069393443204951713050947204710259508014015099343930682207958697683988501582229348885620355259490322492926233041014562462998239587700203194802379893592539993960732286598210746795786567423607318539678112493271870102720859022792383605278254341181698033431152224978732518049543995207336027458055107546100198897213371373735532804376859154105664004672299964528037149763255293835893951835269651163775957073350862148959468862614273479753046208716795783691131801465952233460135333492293288699320238802178628624659417896555454639010579922616961760420129210611357538816596650170996826928899758389951681665816317353779037344854458602287484788305611129030296782952305967750671619863081000049111678266861883504651521394454203544541584742030417490976784540697013460080535683985547597309454799175361666296184824158322728854945012977483667150149175604328459379951 true .nil (.node 2159399834851842625565363794081344528451366649187221269964875791373505352062910833039126445074124804426394475961064391725199216856296809244493196077483862428015331795019980403236590243741275383176401424924252683366507073277085402188459146251838299915004077213951094865218872185372643114450733094721906268185890575071477586639685687168630889375391643096074776591582826774736972282182425297921435010615825764243737190699829852693682856374985834127438301562275851114951076695172597299032574947789058288426167588060169497602014605787013901725373312181125999399753421525469798385562899662751909251026874623419284278963814314510508890139569897154466464859953187142412407900987354290396783151292763830178417588869504160654473104913937145778210942763399869850157983933630825818540238294861353149522227936937562941521795496960008428252826093514796462023168406799979400771702861444358081020333412857078 true .nil .nil))) .nil) .nil)) .nil)) .nil))) .nil))) .nil))) .nil)) (.node 1505649409665002139342249919496 false (.node 66919930953672687558374661756463072990700556 false (.node 1025 false (.node 103187766990430904359769610174886878161245058080541775630582676746903106154349041463727860503041014500987461843344922192749015560241607308850037548654573471333744971205463650104430515278654035156534889624229772799721524218644922428210069841609543318901913959125538811546300434781674909319174126987946362923210462944871700509292192713887586821704958704083688847877451473307651830753583033899137940203548733495207455851465445893388770371106907831017764630334249299329485697395858514821925583317994977877075587366413239616085534254226 true .nil (.node 2413282608396520504969895297433690416632841584851577803415922575941287763412808431822778882096318786640302116333940780165751966569016433725278704614745598148722599017595347592986581472918145296986533206373879107264577628024715340903932349177521700117664289208657728245229715862852045672268455624843332501223403929619474303890393357767509498323132469892040953659425258149993070337355117306086530812790010391144149029616654457255673907290557737498789262752220224585638795114586889873168118394207358786115730269924466950450187568306267775069727166149769049241 true .nil (.node 2124851484954860147304726866222186468465184175769546683198361622900252361616667815926741560110294285313597940246087617302313220313749753529442663467024401294513117982338036943310353913531865558870155085062799113373080349564495992158447240804510021511006701814336454056518024519527398582890152262764507565299121585440322828999791226738282901539019550166726644052471379993288016879001673270510836422753359492160081522846230484399342936869325196238711209010319834977200030317480650333723077414229604498755241586138659049783835263809155369388068613455864100686831523212884483532273792450774692015533114715117807036757812952761303299305091172254429435235582969716503556995462183850635539013989205217662234390031841103045 true .nil .nil))) (.node 2407886838734317222918 false (.node 62175988070141233945807369762127914364633290593994104446661226292047024084650238999 false (.node 110719675487109054167981846585562873686232839753216772286147815936913487317578878901215429398607189313407863681660716200556504372888521939960326571302747179 false (.node 812081758109191423679609143027356544600904244666683618111455397923171379019265135790962960136116741891491976398034864299021905573039248948807630277471278727691075542469203408373592513647962184515993707564881095397247462807963698240 false (.node 33557506 true .nil (.node 319720211447957622988713147763827176975514153997 false (.node 38121984695026961249067982472161600308181362697000796650837446705206150528672437933063822791294255407087305879212950158711984144347377974202279569861017071485763409232142457490688099136423035355245722390936206405773588907830537236065291495255935609242561483352732549646483210465203323085338914309953417203755185682039968694930698011242667698957038981167411594527845 false (.node 33557506 true .nil (.node 33670468160340089643965686465747612458740789735139494358294988180205710548611047022771073352433251150500807130143 true .nil .nil)) (.node 6238772226 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 14143215320067 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 22526217161299963791966717498103176213313791332020968840445588736850040512026907832682590111267418808247436241375191333594878665307572879074439576412517344995093470455577843091013860385557629751580401340461587885922258625591141361732948913042883190521334855 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 2345305090 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525206680068302407319982529392800882453042774064849070935619075239653557066007579 false (.node 33557506 true .nil (.node 19056809630868293225092479453314972132363 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068328020960790838845909554326613432523040426771485715 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666139154461851647313666966655722399545289744 true .nil (.node 1080699447405763645003629887402885773663210815513784373850534739297265750065015365745713815536329020877512700359094220792463788962066551686397811493929 true .nil .nil)) .nil) (.node 10142376021624998396007096115659074000415708669464558967436300079076249596736634872982470352927813706349635391671871793801152811698078354470 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 6650535134211 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525275441347575314037453994239632328903314371127081752172967786834990134073705499 false (.node 253519224300500615295157246973977844548898115694956716435377781135558265508608302124056 true .nil (.node 25588389774339 true .nil .nil)) (.node 11265 true (.node 1018766710508675825333884673343229592760491992127315280277979919640479700022304911143207961 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258033608780928631274855923834751776097908252629194367349249968368973017501790122187729112369125239768007092233743410481523653806771238842313194119508295237882629956428712153828500212824669782079841220803985825448842967662910371753904573512 true .nil .nil)) (.node 601005376239190721358106859392398022734648209816540938943458246721362400711516704744019162875765505822524468668933596129502532799781371169333875823566924576898751000834689245721770520283297762407922089316440632300736746720477271031811137 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 21971005632626924747686725131859277974099919299089950311440 false (.node 33557506 true .nil (.node 67703388249882910177363975 false (.node 6157920555332332182623277244730077266186339216783553686007123373336236054313328752425995135658734514442939932667328276568738543250243841009213950901155528622637152879924655200147122728263646154389312818326785256550518205987912420134947148417817339857900563807336184160131268756419951491235535679381975075149372400606100783730358182101888060632671276187456632615693542024319706894259130179001192141186606908394046281353749318220902913706624787334154491477262416861635078057887129853193675178264351659029593137264447391343760 true .nil (.node 143986963512104983420965952271233851567709486656444675341136701811045549585755616480628351898990326509210528913871642160457154909517777122240620848343873086690376394806119526235687300722748935266299061649875053249692892191523586647489058261571915801706287647958090434944105432901053271466932690766919925126708538927945620113598707515854053141326818216887590807354797958753917180898919826257250724330974911515077645490488716616894310441429021184820264519069625533074959158586268163494768929780124519108233383971931952592555488767862776233934037464215 true .nil .nil)) .nil)) .nil)) .nil)) .nil) .nil)
def atlas28Trie_1 : WordTrie := (.node 79262014798973390169418237960 false (.node 8197535117982730387549865689581353467004739904501101772873666058519571 false (.node 6157920555332332182623277244730077266186339216783553686007123373336236054313328752425995135658734514442939932667328276568738543250243841009213950901155528622637152879924655200147122728263646154389312818326785256550518205987912420134947148417817339857900563807336184160131268756419951491235535679381975075149372400606100783730358182101888060632671276187456632615693542024319706894259130179001192141186606908394046281353749318220902913706624787334154491477262416861635078057887129853193675178264351659029593137264447391343760 true .nil (.node 143986963512104983420965952271233851567709486656444675341136701811045549585755616480628351898990326509210528913871642160457154909517777122240620848343873086690376394806119526235687300722748935266299061649875053249692892191523586647489058261571915801706287647958090434944105432901053271466932690766919925126708538927945620113598707515854053141326818216887590807354797958753917180898919826257250724330974911515077645490488716616894310441429021184820264519069625533074959158586268163494768929780124519108233383971931952592555488767862776233934037464215 true .nil (.node 13179055933830847515577928329120921121633041900169344554803604894398249717335593972476003567002923352338631437721278660153906973475893492380873675376556635873188818476059349204136369215903797314327328203300468480873801719993711522947785950374631208031571399138486432366149036089882916171603678368327547646870963603285831576403864517388824767100065450651012871768836233182151989451626721433435109332073064766740796515708923714555769677325079170774497742889442360578979007573006049212691542738511594731888130273166021543288902028119066923776852010528813651774540485718515387444227981113028936264868 true .nil .nil))) (.node 473975681938162103575755783 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 45683079262113694635762323403334462449546953741 false (.node 316020438971574792179255170524549835959634796912783667141940745234 false (.node 62175988070141233945807369762127914364633290593994104446661226292047024084650347543 false (.node 110719675487109054167981846585562873686232839753216772286147815936913487317578878901215429398607189313407863681660716200556504372888521939960326571302904875 false (.node 812081758109191423679609143027356544600904244666683618111455397923171379019265135790962960136116741891491976398034864299021905573039248948807630277471278727691075542469203408373592513647962184515993707564881095397247462807963698240 false (.node 33557506 true .nil (.node 319720211447957622988713147763827176975514422285 false (.node 639580771577161454699243340619669155276025289141924917583176424261731911948051684449605296755266642523871661593625574809945239778291139306834072035945373388004093641584048152092092227841182731530594217628773177090247148201877014605510385518871806998354050399489198175649772462348176635320517398583579430365516761307691875428090425565388664401625217707465596482296412638311 true .nil (.node 7572950018 true .nil .nil)) .nil)) (.node 17167870809091 true (.node 1025 false (.node 33557506 true .nil (.node 430533571248138029951258033608780928631274855923834751776097908252629194367349249968368973017501790122187729112369125239768007092233743410481523653806771238842313194119508295237882629956428712153828500212824669782079841220803985825448842967662910371753904573512 true .nil .nil)) .nil) .nil)) (.node 2832002050 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525206680068302407319982529392800882453042774064849070935619075239653557066007579 false (.node 33557506 true .nil (.node 19056809630868293225092479453314972521483 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068328020960790838845909554326613432523040426771485715 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 7922290168835 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525275441347575314037453994239632328903314371127081752172967786834990134073973787 false (.node 253519224300500615295157246973977844548898115694956716435377781135558265508608302124056 true .nil (.node 31053182495747 true .nil .nil)) (.node 11265 true (.node 1018766710508675825333884673343229592760491992127315280277979919640479700022304911143207961 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258033608780928631274855923834751776097908252629194367349249968368973017501790122187729112369125239768007092233743410481523653806771238842313194119508295237882629956428712153828500212824669782079841220803985825448842967662910371753904573512 true .nil .nil)) (.node 601005376239190721358106859392398022734648209816540938943458246721362400711516704744019162875765505822524468668933596129502532799781371169333875823566924576898751000834689245721770520283297762407922089316440632300736746720477271031811137 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685687869831588175516751663400699804061273106 true .nil .nil)) (.node 44106383974372860956833843133652007120729294557259331205325169736484971961569753574891289463707688923369597364562554413744424151524835706514051433287011034051777217170490206233985861808517276059347088790530410601543210110198467295480932606146527642027484071240400233617619361316730521874679909725396024267245946887501560967423575086653179700315748097848866952373490121945306347971054088872503511205323345907699431580083316 true .nil .nil)) .nil) (.node 353891258454251820976955299388913373545056828074465134212063866359846910094670770734525519883447568697649056645720020292781506618462788689305717053743886141723482494850911603228937113278820021882829224077733394585662228320316442286020683804145513956861140986475397017289770053633012454674831011946299078645217486806717101713304753823102545420594364610552801403920476271830008736383769977921878106808432215172209 true .nil (.node 8381584679216977924233474590529046772303199749619934411204463340782887211190919162409914862611690292707606466597417322978504517026838436685807399836131385323410911172450721694622423462989453678518568957132113147930795395632697615352426952356506794957061789243915636572147032489356999931083642110869924335049069387347096613890737910248385772169103765142358779276311138637904064725972691600792843055390841496590369289129832698237377590392 true .nil (.node 140874858340361272956748470710859901193795709422835511902522653285100174819975427666652401978010683257523344528325596151050100838989131340768135044144737699652230451747857258612757018153638551927809417826614040212129028652123831598947034484731939825096631079875036243682035220034237855175026847569492344644325207351925500499342035604832727922488039309367064208628798815085527452548909793433935308994185476101233443956344896204242076821134247034 false (.node 157164307480985042201246207281734265900780200696431764843206939014059901241878443133586066556539063119723863463430870420869106556260589890211277768231978 true .nil (.node 19056809630868293225092473540966197339147 true (.node 4836884158379996202677255 true (.node 19705814087964809139988027666661100596402212289444154040885991865243416315653834152171666615836546028659130905922592 true .nil .nil) (.node 17459224020253838204977734937026730088588877554300207470134511093061063119957601538007225543429147 true .nil .nil)) .nil)) (.node 490877637972735164958872534791536429322721041332230410117329541453239828774309961672225471764027289753279252184552781405036147515063256168154837660975161068803916188809478128438000774772849908723593219631691819803082139166641176523020623841451439249457517925091235261045719222950439474898398407128390365274829695877993240407509715373809779546915475592723861502806870075710639588965188552197320420748198177230146578627767566682533619903249751597827443178494125590765379713026448453652119222465672219618995149435893863806200456992498373081201248330321048 true .nil .nil))))) (.node 163764926238878365530920260207625 false (.node 274104037186243328239102614554472746969909707789 false (.node 294877778136523950362576960571099958901875949710557871829255841101291593180418322797330970268991534140445 true .nil (.node 1346771970 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143501437135951305738 true (.node 4836884158379996202677255 true (.node 19705814087964809139925449921470716386435273897584356021333294537668054250642183131072597157975189219906250162048032 true .nil .nil) (.node 899385532635958440905348160941395787997606630391027862248858250823304212 true (.node 4836884158379996202677255 true (.node 19705814087964809139988027666661100596402212289444154040885991865243416315653834152171666615836546028659130905922592 true .nil .nil) (.node 17459224020253838204977734937026730088588877554300207470134511093061063119957601538007225543429147 true .nil .nil)) (.node 71304967471528964 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640889628989419763583307111275688100348809805022996237286421 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949970684840094681800520457171233107943191597889491986 true (.node 4836884158379996202677255 true (.node 12858643671374503870474851200580948133844590605984742227700753 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) (.node 45763028062530651756948381245490395968058932069935803408396420094497450989783863231976472 true .nil (.node 1072806076071065990225346738530314921439870310421069036168507860866016086007657210033369809306817779822524196992031 true .nil (.node 226947257629771010997208092171131451117779025669644157356758709364920388036753442896549354606987057466347948578026496602962910648204675657050772662384343698091294594219001496925365775979615360552605587260039038503995 true .nil .nil)))) .nil) (.node 408961502591388890519688184477795510468050525528763375668515236842678071268373 true .nil (.node 9170322332853016590732295449080726634793656859553188639918207868626609485371674443292635598077445551132 true .nil (.node 844045910050848967624425439432642740819803024530670230556475680453948993405884542675887454412100071261623246134967723077752273045153657321498383606825 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 4810989767569533848507616589293693862342654211430706911845163120555429905228846464533488394088208255816910769183 true .nil (.node 364511518346793655546383864432163989981531420690266354494050813340651042456461957116728187456868968889030935748632797705665208091571455496644386405142198598974507560014976684984485618984938293497000744328049018872315572411312529838381019313842220358558309432783755486368734870529522832064913321500818995049764200491510795337628433426722040744761274036804200929155181011012711 true .nil .nil)) .nil) (.node 2893101846864044049913699043739485776098070686114160422549805341644555391333523709844799805636283679322674271277659048806343727112215347463538960944549805883151670410456215223134013707938620802117537301507891551864186389273702185408592017718038626171366156692135360597034635287948694559507056059220935127495425748893272255844759606093719476099504526450226815306852 true .nil .nil)) (.node 17459224020253838204977734937026730088588877554300207470134511093061063119957601538007225543429147 true .nil .nil)) (.node 515767360748864879959937838628690505975861946809695516091445810747938271652584554731286126090283452639557175295012379520521759356235992109495185339608508764998958213626144543043478847035125765439648089257596348708949052 true .nil (.node 8035732743722516658322383000429398771635948199596898759649842232730120592371072736843476737721098037471122689304640666481674363792145692684160584703153501131581003007850813356440646855719414784392194713853008099461760511489444881128015006786 true .nil .nil)))))) (.node 1374668510455552299096723626970440089823736145656970034204811981982544837137878238787569896114964506669448473261344434182685731 false (.node 33557506 true .nil (.node 102554495811401664863515142336313832593189210714168942803730394203594997133021296810787109882500123 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092473540965910600715 true (.node 4836884158379996202677255 true (.node 19705814087964809139846184777556977661243167879268832220775607733593660335728079718123320845032847222012125917482016 true .nil .nil) (.node 17317381131149715269818690526851408268478493422650451490208756659012717349153902731360220554988571 true .nil (.node 11473181349229572 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139846184777556977661243167879268832220775607733593660335728079718123320845032847222012125917482016 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil)) (.node 8114251671553389459323644824110089 true (.node 4836884158379996202677255 true (.node 45683079262113693170200970677402654007644765197 true (.node 4836884158379996202677255 true (.node 796870256635228072892030919294803235879772045660732214893310910278699976517425883105264149764594072240651761468002541535047470569665464213806762303700456089132001956213941943097416880313025103321263812061271795786499131074553690576242463685451181814622408935661778637333341789657948382705162412747928974935372640418408359997867696600559638627422371845457792512204292870734463947659005209936006874133303236575406872164446429349082889725442086836078777020219310603711881384523162996256318667280185779493207508773333051434790637106418665404155436855323893511073566221392978850339681731746 false (.node 33557506 true .nil (.node 378307309121522316082849650500507372340727480601358798720250284351173645850322237230807682401217649843067008188268236344269226402143993343922491556554356083319565636851234937349526159060919807363203539626632080160435001909159486956628524920446761555887918917078286869743950423370370245592356858396604767050864564125157503434652765255474327907748605814746095007386384332641877578903612660027222143071591699045960625687668 true .nil .nil)) .nil) .nil) .nil) .nil) .nil))) .nil)
def atlas28Trie_2 : WordTrie := (.node 79262014798973390169418237960 false (.node 8114251671553389459323644824110089 false (.node 1025 false (.node 4836884158380047780022279 false (.node 11153095522976976335819655018809643396873228 false (.node 1809693213965381325129650509451963872927251324406890102717134810093369426965 false (.node 316020438971574792179255170524549835959634796912783667141940821010 false (.node 62175988070141233945807369762127914364633290593994104446661226292047024084650466327 false (.node 110719675487109054167981846585562873686232839753216772286147815936913487317578878901215429398607189313407863681660716200556504372888521939960326571303085099 false (.node 1244511673120867236218058485607402155475561534845621834499359496864706466681863772108813134439368886067376126115448569978646463689268991463801669455802730326819844795427503031076118072179974063024236075327299390750420680899230066197204015847002809068222004811292127542100884232059057231 true .nil (.node 21257778908163 true (.node 17213426691 true .nil .nil) .nil)) (.node 3478105090 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525206680068302407319982529392800882453042774064849070935619075239653557066007579 false (.node 33557506 true .nil (.node 19056809630868293225092479453314973006859 true .nil .nil)) (.node 11265 true (.node 215732242341683068328020960790838845909554326613432523040426771485715 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 9743842999299 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208481932619623165163456018840186562288925970266982898257937861928652318546982085738440553705044334098019990253604974814968282253813685340821480689772450062559926038826035 true .nil (.node 11265 true (.node 1018766710508675825333884673343229592760491992127315280277979919640479700022304911143207961 false (.node 4836884158379996219444231 true .nil (.node 601005376239190721358106859392398022734648209816540938943458246721362400711516704744019162875765505822524468668933596129502532799781371169333875823566924576898751000834689245721770520283297762407922089316440632300736746720477271031811137 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685687869831588175516751663400699804061273106 true .nil .nil)) (.node 163764926238878365530920260207625 false (.node 274104037186243328239102614554472746969909758989 false (.node 294877778136523950362576960571099958901875949710557871829255841101291593180418322797330970268991534140445 true .nil (.node 1648837634 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143501437135951485962 true (.node 4836884158379996202677255 true (.node 19705814087964809139925449921470716386435273897584356021333294537668054250642183131072597157975189219906250162048032 true .nil .nil) (.node 899385532635958440905348160941395787997606630391027862248858250823631892 true (.node 4836884158379996202677255 true (.node 19705814087964809139988027666661100596402212289444154040885991865243416315653834152171666615836546028659130905922592 true .nil .nil) (.node 17459224020253838204977734937026730088588877554300207470134511093061063119957601538007225543429147 true .nil .nil)) (.node 87916493565752324 true .nil .nil))) (.node 11265 true (.node 3619386427930762640889628989419763583307111275688100348809805022996237286421 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949970684840094681800520457171233107943191597889491986 true (.node 4836884158379996202677255 true (.node 12858643671374503870474851200580948133844590605984742227700753 true .nil .nil) .nil) (.node 45763028062530651756948381245490395968058932069935803408396420094497450989783863231976472 true .nil (.node 1072806076071065990225346738530314921439870310421069036168507860866016086007657210033369809306817779822524196992031 true .nil (.node 226947257629771010997208092171131451117779025669644157356758709364920388036753442896549354606987057466347948578026496602962910648204675657050772662384343698091294594219001496925365775979615360552605587260039038503995 true .nil .nil)))) .nil) (.node 408961502591388890519688184477795510468050525528763375668515236842678071268373 true .nil (.node 9170322332853016590732295449080726634793656859553188639918207868626609485371674443292635598077445551132 true .nil (.node 844045910050848967624425439432642740819803024530670230556475680453948993405884542675887454412100071261623246134967723077752273045153657321498383606825 true (.node 4836884158379996202677255 true .nil .nil) (.node 515767360748864879959937838628690505975861946809695516091445810747938271652584554731286126090283452639557175295012379520521759356235992109495185339608508764998958213626144543043478847035125765439648089257596348708949052 true .nil (.node 8035732743722516658322383000429398771635948199596898759649842232730120592371072736843476737721098037471122689304640666481674363792145692684160584703153501131581003007850813356440646855719414784392194713853008099461760511489444881128015006786 true .nil .nil)))))) (.node 23063110528311059321242337181986499002032223242706043474331991181501313500603357872312660128038912818494249392096429107633020003683365 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092473540965910631435 true (.node 4836884158379996202677255 true (.node 19705814087964809139846184777556977661243167879268832220775607733593660335728079718123320845032847222012125917482016 true .nil .nil) (.node 17317381131149715269818690526851408268478493422650451490208756659012717349153902731360220554988571 true .nil (.node 14429699698924548 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139846184777556977661243167879268832220775607733593660335728079718123320845032847222012125917482016 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil)) (.node 16948103161123633956466801270737601277990227895071090903178174471953197597900255927198950027868837461433721709402039398646704686671222034050516377371383460098551514126788268488360772240481198436049848940036361884093653092504610829106270977725841095393359496822500925671517407712371599241589607313676918248601627605347395926008849654441822324651461728 true .nil (.node 400608577748027885938389685553696213240763603041340791091585424064948978062348523097760758658502369368221490504511935245127699499228953084729403478249155140781806489728687325031585973831884967117915663796766942518238137513896344009818701337587602304138590040211027977288837600247269870115589498516102734930296509852172987428007048618969254235963578987759817358641552248812647 true .nil .nil))) (.node 138873420885094823139662470194787890864540167363614069664166441860623143776136431646950043874622410587992221994330005359487246306482980781329295056391930042950082392866475630245428935235701719945101453997010231958776712665255164651633563581165338876947258732275499559491167091798311835301678504388897415839880956085947287108149192551828573 true .nil (.node 3228584729535361064853216158845763505969459228009685133244242738905460527908462435271884534394025324482237396028180137658191431572938607642434898193777792850958137258883644725672333645698339468053538152859925848935926962096114430571042491792280537768637119402251882754999640696377961256066117694520282092421524312370570400469140883683354645670523834805827623990372 true .nil (.node 54311102456232005381753140740725813731005549296870806416294411991272468640762778541679268254556926573126184393824679121632227842678161938125588585753615023843927625218037187648216803070805899403432151935640315924509813279576531207392181888500752090955379420069873361409093368829181576303717133622710721222269559784478968725802206582866776646947614591018029154210244723814 false (.node 157164307480985042201246207281734265900779893037353421471054085492101721838727856919172159566636000464606592744048580407163012811691801485511180584750122 true .nil (.node 19056809630868293225092473540966196802571 true (.node 4836884158379996202677255 true (.node 19705814087964809139988027666661100596402212289444154040885991865243416315653834152171666615836546028659130905922592 true .nil .nil) (.node 17459224020253838204977734937026730088588877554300207470134511093061063119957601538007225543429147 true .nil .nil)) .nil)) (.node 188950995233940107914020585210258699969040701252392327082876745491526314051553308800277689586371019471617095007965759173374991032488697478935783081069718080230079547744165079416948706873486338709861741606373558634262195128629230171966782595938835075037576047203679326294421754515890284154528890112955250537539540858575960017659234004731082669857861526807235412311246952621741275466510244969607586064857984382405661741801145521030734873376358425958937812588011800796395764382174340 true .nil .nil))))) (.node 164200681222432075367824306091017 false (.node 3181467853065892529254259090901460796186792419171892202512 true .nil (.node 2629212232707 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194369900446705793714829822698609223150664232139442186357781 true .nil (.node 11265 true (.node 187117892657617687224707420911087560978408912454670 false (.node 66919930953672687558374661756463072990700556 false (.node 49630105557703215982891991600645190738159345807160620813928861697845490229872355341085726845967952431039490270250913684294110776404216870 true .nil (.node 2407886838734317622278 false (.node 62175988070141233945807369762127914364633290593994104446661226292047024084650845207 false (.node 110719675487109054167981846585562873686232839753216772286147815936913487317578878901215429398607189313407863681660716200556504372888521939960326571303656491 false (.node 13624471065457656100420317388144854657783004308089799064717399285322997630824079344434316430203019979929809450296732893875379098530483256091918555613275577010678355648322998930219970297454809529456681886456844151796226488981173484491115586 true .nil (.node 32324878799875 true .nil .nil)) (.node 5408056322 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233809018678828400055816249190968916725423708840456758771615755441962413838755195602865182 true .nil .nil)) .nil) .nil)) (.node 14864996379651 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 19056809630868293225092473540965910447115 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 157164307501948048767222431532307220664001523187716520297636253720491452895707410033920096772073743629675364356584272546027462406460173061064947734154282 true .nil (.node 183319465614985956486029106346795455943398511687866407940365235912010694753305807296912040740448997804891932688245627855387967005027216074038531969780778 true .nil .nil))) (.node 102910221092762369222930905414551675538555338734218736084677109613248178378264120230491241960815562259107967426100581245015559203 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 2265621179428184073468046129817548472781085549246505892299454277492568546365054017031571653649196472236440744372419287971592062518849984930163491944800142280378326177061598899603897712027979717698183043599643647072105856770210138020606597098679928015645065293830239401566876053694992803986519192983032602112284083033553470414156151449474330073631694058466943113690515759491079647576590177512224911814003703668354504581131274523283159348040119132988596924497656534517737366496836967443187470222483308800736537402387245023280789771047674084921740719175536062586011 true (.node 4836884158379996202677255 true (.node 19705814087964809139925449921470716386435273897584356021333294537668054250642183131072597157975189219906250162048032 true .nil .nil) (.node 899385532635958440905348160941395787997606630391027862248858250824692756 true .nil .nil)) (.node 157912624454952810797757921946102069849099 true (.node 4836884158379996202677255 true (.node 766434888325602046874348707741380190464140694568158223 true (.node 4836884158379996202677255 true (.node 45683079262113693170200970677402654007644765197 true (.node 4836884158379996202677255 true (.node 187117892657617687224707420911087560978408912454670 false (.node 316020438971574792179255170524549835959634796912783667141940929554 false (.node 62175988070141233945807369762127914364633290593994104446661226292047024084650624023 false (.node 110719675487109054167981846585562873686232839753216772286147815936913487317578878901215429398607189313407863681660716200556504372888521939960326571303328811 false (.node 812081758109191423679609143027356544600904244666683618111455397923171379019265135790962960136116741891491976398034864299021905573039248948807630277471278727691075542469203408373592513647962184515993707564881095397247462807963698240 false (.node 33557506 true .nil (.node 378307309121522316082849650500507372340727941025613676733604443729541634051239224352803914866572610867512158395421603674230060247220593699390045752363220122081149809546548327102129422325035492655477521957930088710362199516588355188195750773029808572659459480119318703996824027294376246514757229835029850025130224819760183680198664420970106172825376947152458875703717166810853486109688272210338810480905340487232965839988 true .nil .nil)) (.node 25760238812163 true .nil .nil)) (.node 4216546306 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 430100999613400620626929916148804240927328011849369249905308477725170870486203319015919492064734991092765 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 11737353927683 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208481932619623165163456018840186562288925970266982898257937861928652318546982279256858305481222529600360389144530274704465680517757495774164169355995927579547013461576755 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685687869831588175516751663400699804061273106 true .nil .nil)) .nil) (.node 14958919239718454766198773888557101905732583717308876943298038592007293947489302 false (.node 294877778136523950362576960571099958901875949710557871829255841101291593180418322797330970268991534140445 true .nil (.node 1959324674 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143501437135951727626 true (.node 4836884158379996202677255 true (.node 19705814087964809139925449921470716386435273897584356021333294537668054250642183131072597157975189219906250162048032 true .nil .nil) (.node 899385532635958440905348160941395787997606630391027862248858250824023060 true (.node 4836884158379996202677255 true .nil .nil) (.node 106358603701152772 true .nil .nil))) (.node 11265 true (.node 3619386427930762640889628989419763583307111275688100348809805022996237286421 true (.node 4836884158379996202677255 true (.node 2049 false (.node 52669004477949970684840094681800520457171233107943191597889491986 true (.node 4836884158379996202677255 true .nil .nil) (.node 45763028062530651756948381245490395968058932069935803408396420094497450989783863231976472 true .nil .nil)) .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil) .nil) .nil) .nil))) .nil)
def atlas28Trie_3 : WordTrie := (.node 79262014798973390169418237960 false (.node 157912624454952810797757921946102069849099 false (.node 1025 false (.node 4836884158380047780022279 false (.node 187117892657617695175194166225598654771133476357134 false (.node 143378668057010575946585048799488398093509267381426404776543635479920885431608268097133858135107346367517 false (.node 9367722718774380815103424029453651064680496487089724969021535948408117840322700502465574322182012381237794736264910072475561216407252198804685864 false (.node 4836884158380047780022279 false (.node 1072806076071065990225346738530314921439870310421069036168507860866016086007657210033369809306817779822524196992031 true .nil (.node 226947257629771010997208092171131451117779025669644157356758709364920388036753442896549354606987057466347948578026496602962910648204675657050772662384343698091294594219001496925365775979615360552605587260039038503995 true .nil .nil)) (.node 408961502591388890519688184477795510468050525528763375668515236842678071268373 true .nil (.node 9170322332853016590732295449080726634793656859553188639918207868626609485371674443292635598077445551132 true .nil (.node 844045910050848967624425439432642740819803024530670230556475680453948993405884542675887454412100071261623246134967723077752273045153657321498383606825 true .nil .nil)))) (.node 19056809630868293225092473540965910729739 true (.node 4836884158379996202677255 true (.node 19705814087964809139846184777556977661243167879268832220775607733593660335728079718123320845032847222012125917482016 true .nil .nil) (.node 17317381131149715269818690526851408268478493422650451490208756659012717349153902731360220554988571 true .nil (.node 23158242331405316 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139846184777556977661243167879268832220775607733593660335728079718123320845032847222012125917482016 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 164200681222432075367824306136073 false (.node 3181467853065892529254259090901460796186792419171892202512 true .nil (.node 3557244034051 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194369900446705793714829822698609223150664232139442186357781 true .nil (.node 11265 true (.node 187117892657617687224707420911087560978408912454670 false (.node 66919930953672687558374661756463072990700556 false (.node 49630105557703215982891991600645190738159345807160620813928861697845490229872355341085726845967952431039490270250913684294110776404216870 true .nil (.node 2407886838734318220294 false (.node 1043139981866182632415342536891088638924955477086207393028195872326552005225403851798686745 true .nil (.node 26860044131331 true .nil .nil)) .nil)) (.node 19056809630868293225092473540965910447115 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 157164307501948048767222431532307220664001523187716520297636253720491452895707410033920096772073743629675364356584272546027462406460173061064947734154282 true .nil (.node 183319465614985956486029106346795455943398511687866407940365235912010694753305807296912040740448997804891932688245627855387967005027216074038531969780778 true .nil .nil))) (.node 102910221092762369222930905414551675538555338734218736084677109613248178378264120230491241960815562259107967426100581245015559203 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 390108810722064281096461489724127326682900311519999622886671685980676812123086716390700949400847355037675416483360718618527241710205625288399179387891425648546085749847120814458616106990379109302942746807417964219651944058339959338621703673758350714529615847299035272266 true .nil (.node 9102878922097647025049708888531945872193188838479446913945036712982610136645832233768795958645479441784737556241256838787227907159487408105176488039758206761454998847482757173121186663294622714929388100429810187643868602294832876544610775703258757764290876936312460310848339210586691835290203217 true .nil .nil))) (.node 3258489626798127512682135032684587151907522781104870641695413172504446423426536544113793093168021171458008322245225295924055474421842981434576097802964170232167630041757739341135433896500656212393714940572479370811594099941037364799526267824229799546254103623 true .nil (.node 75516974451816976248160127485679340931683613927191704385390995782162777349391767397795402438737535192673792435617994145531351345003724313930082264051241805019389616160133804465785977834534436347639601824802517034456370074751898598167291221491864291830094010283061564488664060046357582 true .nil (.node 1271837249050315002522428752608716803703935347945901001645285933921040337096036363305804198054567400364702485689644885600406645871950605166280088035404875157749949417325633662939191354728941524866777089765445594820190806119011446629022722139680583949526936380310738730459552876391554015560784 false (.node 9367722718774380815103424029453651064680796048975356660707594824898791574065056315607300736575566424310272807458303589917420626054998852364141608 false (.node 33557506 true .nil (.node 139716131842842967511227122314390729790549531858713033506567929504131441845193186696188011256083388720233684948241347265675452602100756850829122961998318693824667861355284200384865939960043682672382186668577116190587295707960345515842807817269736918558473471811137953843799900482597764978420817 true .nil .nil)) (.node 19056809630868293225092473540966196442123 true (.node 1025 false (.node 1180879921479503852550 true (.node 19705814087964809139988027666661100596402212289444154040885991865243416315653834152171666615836546028659130905922592 true .nil .nil) (.node 113364009465002743119088601152093864165659945978924939545297942392582385746612143819575512443500011021476975395522642164027581724271718830435962986560519537281962768264359422048948645781200315408447652594747896044828179437954294171360573214489858809273491293983815809027160850133934059614325262788433392423670598902566598567242815254047559605967979697005582492986368694738919810625371254107922080452061752087264402234957588061917208419242048862235341228332268865256391163365424641831868523958462760534560419093688395885371659956233053273760405934899037081898094109694883384793765893570827354333938659550134545010847380144531467035699530925199787511725689299967479855022424294774795735972782767921775573514653782689544643949821781608463025104265375481672490909923079044696730545887735351249493391673007797313079199905874918964236131640541088674160091675569209054644796645560158929378745454971479447778273569848755638836341371392581202968402959332151992794882360352028381813062873428766004419599177365956549998205630766089012543298646917695456194674982981982510373 true .nil (.node 2652216835207239433425552836086534268571352210400329508153461814973470244127986271853814047328063962302593940924582399438061621271873143950018531407287099911001690059269431862554181259981094109732260227085017519462773188341294395219431059570529371554576188134043713182963671624740423223489577746682894452518293059653627296763794079067715444433443020074896255521442140270784010128650262553727150649879315604594354002480606305518168975193189625113449117967070821652441426742923753407969720194997950870120907060001650162469761301814976925265623689718532306629191519563679993287570787948454410740664623367749515576431851841143896425046987337285478845592397397969089492883371566138847615023917339224631739833751950681949098238102825766430904569528730305753441883547736692497385950119014334377751345896224343011195206487424750284236982707190492608098256963336966781875080886473788244360967004265408744945523330703102409317220699846528758909569864932354316576550788959442293158762315892440166664665530891651446090313425532143148482403803267319163493259106673870665589265350532470802615856280876 true .nil .nil))) (.node 1040650845781197440920933183254404669319920394080889670260817473713222928044653030515147801 false (.node 33557506 true .nil (.node 8327730407884297818614668984078808414372773877305569261703963846214499583553861778747320846085750384344678220048031047920909679061219504525013146519560736049691907248215925716451760528090219656967055002962178956901269895312806696643996704654081876192001907337375757327306264667330602063 false (.node 51233360587637092854044619933768179577235469818258567794540454986074451589300239436752663484114721386146656195581489376103005627324410970306468989156934863903953540964449460553005697024674233758125783266934052197892760928255457926609521077729454030051087493665522579336586577896706993517966583263111660243512844945226793773484693165683654508460661651978932929341265820775595847509452398696514807925871 true .nil (.node 8579884034 true .nil .nil)) .nil)) .nil)) .nil)) (.node 4360201034049116512112583951308952212004596429246254062222867925274159182925965085111391795921995289243187980012873596076941208291855178610083666049185443195912051243284136519250108883308134165670209487853310654932839981520812512611393252645216758483783938356755701317631710166872958601244485062203162987510843736260045616706893684096805532424366200835634810091770940248160806591663314114463179738222 true .nil (.node 584979702639972279312686155422386768403907929408523020761883538252383663667756766844098521155796511338758681364364046572436718623882649875467045599486835395831715880237867358057669880431687080888713609122067363091660853220104510717542775159210855873076635095860511448222200337001140247345112348680944064500962226599188072894339585945575318253477571822524779945309587653673144516315938271237353631666216705186960825000386946315179324455620339690647411087151159033202048185662814301317 false (.node 2883907789655535089265780480140866075776751953951317896817844582716995551617729679012264484256441213284817007843525081054967927340930876663232556557493282087249410546028735593206881949135292766727875792929252724396654739637554151830385839514427711606451443388249766897100211727384680594772971521461410283621268325185176032475258141924708257973628846953952689298114922672037848442459051119348845 true .nil (.node 7841471490 true .nil .nil)) .nil)))))) (.node 2755494910214190390932386508653700738059 false (.node 53389063396363464730751008838389506767386014212866142547631672338 true .nil (.node 2869822702595 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 91077429329889854603846693721300313139808323806641900665122587526820445974033337367 true .nil (.node 11265 true (.node 45683079262113693170200970677402654007644765197 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 45683079262113694635762323403334462449546953741 false (.node 316020438971574792179255170524549835959634796912783667141941672978 false (.node 1043139981866182632415342536891088638924955477086207393028195872326552005225403920534944793 true .nil (.node 26894420651011 true .nil .nil)) (.node 368612307235798563907685687869831588175516751663400699804061273106 true .nil .nil)) (.node 26381044737875118564181481258096590329513670435696451789953934324927402150799634329640214146063889017605149 true .nil .nil)) .nil) (.node 296258373705296840873995107562692446986780723042409537869533822128834413508340320154624838339610 true .nil .nil)) (.node 163764926238878365530920260207625 false (.node 274104037186243328239102614554472746969910506509 false (.node 17576085217983958146725711856549975806586500985059611310318460530119633268142838644822297708332059 false (.node 33557506 true .nil (.node 118237283588697659029558517575057080722512746914842352447820122813749622172065872209946043587210958301842885622893600 true .nil .nil)) (.node 5441616898 true (.node 17213426691 true .nil .nil) .nil)) (.node 19056809630868293225092473540965911526411 true (.node 4836884158379996202677255 true (.node 1174558048723030635109316395375548461749742500738431943701243861531833430274014456160266449751427604079969310 false (.node 33557506 true .nil (.node 118237283588697659029558517575057080722512746914842352447820122813749622172065872209946043587210958301842885622893600 true .nil .nil)) .nil) (.node 1032196350762231068004291685035908715038209761539128511560485163868231615373724861822141465 false (.node 33557506 true .nil (.node 118237283588697659029558517575057080722512746914842352447820122813749622172065872209946043587210958301842885622893600 true .nil .nil)) (.node 91435961835303940 true .nil .nil))) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 2877693840440579159807836557456504765875577033741 true (.node 4836884158379996202677255 true (.node 12858643671374503870474851200580948133844590605984742227700753 true (.node 4836884158379996202677255 true (.node 766434888325602046874348707741380190464140694568158223 true (.node 4836884158379996202677255 true (.node 45683079262113693170200970677402654007644765197 true (.node 4836884158379996202677255 true (.node 187117892657617687224707420911087560978408912454670 false (.node 316020438971574792179255170524549835959634796912783667141941048338 false (.node 62175988070141233945807369762127914364633290593994104446661226292047024084650804247 false (.node 110719675487109054167981846585562873686232839753216772286147815936913487317578878901215429398607189313407863681660716200556504372888521939960326571303597099 false (.node 13624471065457656100420317388144854657783004308089799064717399285322997630824079344434316430203019979929809450296732893875379098530483256091918555613275577010678355648322998930219970297454809529456681886456844151796226488981173484491115586 true .nil (.node 31225031533571 true .nil .nil)) (.node 5215058946 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233809018678828400055816249190968916725423708840456758771615755441962413838755195602865182 true .nil .nil)) .nil) .nil)) (.node 14383792223235 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 368612307235798563907685687869831588175516751663400699804061273106 true .nil .nil)) .nil) (.node 14958919239718454766198773888557101905732583717308876943298038592007293947577366 false (.node 294877778136523950362576960571099958901875949710557871829255841101291593180418322797330970268991534140445 true .nil (.node 2471173122 true (.node 1025 false (.node 33557506 true .nil (.node 19056809630868293225092479453314971896843 true (.node 4836884158379996202677255 true (.node 19705814087964809139925449921470716386435273897584356021333294537668054250642183131072597157975189219906250162048032 true .nil .nil) .nil) .nil)) .nil) .nil)) .nil)) .nil) .nil) .nil) .nil) .nil) .nil) .nil)) .nil)
def atlas28Trie_4 : WordTrie := (.node 29655440488152542118842473110283285049634480324511310639412571552864682691789846 false (.node 4836884158380047780022279 false (.node 3139317302581666139154461851647313666966655722399545289744 false (.node 7412503404402201907731048486715244023510021426717733550294924878720230326649878 false (.node 143378668057010575946585048799488398093509267381426404776543635479920885431608268097133858135107346367517 false (.node 77153427483294626996888469366345174794832852182442411433146385 false (.node 1761693694416488942088154205858115753059883858372165698931884425819665010946665727191033783337720714279732254 true .nil (.node 11265 true (.node 3619386427930762640889628989419763583307111275688100348809805022996237286421 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949970684840094681800520457171233107943191597889491986 true .nil (.node 45763028062530651756948381245490395968058932069935803408396420094497450989783863231976472 true .nil .nil)) .nil) (.node 408961502591388890519688184477795510468050525528763375668515236842678071268373 true .nil .nil)) .nil) .nil) .nil)) (.node 19056809630868293225092473540965910940683 true (.node 4836884158379996202677255 true (.node 19705814087964809139846184777556977661243167879268832220775607733593660335728079718123320845032847222012125917482016 true .nil .nil) (.node 17317381131149715269818690526851408268478493422650451490208756659012717349153902731360220554988571 true .nil (.node 41600180693271556 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139846184777556977661243167879268832220775607733593660335728079718123320845032847222012125917482016 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 164200681222432075367824306234377 false (.node 3181467853065892529254259090901460796186792419171892202512 true .nil (.node 5688235889667 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194369900446705793714829822698609223150664232139442186357781 true .nil (.node 11265 true (.node 187117892657617687224707420911087560978408912454670 false (.node 12451839294545293323154007861029342573898619837264721241292984174987680148952743926450122847717526264904221940161371574265134328577017660355726232175690282401489673612525538790870066 true .nil (.node 19056809630868293225092473540965910447115 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 157164307501948048767222431532307220664001523187716520297636253720491452895707410033920096772073743629675364356584272546027462406460173061064947734154282 true .nil (.node 183319465614985956486029106346795455943398511687866407940365235912010694753305807296912040740448997804891932688245627855387967005027216074038531969780778 true .nil .nil))) (.node 102910221092762369222930905414551675538555338734218736084677109613248178378264120230491241960815562259107967426100581245015559203 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 2755494910214190390932386508653700795403 false (.node 53389063396363464730751008838389506767386014212866142547631672338 true .nil (.node 4175895540739 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 91077429329889854603846693721300313139808323806641900665122587526820445974033337367 true .nil (.node 11265 true (.node 45683079262113693170200970677402654007644765197 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 4810989767569533635743273483967799337829837996448478408346768575393121821891239899316153127673307390702700727327 true .nil (.node 26381044737875118564181481258096590329513670435696451789953934324927402150799634329640214146063889017605149 true .nil .nil)) .nil) (.node 296258373705296840873995107562692446986780723042409537869533822128834413508340320154624838339610 true .nil .nil)) (.node 163764926238878365530920260207625 false (.node 274104037186243328239102614554472746969911368717 false (.node 17576085217983958146725711856549975806586500985059611310318460530119633268142838644822297708332059 false (.node 33557506 true .nil (.node 118237283588697659029558517575057080722512746914842352447820122813749622172065872209946043587210958301842885622893600 true .nil .nil)) (.node 9620382722 true .nil .nil)) (.node 19056809630868293225092473540965912388619 true (.node 4836884158379996202677255 true (.node 19705814087964809139846184777556977661243167879268832220775607733593660335728079718123320845032847222012125917482016 true .nil .nil) (.node 17317381131149715269818690526851408268478493422650451490208756659012717349153902731360220554988571 true .nil .nil)) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 545771743692539627037820750577152253212403271899998800764769295785010015345081686112279963275023025175119259974229990868707078131344801439707123937274092798582534396816006508580176946 true .nil (.node 12764452496076710885577922135295211633669575073799092527159771424919151825250672959081748973619614043655600346972830039084021453292431964319880515561353017685247438556157554443162442446232681761957127403877433 true .nil (.node 42964568779192707647467559359586589873772208471588386266862172810613975586013329095135460985348052027043297010884652490241017664254607724341721069342628178944823588960108941749907241652762313460250311111180520077802339729557835612999612412655654057892350784058821698523293113943388912466925470692672903148635632228406740665157595189221109534553092054122357610449151734600491822065130922467441059311566126673544676808921917160271196460460912443076587874018430 true .nil (.node 1011723208675926844190802710797345407627402407799277538889256442437995779509331829955136620587774847899296154735214476561801873244365376202953067108454325899448165259955641922229575655981076069420890117341837417985496431290634427863425757279213898857009806939097518780731747906309772171820688473566108872608264690865324908531502022455567054990011235052075338845228727684813475487027945237510020542885228630772376516360811599108623551383232734066682376433491851966107497390479805265029 true .nil .nil))))) (.node 4589632271336262858993154322967644315651805863379372416738663016824042629306112868319373899508953086277963880135571055466623169740184048982361202932283157248177916021572655 true .nil (.node 105712178858292687793097147102760242817084242200439035394769925363966532367599529181899991847287937301767346962396753607420001423940206868707215222133753420958675453824194639157764239549869196325942 true .nil (.node 1783353825157524499199249846729586069163715285158324723572167139236377771034841803074268277237806502725575466914524460812748522258759875870154675982982547589034249914973111325074702194342064330346525099064 false (.node 274104037186243328239102614554472746969918362637 false (.node 685301832332894743817443391914922024172896181265496327509117473078322014893875037476804739299699154701155872738872884824457314009592147465747391636796567468356366372921876534022514003004691329556350624489451067417518380045194980741037741066553712751179383179951313747568190799385989556707373581609485187314046407099814939965548205018379044611355966706368897052770434123459642324932613014706892280769054268528514825513461578920941341195063466835494918068211250935459259528712039780455794430248055676085880392752832538828468742738576137069926532325368880409816251684077983820932393366908521521804447352602908647076234042793416407105831884423596721065130708762754168715514631663660247388909088858865841611461240036586869648518695692502907624227545718274498289623255659462487783147418855767955528932949498040438772787151574011256328938741320571895574923203439892472957343088077774539595938426828820379252266769453928037033311405320942915938801292690555380656136412861287896194758554968117298321963710569599575713091391240320982534643653293937312167505288394831750736046970367948240251381225383372566982116255954707433939908021196045780049401902002480826391083496782765512221778740220710573960371825120291463329348952552141516806977913441928504971794269009400274710109170093729040342762886775628564208655615334469487313175219702977627933225431046050474724207329471595553010657423170069138661781255354439666428869595463942576390904231733372270592466638465971391033255113544334601545325235691908665886611816962727125009062402779309696513309308090227632932521423966140988771969360178770272661983658274266905458003808787636806519694475118882694161928532342014529757155167693 true .nil (.node 17580257067663491174230389633319838213060334392332717125966010849604333278852355180111662615102491 false (.node 33557506 true .nil (.node 16745106196933008329492582728152296099123931893951569830072169471791622225451421602284040631927478776097523232435111395292559707211149644512896781299994152396203567177558298357561771840637857675777079 false (.node 6930721779100020512312207630095281818825995928599819521427109767527087195968014233795331334836334773895901056482830949664706377400881456626025076752985483630346987342548434351352017884105667124599808506921910234526246478678109594817440297055150501393662692843890671974213967089426482569146838924175119258555878891372555555930 true .nil (.node 4829080578 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil)) (.node 19056809630868293225092473540966196206603 true (.node 1025 false (.node 1180879921479503852550 true (.node 19705814087964809139988027666661100596402212289444154040885991865243416315653834152171666615836546028659130905922592 true .nil .nil) (.node 4575745824432652960910131665469415798322202840840537702720325005208036352106256199770134716517674677828116496047216123605247364422453513507261830460072663688231243002434884649715963224436036852462457008627112980943652487354924736032926790096313931405383460870499007673688284739878058664182317863455702261422842558788914457121934842810241977821960070146190137101953542799319363696064671909239962225126094384001332658020358966516977255326788927759276240968796922510638444308302441038838939808530052976041779852613756000192650945026125854998843266428065794949513919134642486987377844318912277996365336274811793302116727267456491859502940414733834228895332179540531769792052105263124836221112136862393537 true .nil (.node 107778738599755971851410142923008384414063779684080245783186158479130928203617511862087056542154259491855526371922090976913317539976550872346227983484839317672188409932741144396730349106761682937326382581137999918843435965247231983754780321451234875478796263556887221831521411761623530508363252305265218283490475710865593616785694236943331840382878283817755841861073040442791057166373579299430572283075278337512809230931467770727926420988294118748168750595885835067789669808747272056611147845909941245133052464575896531414277344563336995596270603128788426204712232336989729944320138987880661166263373396886519079405222714177926088725734363090997620188668122801790539444747742057918747464805474095142812552066295957493492233416 true .nil (.node 179790899214433685246933232496565667783313681938011334193569726646557939259117577778648571746065272225387101735688343847652372644604805545376550444839938802395518792970866528612467672235717769776143856023651326652255287261991917853209547826201523209077260177576856288923451179932784193468965154144881401298300823391893205447133820676621018455999371279147741973027251175726599769621957203099441550879849410526337192309576035903296028475600178595929213554122171798521415196863949035956222861973968539401138974645431795996871485198654236140499783899479431647349967984528772459032306912705303135618366233025609353839638276806892179733486493010104173788811895330685841343178262891415075696604224363380426123472668660822557583843052717087851780913408062851264305097162702012637106448273896838698141958564985933843301028226051788778535271185449571649591115259167770985098139283627764889440996756959127959148358549958454064268003873510598454676310734559026594301291145547472521725862835598363561327008270757222222164946408304416218076089722639181418853155579892032489185752719868003371361488292829055544186492354063193083188 true .nil .nil)))) (.node 1040650845781197440920933183254404669319920394080889670260817473713222928044653030515147801 false (.node 33557506 true .nil (.node 16745106196933008329492582728152296099123931893951569830072169471791622225451421602284040631927478776097523232435111395292559707211149644512896781299994152396203567177558298357561771840637857499853879 false (.node 100372055886208397918217107686711961987576477124063093726496745344421824933417374227368696074486328080215162867108541434725251556736534983555998512995686996416232263292885329904539103620543464149433186067285144232860119144975909601948999108184424565953153278121029365807398321850532146028963018770751332778271312983 true .nil (.node 5961878530 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil)) .nil)) (.node 6121162057139009655058911699872342033666285690492690885924634954396475800702885268447233916075925834774140601258528354025039986424362121382468519280578386694461089984949454359997165510245351955733368112502400728327502800031944422746804151285195335435254565575228984675772860171938492526933499471405307553818610774 true .nil (.node 4480694302422158193701178095555396521272971097109777489017691732450237522777172925247460402843048722032181061365532882406154857099146064002599165345512538422843600130396577431090982549506010029615005126660351675352231212544901600034868668037228210875058369141626045320256444543929133495246858114137926648797518564899259312424914305902727520238807765787275184986344840439233032317519515918633766776064901031496734435889673199416502646456080714204433037999562899943201923020643313686918768951682194423266608831474261953355522952829555085707913678698789362061918680464288397542582284828973939745763937797857092943036008218541173304739106812052500896018246095782155475461022034169898671025379740262290184866299185012937287369286585259546660652281626226371136072676805070106943873635035669073114 true .nil .nil)))))) .nil)
def atlas28Trie_5 : WordTrie := (.node 79262014798973390169418237960 false (.node 2877693840440579159807836557456504765875577033741 false (.node 1025 false (.node 801882963060803493467227312768091643063754150968417639792196869117556303616792670591129127467149983061071236549944790702354140599434485646225610074889972183197305190767716964206143740772745424026869892503657749249989422214502833849488731858051653750886450925094806701398956794686732523196879431102941283218169673192673292614409888579796791337815981239506510152726663383244959220329595889658119277 false (.node 7608598163853860115791592342506908931746384194900395964282944372333936435364992812497034942681837216825079501151342896789241012506195052574529250579663592970036898862 true .nil (.node 5374491650 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233809018678828400055816249190968916725423708840456758771615755441962413838755195602865182 true .nil .nil)) .nil) .nil)) (.node 1482566432040435522578431272941222964021058319090522327082674846231150652726171380761660545488239332138387192789281783874693262763657695948115200248679356412997385242570453852315034886588406506052228257370575219703001485091961778981237290796394948537824666911215874395535415573734468862156558865949333246871809507277559912562459506050575218476884277799679568821234045333311281185235486390568943691485102057943336977689794828803583181238443278136003667288089707593871356539987034498181 true .nil .nil)) (.node 46318736276358202906892767470675078442349929485 false (.node 53453344056684693998520885869726896110704936549027779803873281042 false (.node 33557506 true .nil (.node 206212958211 false (.node 545771743692539627037820750577152253212403271899998800764769295785010015345081686112279963275023025175119259974229990868707078131344801439707123937274092798582534396816006508580176946 true .nil (.node 12764452496076710885577922135295211633669575073799092527159771424919151825250672959081748973619614043655600346972830039084021453292431964319880515561353017685247438556157554443162442446232681761957127403877433 true .nil .nil)) .nil)) (.node 3247888913411 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 91077429329889854603910974381621542407578200837979290008441509862982083230274946071 false (.node 33557506 true .nil (.node 206212958211 false (.node 545771743692539627037820750577152253212403271899998800764769295785010015345081686112279963275023025175119259974229990868707078131344801439707123937274092798582534396816006508580176946 true .nil (.node 12764452496076710885577922135295211633669575073799092527159771424919151825250672959081748973619614043655600346972830039084021453292431964319880515561353017685247438556157554443162442446232681761957127403877433 true .nil .nil)) .nil)) (.node 11265 true (.node 766434888325602046874348707741380190464140694568158223 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 11153095522976976335819655018809643396873228 true (.node 4836884158379996202677255 true (.node 19705814087964809139775263323555774701877699473229171812382493470698254007570496545606449280570131127794016695880736 true .nil .nil) (.node 163764926238878365530920260207625 false (.node 274104037186243328239102614554472746969911372813 false (.node 294877778136523950362576960571099958901875949710557871829255841101291593180418322797330970268991534140445 true .nil (.node 9645554690 true .nil .nil)) (.node 19056809630868293225092473540965912392715 true (.node 4836884158379996202677255 true (.node 19705814087964809139846184777556977661243167879268832220775607733593660335728079718123320845032847222012125917482016 true .nil .nil) (.node 17317381131149715269818690526851408268478493422650451490208756659012717349153902731360220554988571 true .nil .nil)) .nil)) .nil)) (.node 8474859710879986455415522837155760458262543307384649984454847945808484827161385423043359070137678053765152857394945985569 true .nil .nil)) .nil) (.node 91609505335983078853044968906129933424628203189769364852804853866381875749779038226180113202448142853986061342 true .nil .nil)) (.node 164200681222432075367824307031049 false (.node 189630261246317179754630273038235950242685819814926 false (.node 33557506 true .nil (.node 33280836645509158210294504037670713542860721000114304203162131838917394166571825698432376127657012717035906143312078842800061287460 true .nil .nil)) (.node 22357609397251 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 55942168847270576020996466777138599397712330617568525327 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949970684840094681800520457171233107943191597889491986 true (.node 4836884158379996202677255 true (.node 12858643671374503870474851200580948133844590605984742227700753 true (.node 4836884158379996202677255 true (.node 766434888325602046874348707741380190464140694568158223 true (.node 4836884158379996202677255 true (.node 45683079262113693170200970677402654007644765197 true (.node 4836884158379996202677255 true (.node 187117892657617687224707420911087560978408912454670 false (.node 316020438971574792179255170524549835959634796912783667141941681170 false (.node 1043139981866182632415342536891088638924955477086207393028195872326552005225404229864887321 true .nil (.node 27066294862851 true .nil .nil)) (.node 368612307235798563907685687869831588175516751663400699804061273106 true .nil .nil)) .nil) (.node 163764926238878365530920260207625 false (.node 274104037186243328239102614554472746969910514701 false (.node 294877778136523950362576960571099958901875949710557871829255841101291593180418322797330970268991534140445 true .nil (.node 5475181570 true (.node 17213426691 true .nil .nil) .nil)) (.node 19056809630868293225092473540965911534603 true (.node 4836884158379996202677255 true (.node 19705814087964809139846184777556977661243167879268832220775607733593660335728079718123320845032847222012125917482016 true .nil .nil) (.node 17317381131149715269818690526851408268478493422650451490208756659012717349153902731360220554988571 true .nil (.node 91999083662937092 true .nil .nil))) .nil)) .nil)) .nil) (.node 164200681222432075367824306553865 false (.node 3181467853065892529254259090901460796186792419171892202512 true .nil (.node 12287252407299 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194369900446705793714829822698609223150664232139442186357781 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) (.node 2755494910214190390932386508653700996107 false (.node 53389063396363464730751008838389506767386014212866142547631672338 true .nil (.node 8369092637699 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 91077429329889854603846693721300313139808323806641900665122587526820445974033337367 true .nil (.node 11265 true (.node 45683079262113693170200970677402654007644765197 true (.node 1025 false (.node 1180879921479503852550 true (.node 1200652336124791732508921779652765104017354944889856387143599420091031914708103856061489713338448240533572638 true .nil .nil) (.node 296258373705296840873995107562692446986780723042409537869533822128834413508340320154624838339610 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) (.node 46318736276358202906892767470675078442350048269 false (.node 896798299161315355107088582747755997058856632749333651770019672401906708 true .nil (.node 5756972147715 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346898408861970931047225099512350159551998265034337380814484300509269199897 true .nil (.node 11265 true (.node 766434888325602046874348707741380190464140694568158223 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 11153095522976976335819655018809643396873228 true (.node 4836884158379996202677255 true .nil .nil) (.node 8474859710879986455415522837155760458262543307384649984454847945808484827161385423043359070137678053765152857394945985569 true .nil .nil)) .nil) (.node 91609505335983078853044968906129933424628203189769364852804853866381875749779038226180113202448142853986061342 true .nil .nil)) (.node 1030704381053003546048467729142513500229307447427604717176001353806360289032600742751374361 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 45763028062530651756948381245490395968058932069935803408396420094497450989783863231976472 true .nil (.node 1072806076071065990225346738530314921439870310421069036168507860866016086007657210033369809306817779822524196992031 true .nil .nil))) .nil) (.node 408961502591388890519688184477795510468050525528763375668515236842678071268373 true .nil (.node 9170322332853016590732295449080726634793656859553188639918207868626609485371674443292635598077445551132 true .nil (.node 155026749859285872208244059223439020702574137837059669236007641230614355196286810680115109902902134938827490334 false (.node 9367722718774380815103424029453651064680782470522857207769568320404965627871620203131473751512761093126348214470084560191689254485195893246002216 false (.node 33557506 true .nil (.node 2006916294118171313045363811597085741683291777082651517289578210127694043434324683116142353560522367583261 false (.node 813976505722792823835526263067454190973422401716320632058288863812150302237206460640654987756726622948738957211356389349895140799175303102160194808857874348596521346193621270365960287993724098377680749822352141836230729797845029952 true (.node 17213426691 true .nil .nil) (.node 3352232962 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 215732242341683068328020960790838845909554326613432523040426771485715 true .nil .nil) .nil)) .nil) .nil)) .nil)) (.node 19056809630868293225092473540966196044811 true (.node 1025 false (.node 1180879921479503852550 true (.node 19705814087964809139988027666661100596402212289444154040885991865243416315653834152171666615836546028659130905922592 true .nil .nil) (.node 202203018907607038947359862913478521917789696493238463083130174197435419541732058647220362034488003006872091913491145168429080779482697139163588602330239669484960348457204406946141633200334370571758676408442827717937096029992638179486702020157087384904226280618597586069504742975708429011877312797292678704293578220927608160419163261774922321586808020056804113973974678931670593371296346564171511590317935941784146298158082835037712996662038500706766442022667769078059090785901956681964177650496616835660745480585991495305545430141986088259428449678990542359230752414885732959300876675411912350948171271682194985675423898063191356734895653274022858228009088497240375428651143467654501729651239696032644193605010250741501699190145689834493401569654595718207822428896237807259774487481992954117575703807952288348325508534292991338950401286796545173571090681282234068041521783037322813637819530725358786736646023947566925541924728936154849326940370592115633732722855661789852960738965895966428533575482866447573116622517597242227213724813654118771136945458694164597056384586127572605167261532836740073205391337999506272611085658447127227559457669534380712712900144322760736438107853376992051937430878828959705622589912971611426034623471404375088386516317946797541105079972215043822338406884481900223997726498302514002683248399856841285474618909396340 true .nil (.node 150317140232055803826380902609817409679027195852217991488296856813448220167937245328615153082343479137529920028984901843738189926996896564216076914802336034766419766854996558698542948574878153807591163351195019259071814340169152824137112959726936298751291755564786514831744063840374243605335536405803251339203691181777024948849339105672924803814038412794329365065759976647661417411048802182740351892428562892996899196392946654798952177903206571483898182747658424928460066033541439857980786891520729357664559307708755333249745276634396802464465791203950876759374193690783661887529324383877804728917006268349794218627793074838823274415209643592793737732780496068275916303793830757367883336228424804107379698294617202808859922165410938809998689779570872542506291355047185821768703073998420427468306504612494420979645109388529894262372814057098736933241939473086419273258025695998827039834245930813570897892711620725954916315718420665906471838210202679211839908417964297979570792305153414662602305298575927872264988849098154691586808943846098110772173225791758021764725386618773862823102208352258138541671831202248503389836138808506898203838170197634172854306090232255417324550714494599243933844118611670968838119542937007361141635936945728487961404925988717830568962927343575664120044037960796162645765519164562522303001450616924903972758358601149901271309177456209417978079123390448690560208006978099040088476534998569508013257652375084577377331458325485817017734297557216262970411771243845203811997708219177505460261425684731435880010263151793082799258573956391668994038563130854559924913521761650730396306425418318836472335141830776027630544957535254167884753349558199863727360337701591335745938547698374145326853254107579507775146083956421183779321523382552669104756489236232934271225326 true .nil .nil))) (.node 1040650845781197440920933183254404669319920394080889670260817473713222928044653030515147801 false (.node 33557506 true .nil (.node 2006916294118171313045363811597085741683291777082651517289578210127694043434324683116142353560522267079709 false (.node 11811823195581734867756373207447201959381277594216005614825053534198713593097378554354781810071203440523148637288148365833014946819749555900001397693556293190722142579557009025334007137005939876334677527172934470171888701 true .nil (.node 4107459586 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) .nil)) .nil)) (.node 515767360748864879959937838628690505975861946809695516091445810747938271652584554731286126090283452639557175295012379520521759356235992109495185339608508764998958213626144543043478847035125765439648089257596348708949052 true .nil (.node 22195034550620074863198246670757933590450796069613207249719832755712090551319215271051797445659445680845827247168585500297645671539442973592773245333951108157000880318737397730202404062685686980902618410475407487405725363051924394703979467321668493614207798160597349563092493070903239488715266772094479745066400967933072174870911067749664587908743540340940846135270231586437841359197939213534397472472712301631020914061976945967501079247777580197218628901440844305479800998222364193356179625400142759650498627545061230020062006176647403031368350471981199461286459128643435111596988394262880103798909472456969594847240800002820395796401702848849317378838894689189301005062580224948747371710 false (.node 33557506 true .nil (.node 378307309121522316082849650500507372340727562993067566364745239187302654265223171768428060842386432342178245593758838919104322984947174460164053886330679121834796488807238386042097269329235245783926252254338039585158816217857284429645817967751096285204931438885629408504990963019929214178470609075059781898891050775770614636487294579826204018341291175281970646980012313493168004403647243259990388818521508567030412872820 true .nil .nil)) .nil)))))) .nil) .nil)) .nil)
def atlas28Trie_6 : WordTrie := (.node 79262014798973390169418237960 false (.node 55942168847270576020996466777138599397712330617568525327 false (.node 752406491335671169970667979036012193867446982880683712169951072053051103277537542706552187808890410593279331566212575876021782751941698073458278420039808609090754278435584777527946536202824250690966839980525306266156813596649378269220210706715253582275930703067683319519194998617378213644557301114932308 false (.node 110719675487109054167981846585562873686232839753216772286147815936913487317578878901215429398607189313407863681660716200556504372888521939960326571303128107 false (.node 1244511673120867236218058485607402155475561534845621834499359496864706466681863772108813134439368886067376126115448569978646463689268991463801669455802730326819844795427503031076118072179974063024236075327299390750420680899230066197204015847002809068222004811292127542100885400650970191 true .nil (.node 22082655968259 true (.node 17213426691 true .nil .nil) .nil)) (.node 3612365826 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525206680068302407319982529392800882453042774064849070935619075239653557066007579 false (.node 33557506 true .nil (.node 19056809630868293225092479453314973105163 true .nil .nil)) (.node 11265 true (.node 215732242341683068328020960790838845909554326613432523040426771485715 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 778034804403389041417746412114496435330395924622173199 false (.node 897877118277168054936973359237282146216824738752849745887079172921099284 false (.node 33557506 true .nil (.node 206212958211 false (.node 45763028062530651756948381245490395968058932069935803408396420094497450989783863231976472 true .nil (.node 1072806076071065990225346738530314921439870310421069036168507860866016086007657210033369809306817779822524196992031 true .nil .nil)) .nil)) (.node 4244631798787 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346899487681086783747054984288839685701156233140340896908601360009788392473 false (.node 33557506 true .nil (.node 206212958211 false (.node 45763028062530651756948381245490395968058932069935803408396420094497450989783863231976472 true .nil (.node 1072806076071065990225346738530314921439870310421069036168507860866016086007657210033369809306817779822524196992031 true .nil .nil)) .nil)) (.node 11265 true (.node 12858643671374503870474851200580948133844590605984742227700753 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 187117892657617695175194166225598654771133476357134 true (.node 4836884158379996202677255 true (.node 45683079262113693170200970677402654007644765197 true (.node 4836884158379996202677255 true .nil .nil) .nil) (.node 1030704381053003546048467729155369004583379369631940413914730654626537912982863085433785369 true .nil .nil)) (.node 2794379826468930010527611457256502298260104297067868438979521876864596431116604052958549674273720952196950416360754402951721358788135973 true .nil .nil)) .nil) (.node 28099882767930877966935918569826410377444102494903417112493029882469638353436824820973178052050812270176829566781741632326690 true .nil (.node 587798819702831822745916746223728223756674345627562482716352912656351504915451211070052184405995937533703595595054297067850524956847780685827829829470158435189256833561242549531178722803253597959202849347807041754171 true .nil .nil))) (.node 2755494910214190390932386508653702198283 false (.node 3182236158631054444953859379195541546784997833541997822992 false (.node 33557506 true .nil (.node 9367722720114755948896713795444392693955373936012240129594778636454444712017783751600218021249858093984632824234804440181495815911936533454654504 true .nil .nil)) (.node 32840434297859 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 2931756424671518241766158369800 false (.node 66919930953672687558374661756463072990702604 false (.node 1025 false (.node 13506656456356158742682506587923084896634667196087387039936165981469302325347704079046688895404954844773437427880864053451877657040885292349263557790226511967927352071026351165873261438455254656032993917387560522186383391445126139566666046721527268678318369639617236066335972855955930589323016357273573315167533369892955526359895769106940890650512754249132419624778112860387014757888566150002787719605319637943176239589105683514346983946906373548338129439870 false (.node 15682265538673861470728014624851464350018875563534420007621930812737883007240172418055633257633273800733832174029268736992853221559619661518769182400839388407714739062771051710247632707678828657654818362808672669699007795120934909240173885587175850378431559 false (.node 6899116117824172993949663133892142670800675648872860960032490807209260444109661207412511153365138312028791231496999487104397416779946438718656319928532289513908868040794621124972045132106333089747653950616157626752591152467933850165232392481742236679063608173868968032920902585554626022115575896936825456855398676908835079258 false (.node 33557506 true .nil (.node 1037720416986078872551991211385750896032727100367678504810843275035300522260881601283217877975262550567972724703990785481899524120591682622253210482378689444841871265293397477037452334437893368777348234382521575947494283040170762416917841225751743714979307959504766628081070522646621776962291234210516776436690043100059979454647502976632078497572064154390017037507270809139243912269056648319718744085121628796587338604436899991463854357946268215511825792303000393181868085837973108708108033629827884670388971604265442125409930716281204263754050905901906478710276203141428870916111006004933363008798113992738021382318559566065851427225250803402894156434800784376533551795071577738683521212163409539919671931378948194558807240 true .nil .nil)) (.node 1481729 true (.node 17213426691 true .nil .nil) .nil)) (.node 4040332290 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525159635114932085669630835290469796380409573141857541069337274777981974426422299 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 664106329939472653988964043639021256792125225308889462935997994893054273973282878968727418290134924815905072282295159365383853708784779667695890878730104716626122554840130190740919187403714863558320123664415531042032652832647263686774568519370660158124051231311203296285057109620748891690332701785227440021007186006294632084642984157691328691322014458074543116986661471620227040160315086471122694606197154520780470028662637819971733805578564585188578472732966130260214702508725895321588045680116091251682861314947769350541182766139578086503401275422538249711452797176340922578639876924335443959712435353886409155830702938544333717852805433143500347281598194157754816581548365834259631210088116375788661301235145749857241292245961930 false (.node 7943175942211982767718433987361842284306160954144700295590713204721494339471906576318297129550253502905440334913113027472681893242342410024276930804795344748056948771962947354484597260692824416207889191748761023615868589570291321496288036497495275145339379197330370510731723395299611790190291609062530008955129302208464494581632266312233958495 false (.node 3521526885163036661358619877963058760495916780962971987901880197317336232085986209571408560876851130240842619768817092892029883608806677563465440064122995726831518070490258721073560112994974052727467412985971578314008090553539349623354925845079623022519612229395748190792308339568806586564590250038811236605841152729476208018267212353007707505532074199752686231401664226935148313194385681138710121341961765915762 true .nil (.node 2120705 true .nil .nil)) (.node 5894751234 true (.node 17213426691 true .nil .nil) .nil)) (.node 116866992279433901180243428925428513363597734665451002764501482123343644960955481581900211535094991064259748498382424979595935812336000089248136451192242570046925416991100171109843182051923233424507619498699691355827382333296842333280163381347631868124162276075664240000437264982731856273571258174639245548663010802233265439568110821189125625062193192579246385963651965452644288624895237283377196517795136982191208724938352978881075825032710312250112749475422518685502430265766766900163753106407501089271979717597581042154859857531077676603983021340117051983681626597679593910091312268627941846497589988367509792726971957125804838628268665059912305773390801879285108499821366661329357100918760586681819893489884495186054344876583452910301942175372883797526006760788951451896125008893403741050973655046036207757364187998638252248816701318417448770147314287726689835203376256757212143994058409796444087622239755483864051563252977532639807172432760657297181347254768224189809467969381816284372242 true .nil .nil))) (.node 2407886838734317229062 false (.node 62175988070141233945807369762127914364633290593994104446661226292047024084650251287 false (.node 110719675487109054167981846585562873686232839753216772286147815936913487317578878901215429398607189313407863681660716200556504372888521939960326571302763563 false (.node 812081758109191423679609143027356544600904244666683618111455397923171379019265135790962960136116741891491976398034864299021905573039248948807630277471278727691075542469203408373592513647962184515993707564881095397247462807963698240 false (.node 33557506 true .nil (.node 319720211447957622988713147763827176975514180621 false (.node 38121984695026961249067982472161600308181362697000796650837446705206150528672437933063822791294255407087305879212950158711984144347377974202279569861017071485763409232142457490688099136423035355245722390936206405773588907830537236065291495255935609242561483352732549646483210465203323085338914309953417203755185682039968694930698011242667698957038981167411594527845 false (.node 33557506 true .nil (.node 33670468160340089643965686465747612458740789735139494358294988180205710548611047022771073352433251150500974951455 true .nil .nil)) (.node 6347858946 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 14486896616451 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 22526217161299963791966717498103176213313791332020968840445588736850040512026907832682590111267418808247436241375191333594878665307572879074439576412517344995093470455577843091013860385557629751580401340461587885922258625591141361732948913042883190521334855 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 2412430338 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525206680068302407319982529392800882453042774064849070935619075239653557066007579 false (.node 33557506 true .nil (.node 19056809630868293225092479453314972167179 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068328020960790838845909554326613432523040426771485715 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666139154461851647313666966655722399545289744 true .nil (.node 1080699447405763645003629887402885773663210815513784373850534739297265750065015365745713815536329020877512700359094220792463788962066551686397811493929 true .nil .nil)) .nil) (.node 10142376021624998396007096115659074000415708669464558967436300079076249596736634872982470352927813706349635391671871793801152811698078354470 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 6856743912451 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525275441347575314037453994239632328903314371127081752172967786834990134073732123 false (.node 253519224300500615295157246973977844548898115694956716435377781135558265508608302124056 true .nil (.node 26035209020419 true .nil .nil)) (.node 11265 true (.node 1018766710508675825333884673343229592760491992127315280277979919640479700022304911143207961 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258033608780928631274855923834751776097908252629194367349249968368973017501790122187729112369125239768007092233743410481523653806771238842313194119508295237882629956428712153828500212824669782079841220803985825448842967662910371753904573512 true .nil .nil)) (.node 601005376239190721358106859392398022734648209816540938943458246721362400711516704744019162875765505822524468668933596129502532799781371169333875823566924576898751000834689245721770520283297762407922089316440632300736746720477271031811137 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 21971005632626924747686725131859606801922854478225470391312 false (.node 33557506 true .nil (.node 67703388249882910177363975 false (.node 798873171714378782484105425646437031836152506266171509265288614725489474273348944155128015590072108833368796088240801157121248147931574168164006418676794072867314725147081945352968531552118271473514595729913576878119521042794252959405082142968350698536505325010692640386123 false (.node 522487707832232663970222602166269304009115707004716063305694638454064295704718442551921009337508180204935233889324865284054454999797355856852173737421610893334029176292531946545 false (.node 12108329322781276373837038450987520404239503638879917257859744254127571146235306542309549846232986487123968067824465846715934481708614711370632840985098525212309531373137138481721793479039906899295568968996287893122941477625555305595356603484087597256799600924173779356988334396569491152951153946324996952775749989365305888761237714590354279472871287180957255979800540254528691211124276074714186042096554614408583895666638592876091143286774849708841736798590417293840738154857707545295169953838553251042828101387539745152929552627737667944285329596578073334677733689918491807 true .nil (.node 6112912386 true (.node 17213426691 true .nil .nil) .nil)) (.node 16755419696131 true (.node 17213426691 true .nil .nil) .nil)) (.node 666575735681269183206352182905887680092826016968803961837433947759577492218897394995670661809171332116446108702860383069657820621621422293133481017077921485824398112787116254315257704572084262879301654461832099861862602079542704468179903460380482779419929364376072499389739656779349519830060041555180747459888328327031038639278124149803057459795252953833471753881546675458382628935882694680826848598026932652330946513958524792140807111156265869805677892575139300771828162597540979455212329865479662354944723985891043843249400438457704003316623676764678117339573843529039239499479752868621854586271984282088011250048065411086445941704429209771597171996146303700188276256433718544772913588231727522029941707360920526151453387365235914 true .nil .nil)) .nil)) .nil)) .nil)) .nil)
def atlas28Trie_7 : WordTrie := (.node 68748838915 false (.node 576601524159907845 false (.node 15962000246766276113699410569936530083864681953218383188055150175454227 false (.node 225506290985965878600047669669960281337304367617912622771873713212744772616223517183585155604653374856056988586316534743379699748767122388318464451454773289194284034905698919405073172290004363953913783221525641591226872956615279584462012989673824229594352080605573826816272828645458770507762103619703039389299473616432302839671383181883947923649846978958221434403270468902674120993724095975640435159540627218267678993769660430384398662594760459345064684709059540081969427170262242189631733961392787294278356339854 true .nil (.node 809310708884314855076055314029446907578180177981705778035666181405737934118262145111427303760723863985727065394802261679873314473058815103371907761228873715158224104865819979786402673089232696244482653007165479040135861695678420338270891628157724729089622094025910510273335035336222280964294483218891113182427454603099387568149766401872572729516322367370821580259253940586837150258466201374349567062361651807430323308257015909547595159786540602711164 false (.node 934735866706005422516346849492279550434283945771123171306963611408345878555784965637662008859710323854317198635892196714452101085163334698603700542499982619745417777465048534288861316900183478454042575526765555950926767401232082460993879275250048069 false (.node 6900686185358001374157659955966527623114127766492409256814257023281661417198810703789200128328197722219400062393661913966346236929229514732492049111747807356032310385030786494868789870023386255014218561116379475329647847523684805808466988388740381541475249311230354810187802254559266650920251444387548487122062103334596119642 true .nil (.node 30468890727427 true .nil .nil)) (.node 5072413698 true (.node 1025 false (.node 33557506 true .nil (.node 489969798368694168223965658509462117924779583355370055555753025408971329361729544076844933627590478876 true .nil .nil)) .nil) .nil)) (.node 39731009941176723432919513160341243749429346142339942564811345801328271163636290728787819254944999940183526796273015920499433316088999646492807925765390484680199510621256605047896963630442873411136964229454523316732800130816859273205989805482654737199540696404938250743731239842137665738466980550001904216998119850577773966746218451845828143346026715864746079080197016922139086063854854981948545491577800074358638913271339225300598568389193169463019245420289066516747937975691792416997680381255733273436721648081366657838235067682986430016026542006783606723017245478240590401525656891327264703607196225077233767256799682773539620561828484546830017000942857297618787493359803458566784738403975337100299451712411052086320841928 false (.node 181797731104259656032020043425866113789564709063440402524993418231427454386102856502311760968940736791157030618515607666255209656559902751962181719105884222645119626589256236030110695795983918874267882935944994697536169282801802296688977457570335827246732039600931849605680957198093688459876500964089119787099070893837738075167696202194043331051956425310103875305900028036991257870701882615888933722895899884894325071418441935642585088849237346279066847718141876921366435442670342785397500328133346840374510594095801966109023300695271310549888198603319414708529553501269936551588476299879202826977783977698593511225006685497758888244133949786846515979483388230439691392193608611437458813207170554850854802417468294389081885545388174934543565 true .nil (.node 7270867970 true .nil .nil)) .nil))) (.node 428111728501819298913674867122402633262293897771285981066725609017522340414405813416266279521914661925708500043807 false (.node 236854479563770390664909788830526991923122664278222204620213174378708060915388082819737843017503913380908179114851738706506764151506732442095849242324701637496758877230497110512952439096105443969870903 false (.node 522487707832232663970222602166269304009115707004716063305694638454064295704718442551921009337508180204935233889324865284054454999797355856852173737421610893334029176292531692593 false (.node 934735866706005422516346849492279550434283945771123171306963611408345878555784965637662008859710323854317198635892196714452101085163334698603700542499982619745417777465048534288861316900183478454042575526765555950926767401232082460993879275250025541 false (.node 6900686185358001374157659955966527623114127766492409256814257023281661417198810703789200128328197722219400062393661913966346236929229514732492049111747807356032310385030786494868789870023386255014218561116379475329647847523684805808466988388740381541475249311230354810187802254559266650920251444387548487122062103334596119642 true .nil (.node 30193937292291 true .nil .nil)) (.node 4954950658 true (.node 1025 false (.node 33557506 true .nil (.node 489969798368694168223965658509462117924779583355370055555753025408971329361729544076844933627590478876 true .nil .nil)) .nil) .nil)) (.node 13627643034627 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 21484981312501292184586912232787913173830880959837811204535952109827251937815757515344992443729106750503204263769427681921346880706034078134506469290855658175967278161286208976550036094901841260593930962785793261080691567406097366821008155468429308119296051739502264628764880097670899321830838301890753131271808650471545291995833251785275368800102361478539752166291287131084083376449027179 false (.node 262920356736535382124800935744873762454703793145409531700702970642784176842324860052454739773101894158571865382230809942808113941203982894505723163635065708411696208837094816404427935057162952245800798858133761376545327597658423531327813733989565658989848081845321 false (.node 181797731104259656032020043425866113789564709063440402524993418231427454386102856502311760968940736791157030618515607666255209656559902751962181719105884222645119626589256236030110695795983918874267882935944994697536169282801802296688977457570335827246732039600931849605680957198093688459876500964089119787099070893837738075167696193543630984288856830303784000333502672341509477993474127000447207826527875670983571023217176033208416166398645927257539460154689608660671392688777507691861144297598236688899967326699073963995555959164822659237182828072715685500480818885114649018452572611466068012563116111461581807817279242222570499858332256905268649920506305737374711415725274874158598679052681086982338269729786381946222656696606360485235917 true .nil (.node 7153404930 true .nil .nil)) (.node 19676811406339 true (.node 17213426691 true .nil .nil) .nil)) (.node 506685709511210674551744620496361249711595682944586557652755755530142135597935876369458040130274642198799068926515122452360369880434274081532971988401207525399399784903499171607104083997267322876014906851532291413614867773378992606511705703793266558972361880865016626803492124034940014403136572157468235943751458357107188273829033856361033725291693179968853353879521304344940772324422431097627990342814160632546507449283535045037611955837304550155293214688926876809115628549704196847868735908666496254832907282046229211905201167541847766838468697106617250594987719191315614 true .nil (.node 4153260302291857183412874929577872828898248712517971052658692070630283700093108429162941084942274727951498410646036130911300984964903628341537753457452666590312736120509427947115880073751803839731405139163811780985652760196476731023284558137150030589170164956834743270928369395972374169815362080494014047826076438648400657005426091457160595729528012945816854984369923645102595492983478232159265197151080621047100464470479818814900568971846595698795123957195643972625223376223206514325713969162971964141836647268618747589776 true (.node 4836884158379996202677255 true .nil .nil) .nil)))) .nil)) (.node 151149745815338610657286 false (.node 2491756493827 false (.node 2407886838734317128710 false (.node 1043139981866182632415342536891088638924955477086207393028195872326552005225376837081173017 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525206680068302407319982529392800882453042774064849070935619075239653557066007579 false (.node 33557506 true .nil (.node 19056809630868293225092479453314971530251 true (.node 4836884158379996202677255 true .nil (.node 103261519712138244 true .nil .nil)) .nil)) (.node 11265 true (.node 215732242341683068328020960790838845909554326613432523040426771485715 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666139154461851647313666966655722399545289744 true (.node 4836884158379996202677255 true (.node 766434888325602046874348707741380190464140694568158223 true .nil .nil) .nil) (.node 1080699447405763645003629887402885773663210815513784373850534739297265750065015365745713815536329020877512700359094220792463788962066551686397811493929 true .nil (.node 545771743692539627037820750577152253212403271899998800764769295785010015345081686112279963275023025175119259974229990868707078131344801439707123937274092798582534396816006508580176946 true .nil (.node 12764452496076710885577922135295211633669575073799092527159771424919151825250672959081748973619614043655600346972830039084021453292431964319880515561353017685247438556157554443162442446232681761957127403877433 true .nil .nil)))) .nil) (.node 10142376021624998396007096115659074000415708669464558967436300079076249596736634872982470352927813706349635391671871793801152811698078354470 true .nil (.node 4589632271336262858993154322967644315651805863379372416738663016824042629306112868319373899508953086277963880135571055466623169740184048982361202932283157248177916021572655 true .nil (.node 105712178858292687793097147102760242817084242200439035394769925363966532367599529181899991847287937301767346962396753607420001423940206868707215222133753420958675453824194639157764239549869196325942 true .nil .nil)))) (.node 81838123234127561901978393009294640395973651096434511020135380406140437191568356576459605982118008772016485385277279265 true .nil .nil)) .nil) .nil)) .nil)) .nil) (.node 4553978541059 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525275441347575314037453994239632328903314371127081752172967786834990134073277467 false (.node 15110923308163917976329162536500563892656452399191660668574439354870215982711830 false (.node 33557506 true .nil (.node 5364015047028057799728206042073645534845154372574823439 true .nil .nil)) (.node 16927268731907 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233809018678828400055816249190968916725423708840456758771615755441962413838755195602865182 true .nil .nil)) .nil) .nil)) (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 3419754736643 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143501437135951012874 true (.node 4836884158379996202677255 true .nil (.node 46809254972296196 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 11265 true (.node 3619386427930762640889628989419763583307111275688100348809805022996237286421 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949970684840094681800520457171233107943191597889491986 true (.node 4836884158379996202677255 true (.node 12858643671374503870474851200580948133844590605984742227700753 true (.node 4836884158379996202677255 true (.node 766434888325602046874348707741380190464140694568158223 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) .nil) (.node 81838123234127561901978393009294640395972992528926973784273908846163200279092441103421820151410034357007440379352452129 true .nil .nil)) (.node 45763028062530651756948381245490395968058932069935803408396420094497450989783863231976472 true .nil (.node 1072806076071065990225346738530314921439870310421069036168507860866016086007657210033369809306817779822524196992031 true .nil .nil))) .nil) (.node 408961502591388890519688184477795510468050525528763375668515236842678071268373 true .nil (.node 9170322332853016590732295449080726634793656859553188639918207868626609485371674443292635598077445551132 true .nil .nil))) (.node 778034804403389041417746412114496435330395924623197199 false (.node 897877118277168054936973359237282146216824738752849745887079172921099284 false (.node 33557506 true .nil (.node 206212958211 false (.node 45763028062530651756948381245490395968058932069935803408396420094497450989783863231976472 true .nil (.node 1072806076071065990225346738530314921439870310421069036168507860866016086007657210033369809306817779822524196992031 true .nil .nil)) .nil)) (.node 25313436349443 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 710849562813323434218488839 false (.node 33557506 true .nil (.node 206212958211 false (.node 5824479130404128939808821249032 true .nil (.node 133354804498250582481576200825217876060127984853626926095 true .nil (.node 1175848922025360111504648502248320053444642097590268298288677138403898735221670629997986296348289679606126174613853538895964047309860 true .nil (.node 27142982233261872945064158580291438746864204376124337500938696480700765276219000847606276039037419639233606555225669360821070017756406389915922835385173947435 true .nil (.node 14207343711214996853406118600850037873555200638115414930939073731593820183628387736854329040124095366038846982228200136050392893277954479537174802791567116192823299020004497984648889742332995159597056635498146258575693782848574 true .nil (.node 52940955221136593423601541682804849711961699673770091938517244470498895456974363431687500423654508396863848437956717180782745262183851514268188676724456177123598814011112369610975214190420001606706225819850839098 true .nil (.node 329414705897068583043487796126493793554748538397843495997657073670710327891029704360269372819457387073683241746580410232856857782527950374198909035070231839930573343606474198742723664326063591642776199188070591138726713123464666397971190142246989083717 true .nil (.node 1252997038194711374377966651497728129921329340661633793810325759316685811504936288746930796463677939166443801614790618894908542485572574992936448814519214785901983180244303139480559927407111560198329308063513191265080903039023239565161537 true .nil (.node 10241733484960712180739571046530675809614832702131085445212733224714050059246816501968073044877758865921048032587055209619870174909392444042585422395722988984843679443919626438840166049755437490383506126939002741330820744025885105359584539281315549224086602411286742813196199132114804987698038718356188067969231958 true .nil .nil))))))))) .nil)) .nil)) .nil)) .nil)
def atlas28Trie_8 : WordTrie := (.node 5446844184522787781293970756979497370635 false (.node 288300762079953925 false (.node 206212958211 false (.node 5265151386728262068777151722170504832647707694022538969273261683655302996991477202058993682559653104700347043477328665155378655754296061597998264119369407511540644715417220628904355698252646419997612887938305760540745722615553324868008820728782761499204563033273888928167895680357222601070160522631245022443213143071108053499796960036468255863932737276620975369582233011370252169650276855398424380526 true .nil (.node 242175944436757031457326208929648034663500601263576266885092772873994805544740313140396131958195890368686490699753637471543851888225120274142415367353250220062457601460217659209454480318765719442353730116138139038899003474912649542107685955513541278267068670623131443071141752576062184604337999000762896384573947709232296089773175958680669 true .nil .nil)) (.node 67703388249882910177363975 false (.node 12246704715891716 true .nil (.node 266830568868846305738635276945278743098379 true .nil (.node 358297165060351679583541302219958137709491424222349708872580197193912395551765 false (.node 15110923308163917976329162536500563892656452399191660668574439354870215982711830 false (.node 33557506 true .nil (.node 78056692248036529049978795840778119378664460 false (.node 8765889131646259165683842164625568027530600185410834412749312979385742766925933529877169988593391641065122684971723359041482947293880195439273998862249649025417967640961880579139333171 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525159635114932085669630835290469796380409573141857541069337274777981974426422299 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) (.node 11153053768707 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 6340566450856086820071786648945988163214523618345416617100137933483137442798231885358524354331489368600764482588570312224417552959850669544695197315314997512098485495595488074458214618222336510338560727870965402911720386997003597631400576938264374055013519070758128585803 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) (.node 6375606879235 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525206680068302407319982529392800882453042774064849070935619075239653557066007579 false (.node 33557506 true .nil (.node 19056809630868293225092479453314971761675 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068328020960790838845909554326613432523040426771485715 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666139154461851647313666966655722399545289744 true (.node 4836884158379996202677255 true .nil .nil) (.node 1080699447405763645003629887402885773663210815513784373850534739297265750065015365745713815536329020877512700359094220792463788962066551686397811493929 true .nil (.node 545771743692539627037820750577152253212403271899998800764769295785010015345081686112279963275023025175119259974229990868707078131344801439707123937274092798582534396816006508580176946 true .nil .nil))) .nil) (.node 10142376021624998396007096115659074000415708669464558967436300079076249596736634872982470352927813706349635391671871793801152811698078354470 true .nil (.node 4589632271336262858993154322967644315651805863379372416738663016824042629306112868319373899508953086277963880135571055466623169740184048982361202932283157248177916021572655 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 2206868358481342366240391588856800152771323160360572191026412004129487618797879330321780123656311772119490855723760672 true .nil (.node 48784207362274291833879168894749797027734021534368920834512343172806599400704677166566145881044892183542849192546604281807810527774506194318375 true .nil (.node 3895274808426410696853866972175746781534839854842337685960327044875678390268842428494389639668560563046680373252883768814174660531525727255527151311751388047074830794021935 false (.node 897877118277168054936973359237282146216824738752849745887079172921099284 false (.node 33557506 true .nil (.node 102554495811401664863515142336313832593189210714168942803730394203594997133021296810787109882500123 true .nil (.node 10926691628395674019219226346302639016418630449889069963897198931895818625230517252736003918021644044489793732138461230898951181084847630990447656 false (.node 4411071615765909197550324255993868005435255753619855121801541090315648976265882119269804499397121468307498437040608860265439374144190521081427730752508842564216044222041048547297430822887995197025485095415463471506758294896676465804569497822909484807055023071945553517643 true (.node 17213426691 true .nil .nil) (.node 15896174511107 true (.node 17213426691 true .nil .nil) .nil)) .nil))) (.node 9090823363587 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346899487681086783747054984288839685701156233140340896908601360009788392473 false (.node 33557506 true .nil (.node 102554495811401664863515142336313832593189210714168942803730394203594997133021296810787109882500123 true .nil (.node 2667649323338787602348443932202792728617829699679948721654589582982377594050419251156250956548252940549266047885366511449939253194542880406567 true (.node 4836884158379996202677255 true .nil .nil) .nil))) (.node 11265 true (.node 12858643671374503870474851200580948133844590605984742227700753 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 24824236738216013436675415112512450854985019464637040351894415706608805020890621081356324545084935439048394175915500477382293082063896769830704988164516519748044344214957188376902216528823539536862174710631371834 true .nil (.node 566018612352746125789490347827018301278338490246099325186244095676889697335689788744065771782750240249279257243812843286233634859935685691306180197897351271003668307834782232509940601359448901592373650146256577566750521988002410846499905 true .nil (.node 2687962357312604242639004611726488703926983658033465977901584382958502913418971634738648605647379956646229796672586683917042590738405659553586431499648110896653826785754177747695629390023294670409686399940604522614362483068019674012063807935529519383835169863 false (.node 53453344056684693998520885869726896110704936549027779803873281042 false (.node 33557506 true .nil (.node 91169029936557414230271328581291359296715650048650737444512252516696370416543373264468548914944428015626876825455293761330201216719870501866243359610818565168511639079310639565245409410110933252257831193511938323284378967056041251523630146 false (.node 133172709666196885052307905840773315603439382747478495955664482682580779156357575974756897997004708470545112181034865869258660515024981763131755213272007282404160048447870683328377756991391466369677920501647798672760112079313580146250812593493340183586488478840361364090633920718183045576433860582941606603213678250180068949663224616562063211860735073 true .nil (.node 23491875144707 true .nil .nil)) .nil)) (.node 13043351264259 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346898408861970931047225099512350159551998265034337380814484300509269199897 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 17659394996157551312924644166342280120848942376456598593101136723633923144073655022942769021329399950770778945122714166956963835276452014092569213669854766731745328321478040971724049241205933582136540509215884101061567433207803765187374375008536679842972417616459132668112568155945838260052954311762 true .nil (.node 406414348876549915582003915221278523971646704593681274851871421206586015428829848468209999945808113125436354039448029148234583659046693656897324187469335761107966855552154165799002139590270411051302609858523187336864744693485861473458051983601863207525274129034692838532325511131328710165073852441709659563754482393220658265 true .nil (.node 114840556646902212721551237392704746137740384451342681144368666825717636237986812655252297578513131009564132996571706345066318549126557286943308512576272492865973731419629902864237679807451666555024513834815808343754133527055393373891158536385595460889942514565450949616880461488952136777491875862912211172666627166476912753673442494915677 false (.node 53389063396363464730751008838389506767386014212866142547631672338 true .nil (.node 19092519635971 true (.node 17213426691 true .nil .nil) .nil)) (.node 753685597204661787125998119388126801092272575244401459314761556367776336375166759581139685150317888135968474723694001650906001437371016531567838946976151146959381573992430709364781180536887852329935101906635848447359628346027900055905015757272934625463051008050359663175226013636073335532770395268941934918534399880187830866092589650848220912016483488252974482096859649025361000 true .nil (.node 17437662386087058848331991733105473223149360504221155649036961426395947740652988059622775372874675064737622271336376089509245704754894074368880243052101384198343995552142064219635808796321448505373931175633165358671111725907096606035707625486444708859202411321168906594636721617701848811998402352925155863877351731622339167573061081870434973859302746525114228898039404372986979339397910415013356083623023 true .nil (.node 293341829508890990157268548641522365715692610693903351707660152173030768408212062699352926519826458506273658590022719540694454954133108642356108778802612679899697740691340444511725714304039684595475743234427125868449126258742447333122026559750236419488287752741079247028214378022208196366189976583423425016636280380117110910277304557641242158422215540468739402394891597178450089255113869626116736785439855545457 false (.node 3181467853065892529254259090901460796186792419171892202512 true .nil (.node 28097389093891 true .nil .nil)) (.node 1922504530308858125630581786188573019015936576377883701407580904775363384550271916625692801611779128128814145704352832962566853220021290627390254772323422852634290541907523355646564884199735153257000785524369181310048759761365590415031680776406332474617027564613239297861839599452051943163971948948834698309294696495211570028961396988503610762082989610981926379963754336339023077973038076157174409197457192314810183355078836651838059559254555841641596 true .nil (.node 367184556395786727551049266498174766860922545494951843206058050529958164284836730563898747866373363371056133940867078240838441567233420887217080318460162964277906626589578905711676381994120510539274986363933249992667960909444524741696 true .nil (.node 45385598573304018239507428066206906384497934579834965170589017262790454786201632087181787868175564635877232854659153884295096994252204542284047704453253179172577824619900601868820100421537875388746461276420000131584284455103337507177489486686359495769705276163248235527906929169444207656747871012150686078235699065633307897506441567037407588955922602330798200734870486817216971215712551970493215597602100462900521555708980818706261728722215947940072391221496690957825909732483 true .nil (.node 8844126156932458431215353922044079330202626524744058877977461883383860794766741635255524968483251688942044092404045163264772397084773499028230830511087919431382859347585931467380404732909189523442001234843272301373104758949785731996151688109886815226927526983 true .nil (.node 37505481666493937248241001951056123203634423105661322853425942970746701148147854598102482495638169217021791616185434113226469382318668334741184165921642584835723129452985514796207015053837512603022896524041994984627453476212219826027811013137992269238867582796847746285648903990867527785286416094128182463887734399837133343636051681406705109586274548370906914032210048739182081485670782196204870971029749126957017369674868 true .nil (.node 889574625512500087669849883094122859393811429070848717367928432759217748467990251388186870432223446989530680928880700159784080691721598405860594652292471222568508107257149470739971227092170193195018073115359785030226836627352695059035532007866570934011971002543907160033414165141084785217960501697010075103385342190212657401027107305715449068051082146028331907997041477174333149411656747649405213227196086262195186869976857782339851185120908162171 true .nil .nil))))))))))))))))))))) .nil)) (.node 12246704715891716 true .nil (.node 266830568868846305738635276945278743098379 true .nil (.node 10620922191397286936783561342179352281050722796694609354324510491751631835119760160011549992458141605449817367445062434154735655417443758201469212159612290091 false (.node 33557506 true .nil (.node 78056692248036529049978795840778119378568204 false (.node 8765889131646259165683842164625568027530600185410834412749312979385742766925933529877169988593391641065122684971723359041482947293880195439273998862249649025417967640961878242030974003 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346899487681086783747054984288839685701156233140340896908601360009788392473 false (.node 33557506 true .nil (.node 2667649323338787602348443932202792728617829699679948721654589582982377594050419251156250956548252940549266047885366511449939253194542880926759 true .nil .nil)) (.node 11265 true (.node 12858643671374503870474851200580948133844590605984742227700753 true .nil .nil) .nil)) .nil)) .nil) (.node 9400136528899 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 6340566450856086820071786648945988163214523618345416617100137933483137442798231885358524354331489368600764482588570312224417552959850669544695197315314997512098485495595488074458214618211408997819791001847043429685838093147140059161732292131222929250232182466478830783563 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) (.node 2206868358481342366240391588856800152771323160360572191026412004129487618797879330321780123656311772119490855723760672 true .nil (.node 48784207362274291833879168894749797027734021534368920834512343172806599400704677166566145881044892183542849192546604281807810527774506194318375 true .nil (.node 77327263041851881748612137289316299012016153608065620367934908576101643752903736592430886094564319724309397487559791832273200628741655437414017403950670066847186208291300518705589486208700890928600895866728390747600357623569817901594857888498881164358133690565917787593876241486147741102033093997984331414642348119762613841934125055549245114774259817966625520692339860287143844612986317234346116307187257721654430416128159005741829923977527344034163530414050842286183614199249145778462262094643584427453557022531342862708426426401530952084955039208600 true .nil .nil))))))) .nil)
def atlas28Trie_9 : WordTrie := (.node 5446844184522787781293970756979497370635 false (.node 3895274808426410696853866972175746781534839854842337685960327044875678390268842428494389639668560563046680373252883768814174660531525727255527151311751388047074830793944111 false (.node 111138344231714529500428755604881836777427763662637221117864820829201029658012249998741162664777255253475417345452140849862888935368312014408371668028423068771807668125802589933046655300397546645604004851320294406998357670594682410492899357536834479857881303333326410659405823888631732330116528641077767836773382973199549605034387781967246509511535193413956679960022832326907408782101303668631367852242032 true .nil (.node 897877118277168054936973359237282146216824738752849745887079172921099284 false (.node 33557506 true .nil (.node 206212958211 false (.node 45763028062530651756948381245490395968058932069935803408396420094497450989783863231976472 true .nil (.node 1072806076071065990225346738530314921439870310421069036168507860866016086007657210033369809306817779822524196992031 true .nil .nil)) (.node 10926691628395674019219226346302639016418630449889069963897198931895818625230517252736003918021644044489793732138461230898951181084847630990310440 false (.node 4411071615765909197550324255993868005435255753619855121801541090315648976265882119269804499397121468307498437040608860265439374144190521081427730752508842564216044222041048547297430822887995197025485095415463471506758294896676465804569497822909484807055023068302397529163 true (.node 1025 false (.node 33557506 true .nil (.node 29204475782435784830091335797898816247881075991107212248671707746978747694221679320354453982234 true .nil .nil)) .nil) (.node 13352664429571 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil))) .nil)) (.node 24824236738216013436675415112512450854985019464637040351894415706608805020890621081356324545084935439048394175915500477382293082063896769830704988164516519748044344214957188376902216528823539536862174710631371834 true .nil (.node 566018612352746125789490347827018301278338490246099325186244095676889697335689788744065771782750240249279257243812843286233634859935685691306180197897351271003668307834782232509940601359448901592373650146256577566750521988002410846499905 true .nil (.node 2687962357312604242639004611726488703926983658033465977901584382958502913418971634738648605647379956646229796672586683917042590738405659553586431499648110896653826785754177747695629390023294670409686399940604522614362483068019674012063807935529519383835059271 false (.node 1025 false (.node 32222848368279594099255135154849255877383588187626277090139258606919249471572887381932376631427244773200410065337981186167540549014598450399732569476929519643606372002100070561353084665588820136696075395742157640347409870432107803042106596445333750742453515189296966685413803695256201393573572212364891075980636141397070223259121223795344076918146895121159666745696785945162526939521808067701772013203759335634759254426117797397351577712010606177479830132453946770560074527371304956164874287618486090016069749919029908990713485673213175764204472819138474046875831065147304456366204727506841779308054554379211843529745210594682558085115417256818146280628 true .nil (.node 748240529076965778769904823906715721854579084952334391441550414026240905074544950117129302527936501070794807055233873149366512564758602600355905756896907206400906030234194053219718264937873766938734698740125445125661669065886091292432143436907936724525303817860435240337441482635245256581291437236769216160800373042567989930462006005611135488813358152414267615291504053683473216962860581853214806324392160230018191615922187839459882528122983505674406177128338849119949002941504064861994802067705685484523616212406593976411629269615073928204631017411178911581863870923016325482616611196393301826412340708278342007245224752195312854621624306201467069866794734917065810347999376571 true .nil .nil)) (.node 53453344056684693998520885869726896110704936549027779803873281042 false (.node 33557506 true .nil (.node 91169029936557414230271328581291359296715650048650737444512252516696370416543373264468548914944428015626876825455293761330201216719870501866243359610818565168511639079310639565245409410110933252257831193511938323284378967056041251523415106 false (.node 133172709666196885052307905840773315603439382747478495955664482682580779156357575974756897997004708470545112181034865869258660515024981763131755213272007282404160048447870683328377756991391466369677920501647798672760112079313580146250812593493340183586488478840361364090633920718183045576433860582941606603213678250180068949663224616562058159535922273 true .nil (.node 19401832801283 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil)) (.node 17659394996157551312924644166342280120848942376456598593101136723633923144073655022942769021329399950770778945122714166956963835276452014092569213669854766731745328321478040971724049241205933582136540509215884101061567433207803765187374375008536679842972417616459132668112568155945838260052954311762 true .nil (.node 406414348876549915582003915221278523971646704593681274851871421206586015428829848468209999945808113125436354039448029148234583659046693656897324187469335761107966855552154165799002139590270411051302609858523187336864744693485861473458051983601863207525274129034692838532325511131328710165073852441709659563754482393220658265 true .nil (.node 114840556646902212721551237392704746137740384451342681144368666825717636237986812655252297578513131009564132996571706345066318549126557286943308512576272492865973731419629902864237679807451666555024513834815808343754133527055393373891158536385595460889942514565450949616880461488952136777491875862912211172666627166476912753673442494757981 false (.node 1025 false (.node 344521406018376098422191421773198414029649805916861003860274621900832804198821853042294223590733371448272856666308220972062710909005837842408474844979463304475801329289597795928396181571656165898913838010927466803218597099332940604126176334850766953955984705299578687242900951590634991603515817925743499634118901543347584647727368521056686225858405888151767148260337343494759557522297969309416274766286696883182164139129255156967333662171500299897156702963624896153123755443098417556128732914870549838992671083058295347397234105537889057719048981977241510806147600949905419641642924938000423408010320445816644466066853141436372795202636871786135475121818048564539647280186961998014140391802074494128421467364121200683718335279686731133766040141826244221273131025797043823136674246928953859049907829078610133035277021809619347809882917479856407835783467166861046631955196317450153013769375940883289364337914 true .nil (.node 8115578085907952422309955880208472557066868676329264671398287990705491945527723016986168627380280728654561927138958567052451093277339355210194403524802208324616394447677779695426414100034142225884407329066221248971039734272551962693548353698941039219743483867445888763630112392231574373595101348655297343397111747807853423145850823935869730838352572948753188311249300874821266445580350913837370837243071908777064738217476266191073039986299962122641679624095804582810842981039267859637822402645057575649028964638823201844025565907503349879473882882430413989765350443095736834393712020961181674157770742720928028702815774867242579901552324373524536337139056648531827401265243628449182992354126932025510826077827564781815039462791432883746115131061184194653427471693263711212390670222552042955237467111040276711085951502893225857845743716046510398506561823759783511891302729175247220856297928513251035478868673604394665526153743185153 true .nil .nil)) (.node 3182236158631054444953859379195541546784997833541997822992 false (.node 33557506 true .nil (.node 3115773856351551811195733505282413943633316691671717943601634231759458341071457541186949983938448766351768606581007557819321414765955282848498265800214719297211750221272618617117545949890134467046508585350011212574591345876333255872585104249490854763176669950203231205451486736500822783798773975240283151092661426673136754835351828544605 true .nil .nil)) .nil)) (.node 753685597204661787125998119388126801092272575244401459314761556367776336375166759581139685150317888135968474723694001650906001437371016531567838946976151146959381573992430709364781180536887852329935101906635848447359628346027900055905015757272934625463051008050359663175226013636073335532770395268941934918534399880187830866092589650848220912016483488252974482096859649025361000 true .nil (.node 17437662386087058848331991733105473223149360504221155649036961426395947740652988059622775372874675064737622271336376089509245704754894074368880243052101384198343995552142064219635808796321448505373931175633165358671111725907096606035707625486444708859202411321168906594636721617701848811998402352925155863877351731622339167573061081870434973859302746525114228898039404372986979339397910415013356083623023 true .nil (.node 293341829508890990157268548641522365715692610693903351707660152173030768408212062699352926519826458506273658590022719540694454954133108642356108778802612679899697740691340444511725714304039684595475743234427125868449126258742447333122026559750236419488287752741079247028214378022208196366189976583423425016636280380117110910277304557641242158422215540468739402394891597178450089255113869626116736785439855295601 false (.node 1025 false (.node 785121158721975636952907965194418102379859899856261984353771890766412613695636930981850514500524330349133287871070471834114540994417750174235956408923598566854150890675732910743672057192577490179847447223910993961921086261424085129842823622623817584198350537740161118662912232997656408859855859170119509768866247354798410471643159460488155202405199923007492943174286680213905187633356956132713572594520491451516780787175365082960126794413010822831446515492659729095039210437456946042507868393923864896739680397670035731653844249218696184524813691395698963477713493614044413288849383854966387063191581907448858015518053432720650759787879017194122437243886960982581556472113771013764958091954533234801195122127324927916407057400181287037270306994087406407285480997945405359244801890311195902434352934837597062290553064466882342322964070154820357361899627973294395016843996728052383862677201332401123585008450265101690476708218387223425974241678158086924815195277383441399248835378306442488734496380683966739676512342439179353164495579223469522748028759907429812802125324967416884411886202446412794958929336401548276289800940747424113626426 true .nil (.node 18363631324357353548354174729232900221020741305240727699573828829665031575173578711517798498467181958968395921350709006804957496794516471953028320015367645812242968485706642364266367275878477035604294928154920651506039116134811457126080054848345795905003230911162801374298866422847256166890715083683868998195841997073767772833739551382246115912441702846302530296656265177746889429812407418350162934622861790465052688400021423215915435062230868254718122121047686398027591457610853304187298348404555601909593703899345236344994374756635429544239263734759975247657980738572521632151616041964705841463171118255518719287389771911440829828556931150770546503676647189686088622394439190555108095437422561346699720944695639709396410630793921138742117974755630155026206758679807564828501984906201737340567733701912632079930283431870625192978031437237217533428843469169285198048615729145334806175812522166747192238062918756355931421958457730268464045434247933481369640776159703605249496103664434764894799452953586543758056045858278894894622332450189394668932445808473251261583214154410994426043370878098520808643090858029170687037602252680941649188134650266730995693893203265 true .nil .nil)) (.node 3181467853065892529254259090901460796186792419171892202512 true .nil .nil)) (.node 1922504530308858125630581786188573019015936576377883701407580904775363384550271916625692801611779128128814145704352832962566853220021290627390254772323422852634290541907523355646564884199735153257000785524369181310048759761365590415031680776406332474617027564613239297861839599452051943163971948948834698309294696495211570028961396988503610762082989610981926379963754336339023077973038076157174409197457192314810183355078836651838059559254555841641596 true .nil (.node 367184556395786727551049266498174766860922545494951843206058050529958164284836730563898747866373363371056133940867078240838441567233420887217080318460162964277906626589578905711676381994120510539274986363933249992667960909444524741696 true .nil (.node 45385598573304018239507428066206906384497934579834965170589017262790454786201632087181787868175564635877232854659153884295096994252204542284047704453253179172577824619900601868820100421537875388746461276420000131584284455103337507177489486686359495769705276163248235527906929169444207656747871012150686078235699065633307897506441567037407588955922602330798200734870486817216971215712551970493215597602100462900521555708980818706261728722215947940072391221496690957825909732483 true .nil .nil))))))))))))) .nil)
def atlas28Trie_10 : WordTrie := (.node 5446844184522787781293970756979497370635 false (.node 8844126156932458431215353922044079330202626524744058877977461883383860794766741635255524968483251688942044092404045163264772397084773499028230830511087919431382859347585931467380404732909189523442001234843272301373104758949785731996151688109886815226927526983 true .nil (.node 37505481666493937248241001951056123203634423105661322853425942970746701148147854598102482495638169217021791616185434113226469382318668334741184165921642584835723129452985514796207015053837512603022896524041994984627453476212219826027811013137992269238867582796847746285648903990867527785286416094128182463887734399837133343636051681406705109586274548370906914032210048739182081485670782196204870971029749126957017369674868 true .nil (.node 889574625512500087669849883094122859393811429070848717367928432759217748467990251388186870432223446989530680928880700159784080691721598405860594652292471222568508107257149470739971227092170193195018073115359785030226836627352695059035532007866570934011971002543907160033414165141084785217960501697010075103385342190212657401027107305715449068051082146028331907997041477174333149411656747649405213227196086262195186869976857782339851185120908162171 true .nil .nil))) (.node 6145 false (.node 9217 false (.node 19811877512724464394605431816 true .nil (.node 15361 true (.node 4836884158379996202677255 true .nil (.node 1337435774561284 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 17409 false (.node 19811877512724464394605431816 true .nil (.node 21505 true (.node 4836884158379996202677255 true .nil (.node 1900557577018372 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 23553 false (.node 19811877512724464394605431816 true .nil (.node 29697 true (.node 4836884158379996202677255 true .nil (.node 2604451227569156 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 31745 false (.node 19811877512724464394605431816 true .nil (.node 39937 true (.node 4836884158379996202677255 true .nil (.node 3449082366475268 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 41985 false (.node 19811877512724464394605431816 true .nil (.node 52225 true (.node 4836884158379996202677255 true .nil (.node 4293713505379332 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 54273 false (.node 19811877512724464394605431816 true .nil (.node 64513 true (.node 4836884158379996202677255 true .nil (.node 5138344635898884 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) .nil)))))) (.node 66919930953672687558374661756463072990667788 false (.node 2407886838734317171718 false (.node 62175988070141233945807369762127914364633290593994104446661226292047024084650163223 false (.node 110719675487109054167981846585562873686232839753216772286147815936913487317578878901215429398607189313407863681660716200556504372888521939960326571302628395 false (.node 812081758109191423679609143027356544600904244666683618111455397923171379019265135790962960136116741891491976398034864299021905573039248948807630277471278727691075542469203408373592513647962184515993707564881095397247462807963698240 false (.node 33557506 true .nil (.node 319720211447957622988713147763827176975513908237 false (.node 38121984695026961249067982472161600308181362697000796650837446705206150528672437933063822791294255407087305879212950158711984144347377974202279569861017071485763409232142457490688099136423035355245722390936206405773588907830537236065291495255935609242561483352732549646483210465203323085338914309953417203755185682039968694930698011242667698957038981167411594527845 false (.node 33557506 true .nil (.node 33670468160340089643965686465747612458740789735139494358294988180205710548611047022771073352433251150499196025887 true .nil .nil)) (.node 5122755586 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 11462408895491 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 22526217161299963791966717498103176213313791332020968840445588736850040512026907832682590111267418808247436241375191333594878665307572879074439576412517344995093470455577843091013860385557629751580401340461587885922258625591141361732948913042883190521334855 true .nil (.node 11265 true (.node 19705814087964809139988027666661100596402212289444154040885991865243416315653834152171666615836546028659130905922592 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 1900590082 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525206680068302407319982529392800882453042774064849070935619075239653557066007579 false (.node 33557506 true .nil (.node 19056809630868293225092479453314971800587 true (.node 4836884158379996202677255 true (.node 19705814087964809139925449921470716386435273897584356021333294537668054250642183131072597157975189219906250162048032 true .nil .nil) (.node 899385532635958440905348160941395787997606630391027862248858250824446996 true .nil .nil)) .nil)) (.node 11265 true (.node 215732242341683068328020960790838845909554326613432523040426771485715 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666139154461851647313666966655722399545289744 true (.node 4836884158379996202677255 true .nil .nil) (.node 1080699447405763645003629887402885773663210815513784373850534739297265750065015365745713815536329020877512700359094220792463788962066551686397811493929 true .nil (.node 545771743692539627037820750577152253212403271899998800764769295785010015345081686112279963275023025175119259974229990868707078131344801439707123937274092798582534396816006508580176946 true .nil .nil))) .nil) (.node 10142376021624998396007096115659074000415708669464558967436300079076249596736634872982470352927813706349635391671871793801152811698078354470 true .nil (.node 4589632271336262858993154322967644315651805863379372416738663016824042629306112868319373899508953086277963880135571055466623169740184048982361202932283157248177916021572655 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 5413274065923 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525275441347575314037453994239632328903314371127081752172967786834990134073459739 false (.node 253519224300500615295157246973977844548898115694956716435377781135558265508608302124056 true .nil (.node 21017185223683 true (.node 17213426691 true .nil .nil) .nil)) (.node 11265 true (.node 1018766710508675825333884673343229592760491992127315280277979919640479700022304911143207961 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258033608780928631274855923834751776097908252629194367349249968368973017501790122187729112369125239768007092233743410481523653806771238842313194119508295237882629956428712153828500212824669782079841220803985825448842967662910371753904573512 true .nil .nil)) (.node 601005376239190721358106859392398022734648209816540938943458246721362400711516704744019162875765505822524468668933596129502532799781371169333875823566924576898751000834689245721770520283297762407922089316440632300736746720477271031811137 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 3969686762499 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143501437135951131658 true (.node 4836884158379996202677255 true (.node 19705814087964809139925449921470716386435273897584356021333294537668054250642183131072597157975189219906250162048032 true .nil .nil) (.node 899385532635958440905348160941395787997606630391027862248858250823017492 true (.node 4836884158379996202677255 true (.node 19705814087964809139988027666661100596402212289444154040885991865243416315653834152171666615836546028659130905922592 true .nil .nil) (.node 17459224020253838204977734937026730088588877554300207470134511093061063119957601538007225543429147 true .nil (.node 104387728940545028 true .nil .nil))) (.node 57789838087631876 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640889628989419763583307111275688100348809805022996237286421 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949970684840094681800520457171233107943191597889491986 true (.node 4836884158379996202677255 true (.node 12858643671374503870474851200580948133844590605984742227700753 true (.node 4836884158379996202677255 true (.node 766434888325602046874348707741380190464140694568158223 true .nil .nil) .nil) .nil) (.node 81838123234127561901978393009294640395973683662959609015315343285479970885042440308642793193526644869461987610844990497 true .nil .nil)) (.node 45763028062530651756948381245490395968058932069935803408396420094497450989783863231976472 true .nil (.node 1072806076071065990225346738530314921439870310421069036168507860866016086007657210033369809306817779822524196992031 true .nil .nil))) .nil) (.node 408961502591388890519688184477795510468050525528763375668515236842678071268373 true .nil (.node 9170322332853016590732295449080726634793656859553188639918207868626609485371674443292635598077445551132 true .nil (.node 844045910050848967624425439432642740819803024530670230556475680453948993405884542675887454412100071261623246134967723077752273045153657321498383606825 true (.node 4836884158379996202677255 true (.node 19705814087964809139988027666661100596402212289444154040885991865243416315653834152171666615836546028659130905922592 true .nil .nil) (.node 17459224020253838204977734937026730088588877554300207470134511093061063119957601538007225543429147 true .nil .nil)) (.node 515767360748864879959937838628690505975861946809695516091445810747938271652584554731286126090283452639557175295012379520521759356235992109495185339608508764998958213626144543043478847035125765439648089257596348708949052 true .nil .nil))))) (.node 778034804403389041417746412114496435330395924623467535 false (.node 897877118277168054936973359237282146216824738752849745887079172921099284 false (.node 33557506 true .nil (.node 206212958211 false (.node 45763028062530651756948381245490395968058932069935803408396420094497450989783863231976472 true .nil (.node 1072806076071065990225346738530314921439870310421069036168507860866016086007657210033369809306817779822524196992031 true .nil .nil)) .nil)) (.node 30846956940291 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 67703388249882910177363975 false (.node 1340306717699 false (.node 19811877512724464394605431816 true .nil (.node 109569 true (.node 4836884158379996202677255 true .nil (.node 8516869191521284 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 239807927957372441408190180994502469020192483070173350458419634808379521532161599607920645116718168716130840945892884551446780977056045998778024377702842351746818224529014887645713885519185052188850747387067003409968930004467645532850161576554398960409756469392364736064499606079492711782022887960685408862999001980638226578662910992629536934062221669247475007011549892232850998222877349061157137403259536147668979125759783781501633407152450180291708 true (.node 4836884158379996202677255 true (.node 19705814087964809139925449921470716386435273897584356021333294537668054250642183131072597157975189219906250162048032 true .nil .nil) (.node 165191033253884881633344168657929 false (.node 157164307480985042201246207281734265900780623434096664133187959120567323322543370756444870054115790432098739261055391050388930022080299148577823516527658 true .nil (.node 19056809630868293225092473540966198076427 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 94251536504646660 true .nil .nil))) (.node 138156270659043168738138105366209451873918603454649561989917995806801538889697840155129585490025121474734979915783757969037191385750707077204290830623876597439463841061654490367049298777074969583339959498632681830734836365164449081602327517186298956504060080360721683208045973827158538397250990949067898878544133105383271419569238638904000156626688122793294499422799590989732968 true (.node 4836884158379996202677255 true (.node 19705814087964809139925449921470716386435273897584356021333294537668054250642183131072597157975189219906250162048032 true .nil .nil) (.node 165191033253884881633344168657929 false (.node 274104037186243328239102614554472746969919464461 false (.node 294947770159717006744156880642367722785567251132394739089230972682155413955294194965452267812698934217757 true .nil (.node 8160328706 true .nil .nil)) (.node 19056809630868293225092473540966197308427 true (.node 4836884158379996202677255 true (.node 19705814087964809139988027666661100596402212289444154040885991865243416315653834152171666615836546028659130905922592 true .nil .nil) (.node 17459224020253838204977734937026730088588877554300207470134511093061063119957601538007225543429147 true .nil .nil)) .nil)) (.node 62998774877336580 true (.node 17213426691 true .nil .nil) .nil))) (.node 5069474461431544455905919155816029030283819839998594312948490723924065832256172721302224464143814729196300254666246368064917159776606532153940242425077580209388174046725887476057537310926366947777643249864400799029755478737970406679219852562147436926782558206723694014998302190211799363069910975570 true (.node 4836884158379996202677255 true (.node 187117892657617687226133527926094077080832820904974 false (.node 21716759204007641696446360432669515369101404275502014293097897651134739946517 true .nil (.node 368612307235798563907685687869837104990928944917756013456411069458 true .nil .nil)) .nil) (.node 165191033253884881633344168657929 false (.node 274104037186243328239102614554472746969918925837 false (.node 294947770159717006744156880642367722785567251132394739089230972682155413955294194965452267812698934217757 true .nil (.node 5559092226 true (.node 17213426691 true .nil .nil) .nil)) (.node 19056809630868293225092473540966196769803 true (.node 4836884158379996202677255 true (.node 19705814087964809139988027666661100596402212289444154040885991865243416315653834152171666615836546028659130905922592 true .nil .nil) (.node 17459224020253838204977734937026730088588877554300207470134511093061063119957601538007225543429147 true .nil (.node 93406870989220868 true .nil .nil))) .nil)) (.node 43570952307538948 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil))) (.node 11015737498207133386800159409878170144903467196443652444423387028227531885939803535606973273701588107417758941023605061442330174779921603599791778219280008484883367738987930648264037121859871838272618589294267450 true (.node 4836884158379996202677255 true (.node 187117892657617687226133527926094077080832820904974 false (.node 316020438971574792179255170524549835959644468319340584175339056146 false (.node 62175988070141233945807369762127914364633290593994104446661226292047024084651342871 false (.node 2883907789655535089265780480140866075776751953951317896817844582716995551617729679012264484256441213284817007843525081054967927340930876663232556557492695301979317118852616566249298478449144027995511993011137853709219504360626200208091953480751014828866065556117544771940973512839118090645899546128805170577211951318178799194113391035548018339452698032532731277140533886210550513865428698139757 true .nil (.node 7791117314 true .nil .nil)) (.node 21945141496835 true (.node 17213426691 true .nil .nil) .nil)) (.node 368612307235798563907685687869837104990928944917756013456411069458 true .nil .nil)) .nil) (.node 15089185348308524130092261651316514860551792206807689296533324025452601333738518 false (.node 294947770159717006744156880642367722785567251132394739089230972682155413955294194965452267812698934217757 true .nil (.node 3696282626 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143501437135952847882 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640889628989419763583307111275688100348809805022996237286421 true .nil .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil))))) .nil))))
def atlas28Trie_11 : WordTrie := (.node 67703388249882910177363975 false (.node 11015737498207133386800159409878170144903467196443652444423387028227531885939803535606973273701588107417758941023605061442330174779921603599791778219280008484883367738987930648264037121859871838272618589294267450 false (.node 899385532635958440905348160941395787997606630391027862248858250822513684 true (.node 4836884158379996202677255 true (.node 19705814087964809139988027666661100596402212289444154040885991865243416315653834152171666615836546028659130905922592 true .nil .nil) (.node 17459224020253838204977734937026730088588877554300207470134511093061063119957601538007225543429147 true .nil (.node 62154109361910788 true (.node 17213426691 true .nil .nil) .nil))) (.node 30196938385882116 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139925449921470716386435273897584356021333294537668054250642183131072597157975189219906250162048032 true .nil .nil) .nil)) .nil) .nil)) (.node 1576383304388836457229990702900027475129444988532308281211896626354678661959314881489881800937853286017219300455349280 true (.node 4836884158379996202677255 true (.node 187117892657617687226133527926094077080832820904974 false (.node 316020438971574792179255170524549835959644468319340584175338714130 false (.node 62175988070141233945807369762127914364633290593994104446661226292047024084650824727 false (.node 110719675487109054167981846585562873686232839753216772286147815936913487317578878901215429398607189313407863681660716200556504372888521939960326571303623723 false (.node 13624471065457656100420317388144854657783004308089799064717399285322997630824079344434316430203019979929809450296732893875379098530483256091918555613275577010678355648322998930219970297454809529456681886456844151796226488981173484491115586 true .nil (.node 31809314907139 true .nil .nil)) (.node 5324137474 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233809018678828400055816249190968916725423708840456758771615755441962413838755195602865182 true .nil .nil)) .nil) .nil)) (.node 14727473519619 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 368612307235798563907685687869837104990928944917756013456411069458 true .nil .nil)) .nil) (.node 165191033253884881633344168657929 false (.node 274104037186243328239102614554472746969918329869 false (.node 294947770159717006744156880642367722785567251132394739089230972682155413955294194965452267812698934217757 true .nil (.node 2538294274 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143501437135952079882 true (.node 4836884158379996202677255 true (.node 19705814087964809139925449921470716386435273897584356021333294537668054250642183131072597157975189219906250162048032 true .nil .nil) (.node 899385532635958440905348160941395787997606630391027862248858250824655892 true .nil .nil)) (.node 11265 true (.node 3619386427930762640889628989419763583307111275688100348809805022996237286421 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949970684840094681800520457171233107943191597889491986 true .nil (.node 45763028062530651756948381245490395968058932069935803408396420094497450989783863231976472 true .nil .nil)) .nil) (.node 408961502591388890519688184477795510468050525528763375668515236842678071268373 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092473540966196173835 true (.node 4836884158379996202677255 true (.node 19705814087964809139988027666661100596402212289444154040885991865243416315653834152171666615836546028659130905922592 true .nil .nil) (.node 17459224020253838204977734937026730088588877554300207470134511093061063119957601538007225543429147 true .nil (.node 42726286792113156 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139988027666661100596402212289444154040885991865243416315653834152171666615836546028659130905922592 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 21046286426301444 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139925449921470716386435273897584356021333294537668054250642183131072597157975189219906250162048032 true .nil .nil) .nil)) .nil) .nil))) (.node 11402245434444804 true (.node 4836884158379996202677255 true (.node 187117892657617687226133527926094077080832820904974 false (.node 316020438971574792179255170524549835959644468319340584175338482706 false (.node 62175988070141233945807369762127914364633290593994104446661226292047024084650482711 false (.node 110719675487109054167981846585562873686232839753216772286147815936913487317578878901215429398607189313407863681660716200556504372888521939960326571303105579 false (.node 812081758109191423679609143027356544600904244666683618111455397923171379019265135790962960136116741891491976398034864299021905573039248948807630277471278727691075542469203408373592513647962184515993707564881095397247462807963698240 false (.node 33557506 true .nil (.node 319720211447957622988713147763827176975514782733 false (.node 639580771577161454699243340619669155276025289141924917583176424261731911948051684449605296755266642523871661593625574809945239778291139306834072035945373388004093641584048152092092227841182731530594217628773177090247148201877014605510385518871806998354050399489198175649772462348176635320517398583579430365516761307691875428090425565388664401625217707465596482296412638311 true .nil (.node 9335092226 true .nil .nil)) .nil)) (.node 21704564593667 true (.node 17213426691 true .nil .nil) .nil)) (.node 3562011650 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525206680068302407319982529392800882453042774064849070935619075239653557066007579 false (.node 33557506 true .nil (.node 19056809630868293225092479453314973056011 true .nil .nil)) (.node 11265 true (.node 215732242341683068328020960790838845909554326613432523040426771485715 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 10018788035587 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208481932619623165163456018840186562288925970266982898257937861928652318546982103053246352548176067379808341733319343752449628414271815748015300202013498050921928597703731 true .nil (.node 11265 true (.node 1018766710508675825333884673343229592760491992127315280277979919640479700022304911143207961 false (.node 4836884158379996219444231 true .nil (.node 601005376239190721358106859392398022734648209816540938943458246721362400711516704744019162875765505822524468668933596129502532799781371169333875823566924576898751000834689245721770520283297762407922089316440632300736746720477271031811137 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685687869837104990928944917756013456411069458 true .nil .nil)) .nil) (.node 165191033253884881633344168657929 false (.node 274104037186243328239102614554472746969918168077 false (.node 294947770159717006744156880642367722785567251132394739089230972682155413955294194965452267812698934217757 true .nil (.node 1741140994 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143501437135951541258 true (.node 4836884158379996202677255 true (.node 19705814087964809139925449921470716386435273897584356021333294537668054250642183131072597157975189219906250162048032 true .nil .nil) (.node 899385532635958440905348160941395787997606630391027862248858250823732244 true (.node 4836884158379996202677255 true (.node 19705814087964809139988027666661100596402212289444154040885991865243416315653834152171666615836546028659130905922592 true .nil .nil) (.node 17459224020253838204977734937026730088588877554300207470134511093061063119957601538007225543429147 true .nil .nil)) (.node 92421467993824260 true .nil .nil))) (.node 11265 true (.node 3619386427930762640889628989419763583307111275688100348809805022996237286421 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949970684840094681800520457171233107943191597889491986 true (.node 4836884158379996202677255 true (.node 12858643671374503870474851200580948133844590605984742227700753 true .nil .nil) .nil) (.node 45763028062530651756948381245490395968058932069935803408396420094497450989783863231976472 true .nil (.node 1072806076071065990225346738530314921439870310421069036168507860866016086007657210033369809306817779822524196992031 true .nil (.node 232334952067721845047429371519532165833162351054162529761779779306433378089685606573790355230200530617276737152681187386697111389781607392682464089477868222571153382703646868326978646420649676217727679809930318056507 true .nil .nil)))) .nil) (.node 408961502591388890519688184477795510468050525528763375668515236842678071268373 true .nil (.node 9170322332853016590732295449080726634793656859553188639918207868626609485371674443292635598077445551132 true .nil (.node 844045910050848967624425439432642740819803024530670230556475680453948993405884542675887454412100071261623246134967723077752273045153657321498383606825 true (.node 4836884158379996202677255 true .nil .nil) (.node 515767360748864879959937838628690505975861946809695516091445810747938271652584554731286126090283452639557175295012379520521759356235992109495185339608508764998958213626144543043478847035125765439648089257596348708949052 true .nil (.node 8205037797682356708250191737303180707891576828874451115284903466231941850362536051159450602196352345634517575808763291630871622552694578962252839154884157908176216748175874084597433727779249369865850149022418128883304616541639245770363243586 true .nil .nil)))))) (.node 23063110528311059321242337181986499002032223242709746686907796477542753724863240205228447216075855959456635659502493893926692432383013 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092473540966196012043 true (.node 4836884158379996202677255 true (.node 19705814087964809139988027666661100596402212289444154040885991865243416315653834152171666615836546028659130905922592 true .nil .nil) (.node 17459224020253838204977734937026730088588877554300207470134511093061063119957601538007225543429147 true .nil (.node 29352272870456324 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139988027666661100596402212289444154040885991865243416315653834152171666615836546028659130905922592 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 15555805848103940 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 187117892657617687226133527926094077080832820904974 false (.node 21716759204007641696446360432669515369101404275502014293097901170637444740117 true .nil (.node 368612307235798563907685687869837104990928944917756013456411069458 true .nil .nil)) .nil) .nil)) .nil) .nil))) (.node 358297165060351679583541302219958137709491424222349708872580197193912395502613 false (.node 336984850409900973604771695935464032452332548155168944362168326218751659417541026667177161076499089483322136267176798514210 false (.node 522487707832232663970222602166269304009115707004716063305694638454064295704718442551921009337508180204935233889324865284054454999797355856852173737421610893334029176292531377201 false (.node 41915005906062473742676040335011817709409838048396650677996307329885274211900021415147529815000169564454876681942739622807830860593292070870824649513956980343209235198851015058836785308083540139606269756473 false (.node 1122730136314852672467364309215120371588785614509070 false (.node 6899116117824172993949663133892142670800675648872860960032490807209260444109661207412511153365138312028791231496999487104397416779946438718656319928532289513908868040794621124972045132106333089747653950616157626752591152467933850165232392481742236679063608173868968032920902585554626022115575896936825456855398676908835079258 false (.node 33557506 true .nil (.node 1037720416986078872551991211385750896032727100367678504810843275035300522260881601283217877975262550567972724703990785481899524120591682622253210007522963540896164237944078997612602380975540195351764520377739923021662849560001386887980799620226662850235066019605269722687187782353025406197098824613866391499377100939071087719773024787855354214525399658031106650202229898542435445890127076030163908338104264741142003127151806710828535401933471259971916030850513324824287140564397957647350744980199151633683631067012661941953663488680413386540219540367884175807282401012449213880816899189868464722363047668756456270982855024918395002925263676703044119464502580083851062400492686918559998643022156585429928908432541652340444360 true .nil .nil)) (.node 1467393 true (.node 17213426691 true .nil .nil) .nil)) (.node 78056692248036529049978771623797539663404044 false (.node 411312948784709058651784655807407356686242089658523157645121635394195402693677586542916305561554296148979667567829007742783202941967816038876298017009962043525714301170753627709674231411420479715717945165418355186560621710043239939717470907493852468816950876190087485920655861768678823168292727731916218228463059862616 false (.node 33557506 true .nil (.node 3686723520197002104310936983416094733572972687226178240432415389574673704447894810994120994874601217958246212106099852270444913388984114356605808380021411540900202093482797138390336495447047727278037875608064379503161838212699432515429070417379731231131537425293450017822976991679296262139709432186200582684425337991368402570112804001704750446291458023302456288843115245656896310830009471843116898898322034696066112913212020190751241171660581574823983192225987417524336685017398774942158414115416954320281075535204901221124384639551912383632091323964138133676489746220793770079715009630009747269958905558380762808015307224393658405171114352650376149179992950277549722793687180797115349851384507185695394106564 true .nil .nil)) (.node 24660450278403 true .nil .nil)) .nil)) (.node 3293498370 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346899487681086783747054984288839685701156233140340896908601360009788392473 false (.node 33557506 true .nil (.node 2667649323338787602348443932202792728617829699679948721654589582982377594050419251156250956548252940549266047885366511449939253194542880902183 true .nil .nil)) (.node 11265 true (.node 12858643671374503870474851200580948133844590605984742227700753 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 9297023749123 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 6340566450856086820071786648945988163214523618345416617100137933483137442798231885358524354331489368600764482588570312224417552959850669544695197315314997512098485495595488074458214618211166164208262785713178496947485153283809758306850774691066452699014819430828179721291 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 5275767993347 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 139575754321584322176768072889879467416247695720443332556048146244516445639058182356581371929234724218621390023938175020328663901034144806 true (.node 4836884158379996202677255 true (.node 19705814087964809139925449921470716386435273897584356021333294537668054250642183131072597157975189219906250162048032 true .nil .nil) (.node 899385532635958440905348160941395787997606630391027862248858250824379412 true .nil (.node 101150010575942660 true .nil .nil))) (.node 11265 true (.node 215732242341683068328020960790838845909554326613432523040426771485715 true (.node 4836884158379996202677255 true (.node 12858643671374503870474851200580948133844590605984742227700753 true .nil .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)))) .nil)
def atlas28Trie_12 : WordTrie := (.node 67703388249882910177363975 false (.node 729864215446591998985814646321122934617213678863440065221111179732514183779532846398297442530054166016450906155509147431920507696962268270514500372122223073124128265262 false (.node 1025 false (.node 4836884158380047780022279 false (.node 60723227888862840871815421178034748604217563294214832046351486133027701903258039319 true (.node 766434888325602046874348707741380190464140694568158223 true .nil .nil) (.node 545771743692539627037820750577152253212403271899998800764769295785010015345081686112279963275023025175119259974229990868707078131344801439707123937274092798582534396816006508580176946 true .nil (.node 12764452496076710885577922135295211633669575073799092527159771424919151825250672959081748973619614043655600346972830039084021453292431964319880515561353017685247438556157554443162442446232681761957127403877433 true .nil .nil))) (.node 4589632271336262858993154322967644315651805863379372416738663016824042629306112868319373899508953086277963880135571055466623169740184048982361202932283157248177916021572655 true .nil (.node 105712178858292687793097147102760242817084242200439035394769925363966532367599529181899991847287937301767346962396753607420001423940206868707215222133753420958675453824194639157764239549869196325942 true .nil .nil))) (.node 81838123234127561901978393009294640395973593200389892362037668620647932847614429941467273161835989043224481428712459297 true .nil .nil)) (.node 3895274808426410696853866972175746781534839854842337685960327044875678390268842428494389639668560563046680373252883768814174660531525727255527151311751388047074830793942063 false (.node 2802946592343650067716697556658317882717581156179189376860992891375719414316917345346176163500985998804875587398100651739991316491482925048136302874061704221815406582347484525432000504344793823842296442107798674334780 false (.node 262920356736535382124800935744873762454703793145409531700702970642784176842324860052454739773101894158571865382230809942808113941203982894505723163635065708411696208837094816404427935057162952245800798858133761376545327597658423531327813733989565658989848081359945 false (.node 21230240344397513119086155882977102464378447952300476416670758358293159255785677021155383852980924411258126954131569838040131025755886541773671806018253189360950006146836490428114568569172571396693310657210884834753498910670220150517911274824161025524598145449068299146883137828694994114839633 false (.node 1122730136314852672467364309215120371588786579735566 false (.node 3521526885163036661358619877963058760495916780962971987901880197317336232085986209571408560876851130240842619768817092892029883608806677563465440064122995726831518070490258721073560112994974052727467412985971578314008090553539349623354925845079623022519612229395748190792308339568806586564590250038811236605841152729476208018267212353007707505532074199752686231401664226935148313194385681138710121341961765915762 true .nil (.node 2106369 true .nil .nil)) (.node 29972592967414005477402949240563908779757610902697735129634878963895060474258735347978650750394357004723079968905143422086511520091382374867757072420082342472897488346775297384247510494328778760731134249245794611604625330241641783564645724083911160138513906316147345064173779459642592941276883693610416263271947762384348133033596385984325505704215473759971117964857504713284321464643065166127771853427214994812451060094241519664336528955646184262780 true .nil .nil)) (.node 4770345986 true (.node 1025 false (.node 33557506 true .nil (.node 29204475782435784830091335797898816247881075991107212248671707746978747694221679320354453982234 true .nil .nil)) .nil) .nil)) (.node 13249551649795 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 7509813881859 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1164578131874164266566132818399133637001308773908829124674132442608351014510445956168955970128588104463367690600262966080384913319655128943017842494628450208595348362419866640139396950769258524539212287381271195300481257609316963392 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 12858643671374503870474851200580948133844590605984742227700753 true (.node 4836884158379996202677255 true (.node 766434888325602046874348707741380190464140694568158223 true .nil .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 2687962357312604242639004611726488703926983658033465977901584382958502913418971634738648605647379956646229796672586683917042590738405659553586431499648110896653826785754177747695629390023294670409686399940604522614362483068019674012063807935529519383835057223 false (.node 1392295584592445776905374707659024772426640685047717259833837515119242319088839520257747836289223763534109227177580973059833446652131142331508565162534535343441278636072890801235829222273537905178475362067034534470724366923137769033331274141192419954717214507558617648145968064222643451706296680877798484 false (.node 133172709666196885052307905840773315603439382747478495955664482682580779156357575974756897997004708470545112181034865869258660515024981763131755213272007282404160048447870683328377756991391466369677920501647798672760112079313580146250812593493340183586488478840361364090633920718183045576433860582941606603213678250180068949663224616562058022055015521 true .nil (.node 19298720021507 true (.node 17213426691 true .nil .nil) .nil)) (.node 10774953999363 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 579171765595722680032128583115200881673861962751335747404916263966546223286109785014621780275049661277076529962430084278438100931749770817058985757634145487604843199770344506730537965980899692420339935765999111054085349313336046615611112174239131021555542995405272131260059550560029429620357760213210866695521404595288 true .nil (.node 11265 true (.node 766434888325602046874348707741380190464140694568158223 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 798873171714378782484105425646437031836152506266171509265288614725489474273348944155128015590072108833368796088240801157121248147931574168164006418676794072867314725147081945352968531552118271473514595729913576878119521042794252959405082142968350698536505325010692640232523 false (.node 522487707832232663970222602166269304009115707004716063305694638454064295704718442551921009337508180204935233889324865284054454999797355856852173737421610893334029176292531711025 false (.node 64234559646408136584101947903391597977677314308236984351219428608974368797655746224355873823265889487805776584823884746722726795508202133580878571113838134917999571201110227805174303570652482181754136014065088567495818350068651268415102514293937540762868149320 true .nil (.node 5022071810 true (.node 17213426691 true .nil .nil) .nil)) (.node 13902596455427 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 114840556646902212721551237392704746137740384451342681144368666825717636237986812655252297578513131009564132996571706345066318549126557286943308512576272492865973731419629902864237679807451666555024513834815808343754133527055393373891158536385595460889942514565450949616880461488952136777491875862912211172666627166476912753673442494755933 false (.node 2832745557758003997307587600800977129665506868068885159639417268533019040567512803275325432768580412510501139890978362661175374968430599836087696338796972022672882991601588272631970711108394418938700212408151532627746936024770241619978986300011652455622217929235034686490541041511815763442808269953764035115900834016418571643643374215073787415270195169239253227172338804359118805330877816869997 true .nil (.node 15518074741763 true (.node 17213426691 true .nil .nil) .nil)) (.node 78859388134345168210640237128456690505561715958693918079620295652828072282627580449562954002146645471242417980735141618173380775156142721543811573054832309499911963518839612797478760627385083503486028787542396378011790054712106716626929277623556047101740022760492822195768888190836025796075694759598811008889142426021010134369914251338281205111170999732996362928583356175622759905317544315573792801273185729512031751655216497083556816283733806996044523057882239 false (.node 4411071615765909197550324255993868005435255753619855121801541090315648976265882119269804499397121468307498437040608860265439374144190521081427730752508842564216044222041048547297430822887995197025485095415463471506758294896676465804569497822909484807055023076619862441035 true .nil (.node 19951764827139 true (.node 17213426691 true .nil .nil) .nil)) (.node 20158297028631912703272421009675580614423222350706796194706977700248807736240332594022756796232731758079141991526672837188205202504750106395751161452411511992385893704870330233279434103329437536379572908050524270404233528337178326124184346421930485599525327248964315547687775086117845841534911832780950818668177282555031040154333013857614111539837867298819203898122295797546384149103921132802866111547269559387870308787316 true .nil (.node 1915420612239032051195914379800657023823465546440325225260688715467080159877291343816869548609585988983396995120718947641550808274681365033799869734217040671939437501063147782609410738872178313742934224162503664037695491086072808122323669935129445693798429752274441655958212047226250681282153285951159462949861709508571146100936072932595544616241902078885474337820407021888066485882744513153145938975623490464097630625870812310983176620486033365074055409831117070119995131179986687676022016223245716473107041052092996860025638607394601583898150728022365368807841814318770607223489418936637698446186573437444887355210959709735370903545487368291506 true .nil (.node 762833441068522536566531379710762986739370251078264762498180609317244025282268887086647960786066410362370121132448888887299884609034221706434238723688315889981275771241897184082471324466905271548053222906423895297220006433588039996744937863234580580241670019603255873142882012233766774537734070122831062914931049058003243244451646013719509352834165412455538169930602646240389228537438010029747134764446082779169212960389414835554808380779286955024311778480015367086066842420037813381 false (.node 4598702638345636546426324210545133042027549746166287375 true .nil (.node 19056809630868293225092473540965912460299 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 13179055933830847515577928329120921121633041900169344554803604894398249717335593972476003567002923352338631437721278660153906973475893492380873675376556635873188818476059349204136369215903797314327328203300468480873801719993711522947785950374631208031571399138486432366149036089882916171603678368327547646870963603285831576403864517388824767100065450651012871768836233182151989451626721433435109332073064766740796515708923714555769677325079170774497742889442360578979007573006049212691542738511594731888130273166021543288902028119066923776852010528813651774540485718515387444227981113028936262820 true .nil .nil)))))))))) (.node 1340306707459 false (.node 19811877512724464394605431816 true .nil (.node 95233 true (.node 4836884158379996202677255 true .nil (.node 7390763084293124 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 239807927957372441408190180994502469020192483070173350458419634808379521532161599607920645116718168716130840945892884551446780977056045998778024377702842351746818224529014887645713885519185052188850747387067003409968930004467645532850161576554398960409756469392364736064499606079492711782022887960685408862999001980638226578662910992629536934062221669247475007011549892232850998222877349061157137403259536147668979125759783781501633407152450180088956 true (.node 4836884158379996202677255 true (.node 19705814087964809139925449921470716386435273897584356021333294537668054250642183131072597157975189219906250162048032 true .nil .nil) (.node 165191033253884881633344168657929 false (.node 274104037186243328239102614554472746969919812621 false (.node 294947770159717006744156880642367722785567251132394739089230972682155413955294194965452267812698934217757 true .nil (.node 9880497154 true .nil .nil)) (.node 19056809630868293225092473540966197656587 true (.node 4836884158379996202677255 true (.node 19705814087964809139988027666661100596402212289444154040885991865243416315653834152171666615836546028659130905922592 true .nil .nil) (.node 17459224020253838204977734937026730088588877554300207470134511093061063119957601538007225543429147 true .nil .nil)) .nil)) (.node 76936013647086596 true (.node 17213426691 true .nil .nil) .nil))) (.node 138156270659043168738138105366209451873918603454649561989917995806801538889697840155129585490025121474734979915783757969037191385750707077204290830623876597439463841061654490367049298777074969583339959498632681830734836365164449081602327517186298956504060080360721683208045973827158538397250990949067898878544133105383271419569238638904000156626688122793294499422799590989608040 true (.node 4836884158379996202677255 true (.node 19705814087964809139925449921470716386435273897584356021333294537668054250642183131072597157975189219906250162048032 true .nil .nil) (.node 165191033253884881633344168657929 false (.node 274104037186243328239102614554472746969919177741 false (.node 294947770159717006744156880642367722785567251132394739089230972682155413955294194965452267812698934217757 true .nil (.node 6733845506 true (.node 17213426691 true .nil .nil) .nil)) (.node 19056809630868293225092473540966197021707 true (.node 4836884158379996202677255 true (.node 19705814087964809139988027666661100596402212289444154040885991865243416315653834152171666615836546028659130905922592 true .nil .nil) (.node 17459224020253838204977734937026730088588877554300207470134511093061063119957601538007225543429147 true .nil (.node 113115962234657796 true .nil .nil))) .nil)) (.node 52158585627792388 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil))) (.node 5069474461431544455905919155816029030283819839998594312948490723924065832256172721302224464143814729196300254666246368064917159776606532153940242425077580209388174046725887476057537310926366947777643249864400799029755478737970406679219852562147436926782558206723694014998302190211799363069910891602 true .nil .nil)))))
def atlas28Trie_13 : WordTrie := (.node 5069474461431544455905919155816029030283819839998594312948490723924065832256172721302224464143814729196300254666246368064917159776606532153940242425077580209388174046725887476057537310926366947777643249864400799029755478737970406679219852562147436926782558206723694014998302190211799363069910891602 false (.node 4836884158379996202677255 true (.node 187117892657617687226133527926094077080832820904974 false (.node 316020438971574792179255170524549835959644468319340584175339306002 false (.node 1043139981866182632415342536891088638924955477086207393028195872326552005225403473698917401 true .nil (.node 26447634961411 true .nil .nil)) (.node 368612307235798563907685687869837104990928944917756013456411069458 true .nil .nil)) .nil) (.node 165191033253884881633344168657929 false (.node 274104037186243328239102614554472746969918723085 false (.node 294947770159717006744156880642367722785567251132394739089230972682155413955294194965452267812698934217757 true .nil (.node 4527006722 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143501437135953351690 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092473540966196567051 true (.node 4836884158379996202677255 true (.node 19705814087964809139988027666661100596402212289444154040885991865243416315653834152171666615836546028659130905922592 true .nil .nil) (.node 17459224020253838204977734937026730088588877554300207470134511093061063119957601538007225543429147 true .nil (.node 76091348131660804 true (.node 17213426691 true .nil .nil) .nil))) .nil)) (.node 35969031346185220 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil))) (.node 619109358859626949252357127 false (.node 19811877512724464394605431816 true .nil (.node 146433 true (.node 4836884158379996202677255 true .nil (.node 11050831394855940 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 11015737498207133386800159409878170144903467196443652444423387028227531885939803535606973273701588107417758941023605061442330174779921603599791778219280008484883367738987930648264037121859871838272618589294212154 true (.node 4836884158379996202677255 true (.node 187117892657617687226133527926094077080832820904974 false (.node 316020438971574792179255170524549835959644468319340584175338875922 false (.node 62175988070141233945807369762127914364633290593994104446661226292047024084651074583 false (.node 2883907789655535089265780480140866075776751953951317896817844582716995551617729679012264484256441213284817007843525081054967927340930876663232556557482399887694950623853437275084424856410352521145856230811486031647855830865435776289662862162605335003958981774161283848692521203085157790961818524384006368986041028015409160715846398162100177485271176047618922363680803371240686857631871671471213 true .nil (.node 6423378946 true (.node 17213426691 true .nil .nil) .nil)) (.node 17752154174467 true (.node 17213426691 true .nil .nil) .nil)) (.node 368612307235798563907685687869837104990928944917756013456411069458 true .nil .nil)) .nil) (.node 165191033253884881633344168657929 false (.node 274104037186243328239102614554472746969918440461 false (.node 294947770159717006744156880642367722785567251132394739089230972682155413955294194965452267812698934217757 true .nil (.node 3050157058 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143501437135952428042 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640889628989419763583307111275688100348809805022996237286421 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092473540966196284427 true (.node 4836884158379996202677255 true (.node 19705814087964809139988027666661100596402212289444154040885991865243416315653834152171666615836546028659130905922592 true .nil .nil) (.node 17459224020253838204977734937026730088588877554300207470134511093061063119957601538007225543429147 true .nil (.node 51313920112366596 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil))) .nil)) (.node 24847504625996804 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139925449921470716386435273897584356021333294537668054250642183131072597157975189219906250162048032 true .nil .nil) .nil)) .nil) .nil))) (.node 1576383304388836457229990702900027475129444988532308281211896626354678661959314881489881800937853286017219300455316512 true (.node 4836884158379996202677255 true (.node 187117892657617687226133527926094077080832820904974 false (.node 316020438971574792179255170524549835959644468319340584175338595346 false (.node 62175988070141233945807369762127914364633290593994104446661226292047024084650644503 false (.node 110719675487109054167981846585562873686232839753216772286147815936913487317578878901215429398607189313407863681660716200556504372888521939960326571303355435 false (.node 812081758109191423679609143027356544600904244666683618111455397923171379019265135790962960136116741891491976398034864299021905573039248948807630277471278727691075542469203408373592513647962184515993707564881095397247462807963698240 false (.node 33557506 true .nil (.node 378307309121522316082849650500507372340727989491324716524483828927264580177651538786698255126083659396401121575121958130015411178281288473649788299290468968266579722461844473391877134247573985844137941150698300136670325580528236054676511389091181942845937434123637844444494932970587404506588847881179858759263452261297307916571916964706503884938721276879444546052910096723377265815590968229614249155569934323156370066548 true .nil .nil)) (.node 26207058058243 true .nil .nil)) (.node 4300459010 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 430100999613400620626929916148804240927328011849369249905308477725170870486203319015919492064734991092765 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 12012315741187 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208481932619623165163456018840186562288925970266982898257937861928652318546982299627218068826083392284817273238311885219149617177120002135568662899808925212914075295550515 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685687869837104990928944917756013456411069458 true .nil .nil)) .nil) (.node 165191033253884881633344168657929 false (.node 274104037186243328239102614554472746969918245901 false (.node 294947770159717006744156880642367722785567251132394739089230972682155413955294194965452267812698934217757 true .nil (.node 2085184514 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143501437135951793162 true (.node 4836884158379996202677255 true (.node 19705814087964809139925449921470716386435273897584356021333294537668054250642183131072597157975189219906250162048032 true .nil .nil) (.node 899385532635958440905348160941395787997606630391027862248858250824152084 true (.node 4836884158379996202677255 true .nil .nil) (.node 112130559239261188 true .nil .nil))) (.node 11265 true (.node 3619386427930762640889628989419763583307111275688100348809805022996237286421 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949970684840094681800520457171233107943191597889491986 true (.node 4836884158379996202677255 true .nil .nil) (.node 45763028062530651756948381245490395968058932069935803408396420094497450989783863231976472 true .nil (.node 1072806076071065990225346738530314921439870310421069036168507860866016086007657210033369809306817779822524196992031 true .nil (.node 232334952067721845047429371519532165833162351054162529761779779306433378089685606573790355230200530617276737152681187386697111389781607392682464089477868222571153382703646868326978646420649676217727679809930318056507 true .nil .nil)))) .nil) (.node 408961502591388890519688184477795510468050525528763375668515236842678071268373 true .nil (.node 9170322332853016590732295449080726634793656859553188639918207868626609485371674443292635598077445551132 true .nil (.node 844045910050848967624425439432642740819803024530670230556475680453948993405884542675887454412100071261623246134967723077752273045153657321498383606825 true .nil .nil)))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092473540966196089867 true (.node 4836884158379996202677255 true (.node 19705814087964809139988027666661100596402212289444154040885991865243416315653834152171666615836546028659130905922592 true .nil .nil) (.node 17459224020253838204977734937026730088588877554300207470134511093061063119957601538007225543429147 true .nil (.node 35124365830759428 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139988027666661100596402212289444154040885991865243416315653834152171666615836546028659130905922592 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 17808396162341892 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139925449921470716386435273897584356021333294537668054250642183131072597157975189219906250162048032 true .nil .nil) .nil)) .nil) .nil))) (.node 11402245434422276 true (.node 4836884158379996202677255 true (.node 187117892657617687226133527926094077080832820904974 false (.node 316020438971574792179255170524549835959644468319340584175338406930 false (.node 62175988070141233945807369762127914364633290593994104446661226292047024084650363927 false (.node 110719675487109054167981846585562873686232839753216772286147815936913487317578878901215429398607189313407863681660716200556504372888521939960326571302925355 false (.node 812081758109191423679609143027356544600904244666683618111455397923171379019265135790962960136116741891491976398034864299021905573039248948807630277471278727691075542469203408373592513647962184515993707564881095397247462807963698240 false (.node 33557506 true .nil (.node 319720211447957622988713147763827176975514448909 false (.node 639580771577161454699243340619669155276025289141924917583176424261731911948051684449605296755266642523871661593625574809945239778291139306834072035945373388004093641584048152092092227841182731530594217628773177090247148201877014605510385518871806998354050399489198175649772462348176635320517398583579430365516761307691875428090425565388664401625217707465596482296412638311 true .nil (.node 7715597314 true .nil .nil)) .nil)) (.node 17511577271299 true (.node 1025 false (.node 33557506 true .nil (.node 430533571248138029951258033608780928631274855923834751776097908252629194367349249968368973017501790122187729112369125239768007092233743410481523653806771238842313194119508295237882629956428712153828500212824669782079841220803985825448842967662910371753904573512 true .nil .nil)) .nil) .nil)) (.node 2899131394 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525206680068302407319982529392800882453042774064849070935619075239653557066007579 false (.node 33557506 true .nil (.node 19056809630868293225092479453314972562443 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068328020960790838845909554326613432523040426771485715 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 8128515724291 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525275441347575314037453994239632328903314371127081752172967786834990134074000411 false (.node 253519224300500615295157246973977844548898115694956716435377781135558265508608302124056 true .nil (.node 31637465869315 true .nil .nil)) (.node 11265 true (.node 1018766710508675825333884673343229592760491992127315280277979919640479700022304911143207961 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258033608780928631274855923834751776097908252629194367349249968368973017501790122187729112369125239768007092233743410481523653806771238842313194119508295237882629956428712153828500212824669782079841220803985825448842967662910371753904573512 true .nil .nil)) (.node 601005376239190721358106859392398022734648209816540938943458246721362400711516704744019162875765505822524468668933596129502532799781371169333875823566924576898751000834689245721770520283297762407922089316440632300736746720477271031811137 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685687869837104990928944917756013456411069458 true .nil .nil)) .nil) (.node 15089185348308524130092261651316514860551792206807689296533324025452601333285910 false (.node 294947770159717006744156880642367722785567251132394739089230972682155413955294194965452267812698934217757 true .nil (.node 1422289922 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143501437135951338506 true (.node 4836884158379996202677255 true (.node 19705814087964809139925449921470716386435273897584356021333294537668054250642183131072597157975189219906250162048032 true .nil .nil) (.node 899385532635958440905348160941395787997606630391027862248858250823384084 true (.node 4836884158379996202677255 true (.node 19705814087964809139988027666661100596402212289444154040885991865243416315653834152171666615836546028659130905922592 true .nil .nil) (.node 17459224020253838204977734937026730088588877554300207470134511093061063119957601538007225543429147 true .nil .nil)) (.node 75105945136264196 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640889628989419763583307111275688100348809805022996237286421 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949970684840094681800520457171233107943191597889491986 true (.node 4836884158379996202677255 true (.node 12858643671374503870474851200580948133844590605984742227700753 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) (.node 45763028062530651756948381245490395968058932069935803408396420094497450989783863231976472 true .nil (.node 1072806076071065990225346738530314921439870310421069036168507860866016086007657210033369809306817779822524196992031 true .nil (.node 232334952067721845047429371519532165833162351054162529761779779306433378089685606573790355230200530617276737152681187386697111389781607392682464089477868222571153382703646868326978646420649676217727679809930318056507 true .nil .nil)))) .nil) (.node 408961502591388890519688184477795510468050525528763375668515236842678071268373 true .nil (.node 9170322332853016590732295449080726634793656859553188639918207868626609485371674443292635598077445551132 true .nil (.node 844045910050848967624425439432642740819803024530670230556475680453948993405884542675887454412100071261623246134967723077752273045153657321498383606825 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 4810989767569533848507616589293693862342654211430706911845163120555429905228846464533488394088208255816910769183 true .nil (.node 372204054930052709818137949430765649354982824225690821466488908788793996062162626227283872920004560800569816398340488055589360759473716584683529672430866551752599492475205265777326767944279670413703707699475671372595495783347593195159959467823918925702891214329920037864240628179097132500705555145980021667049915561935384995256397748745234941137186827523548287824716290329703 true .nil .nil)) .nil) (.node 2961975764689587052385968554523696318032390385095955182236738288910158354098490692322389743785227864015819754953786895157498066821378614107638927384080720752771098336828268882118413170454394412454639906344997733695656613158668526330622665686533931217464648696042068577191134190394506339555127785125530054512941846383749403318243574995562049879205150931591865830500 true .nil .nil)) (.node 17459224020253838204977734937026730088588877554300207470134511093061063119957601538007225543429147 true .nil .nil)) .nil)))) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil)))))
def atlas28Trie_14 : WordTrie := (.node 11402245434422276 false (.node 165191033253884881633344168657929 false (.node 2287041679388276566187359382190832779463080923765999850001561269743561541504898622783050335548330799933491235812484318726358153064049086200871 false (.node 1025 false (.node 515767360748864879959937838628690505975861946809695516091445810747938271652584554731286126090283452639557175295012379520521759356235992109495185339608508764998958213626144543043478847035125765439648089257596348708949052 true .nil (.node 8205037797682356708250191737303180707891576828874451115284903466231941850362536051159450602196352345634517575808763291630871622552694578962252839154884157908176216748175874084597433727779249369865850149022418128883304616541639245770363243586 true .nil .nil)) (.node 1374668510455552299096723626970440089823736145657140103835879290144573207022109749152229386404942166247881426587856056591844387 false (.node 33557506 true .nil (.node 102554495811401664863515142336313832593189210714168942803730394203594997133021296810787109882500123 true .nil .nil)) .nil)) (.node 19056809630868293225092473540966195956747 true (.node 4836884158379996202677255 true (.node 19705814087964809139988027666661100596402212289444154040885991865243416315653834152171666615836546028659130905922592 true .nil .nil) (.node 17459224020253838204977734937026730088588877554300207470134511093061063119957601538007225543429147 true .nil (.node 24002839110571012 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139988027666661100596402212289444154040885991865243416315653834152171666615836546028659130905922592 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 13584931062322180 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 187117892657617687226133527926094077080832820904974 false (.node 316020438971574792179255170524549835959644468319340584175339338770 false (.node 1043139981866182632415342536891088638924955477086207393028195872326552005225404470450181145 true .nil (.node 27272512029699 true .nil .nil)) (.node 368612307235798563907685687869837104990928944917756013456411069458 true .nil .nil)) .nil) .nil)) .nil) .nil)) (.node 358297165060351679583541302219958137709491424222349708872580197193912395465749 false (.node 336984850409900973604771695935464032452332548155168944362168326218751659417541026667177161076499089483322136267176798434338 false (.node 522487707832232663970222602166269304009115707004716063305694638454064295704718442551921009337508180204935233889324865284054454999797355856852173737421610893334029176292531266609 false (.node 41915005906062473742676040335011817709409838048396650677996307329885274211900021415147529815000169564454876681942739622807830860593292070870824649513956980343209235198851015058836785308083540139606269756473 false (.node 1122730136314852672467364309215120371588785614271502 false (.node 6899116117824172993949663133892142670800675648872860960032490807209260444109661207412511153365138312028791231496999487104397416779946438718656319928532289513908868040794621124972045132106333089747653950616157626752591152467933850165232392481742236679063608173868968032920902585554626022115575896936825456855398676908835079258 false (.node 33557506 true .nil (.node 44755728909908680782721951114455609411250710322745630572122926825045273088944198667206672048216654006230195126839137201762104037723535896536900379689 false (.node 12697121740888130789482108844270440386819960494608644120731514140193294253542817421389334825098312625659130248303446884170372758142490742571268273852360817713064367444954656621780345880344124915925733738586397795883736529573570537501329577771526908868411481305528436171695181241485945801100077850352450732023443554821433728854668719535497302130063744437622522097951673444835644318042189490400123432866549780168507554329888107902371862719743294104724119944588038616184246702959389014345085207378559351174137822125078044960136863280111892306295962001636037650813262298527829151 true .nil (.node 8772871170 true .nil .nil)) .nil)) (.node 1195009 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143501437135953030154 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 78056692248036529049978771623797539663166476 false (.node 411312948784709058651784655807407356686242089658523157645121635394195402693677586542916305561554296148979667567829007742783202941967816038876298017009962043525714301170753627709674231411420479715717945165418355186560621710043239939717470907493852468816950876190087485920655861768678823168292727731916218228463059862616 false (.node 33557506 true .nil (.node 44755728909908680782721951114455609411250710322745630572122926825045273088944198667206672048216654006230195126839137201762104037723535896537571470377 false (.node 45913674980314490563883004246674120963911317574011582456998835286181990407291649102154616235752360777170947995572522236171504055028393471908568311255853958497640263228147694284307529096794641644353943062446879299264563953259105636391259683703847026931163865220928599820046572507042804743365763499947453790730916183546702780204392194016216216060425207702769495970586663458649820858846078240328425871465979024074325221629360918119129858517617044901961580316720078742938886359986464540903101696792711513451350693853732649407440723052780586893773784111192190487707 true .nil (.node 8781263874 true .nil .nil)) .nil)) (.node 20089254130691 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 2689350658 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346899487681086783747054984288839685701156233140340896908601360009788392473 false (.node 33557506 true .nil (.node 2667649323338787602348443932202792728617829699679948721654589582982377594050419251156250956548252940549266047885366511449939253194542880439335 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 12858643671374503870474851200580948133844590605984742227700753 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 7578583698435 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 213899221110820790035321407845637720845942552060280246006753911375970066626038810829228463804848869020873540787779040970505337994688733472056204597780949680599289731771539677349177027770864693 false (.node 15063878354793596325977468434169477820023251476200130802292638893198633343126550 true .nil (.node 29953310034947 true .nil .nil)) (.node 11265 true (.node 187117892657617687226133527926094077080832820904974 false (.node 14543559004553612205079319755770087643844638073798518836983953319294739540791927017039164857124631907965852598008666557014367179436651917785116856549082570741431384080208164919887548625029131810376070186494173842070791708472275903556455161322812414267046552740516331482039333810907609931772486362301919395614153090036510965117598902302658464775107074069440289198614986713205864 true .nil (.node 19056809630868293225092473540966195659787 false (.node 4836884158379996219444231 true .nil (.node 423814079524061586877808860961173797528314974039861469393413566403890551022959603246467849882209738373413570735523932801872357332884123472747620313644175038543752808180662931205848822276403332094545995405251633135663608054094639452687681007967275738569327502834874184513132986871890569890288964110876286696215455619604286553 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 4450865757187 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 139575754321584322176768072889879467416247695720443332556048146244516445639058182356581371929234724218621390023938175020328663901033907238 true (.node 4836884158379996202677255 true (.node 19705814087964809139925449921470716386435273897584356021333294537668054250642183131072597157975189219906250162048032 true .nil .nil) (.node 165191033253884881633344168657929 false (.node 157164307480985042201246207281734265900780471953100075220944760249068830410305105024920465467484129811831075433573271158144326613494903330996477956721706 true .nil (.node 19056809630868293225092473540966197812235 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 82426391154451460 true .nil .nil))) (.node 11265 true (.node 215732242341683068328020960790838845909554326613432523040426771485715 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666139154461851647313666966655722399545289744 true (.node 4836884158379996202677255 true (.node 766434888325602046874348707741380190464140694568158223 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) (.node 545771743692539627037820750577152253212403271899998800764769295785010015345081686112279963275023025175119259974229990868707078131344801439707123937274092798582534396816006508580176946 true .nil (.node 12764452496076710885577922135295211633669575073799092527159771424919151825250672959081748973619614043655600346972830039084021453292431964319880515561353017685247438556157554443162442446232681761957127403877433 true .nil .nil))) .nil) (.node 4589632271336262858993154322967644315651805863379372416738663016824042629306112868319373899508953086277963880135571055466623169740184048982361202932283157248177916021572655 true .nil (.node 105712178858292687793097147102760242817084242200439035394769925363966532367599529181899991847287937301767346962396753607420001423940206868707215222133753420958675453824194639157764239549869196325942 true .nil (.node 9709501770913790253481409073471886620905663242380439394999586965606720797975271156768036023606124785681082512890247915558398238892771405447947626636008180323337513510912635764898383173575535082125262516973514884595687890874397698489725873577027 true .nil .nil)))) (.node 81838123234127561901978393009294640395972923777373989127782876100890851370647153224368424927325135929066935680931728417 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 3895274808426410696853866972175746781534839854842337685960327044875678390268842428494389639668560563046680373252883768814174660531525727255527151311751388047074830793882671 false (.node 2802946592343650067716697556658317882717581156179189376860992891375719414316917345346176163500985998804875587398100651739991316491482925048136302874061704221815406582347484525432000504344793823842296442107798674222140 false (.node 262920356736535382124800935744873762454703793145409531700702970642784176842324860052454739773101894158571865382230809942808113941203982894505723163635065708411696208837094816404427935057162952245800798858133761376545327597658423531327813733989565658989848081202249 false (.node 21230240344397513119086155882977102464378447952300476416670758358293159255785677021155383852980924411258126954131569838040131025755886541773671806018253189360950006146836490428114568569172571396693310657210884834753498910670220150517911274824161025524598145449068299146883137828694994114839633 false (.node 1122730136314852672467364309215120371588786579414030 false (.node 3521526885163036661358619877963058760495916780962971987901880197317336232085986209571408560876851130240842619768817092892029883608806677563465440064122995726831518070490258721073560112994974052727467412985971578314008090553539349623354925845079623022519612229395748190792308339568806586564590250038811236605841152729476208018267212353007707505532074199752686231401664226935148313194385681138710121341961765915762 true .nil (.node 1731585 true (.node 17213426691 true .nil .nil) .nil)) (.node 78056692248036529049978771623797540628309004 false (.node 209945900215526945804056163105230986198897990356810673908332944930761274450033707101533118761959374904970535240719985766560701343728759729553554048357055168302095689808032765286465002124164228992221012243940130528324773565806260812957400920541491836194803263592003185499975098416502104222754817093135645239820256382419973136633704141859069891028240480284546520165106488865996515502052518448446961338027120 true .nil (.node 29094123588611 true .nil .nil)) .nil)) (.node 3847339010 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346898408861970931047225099512350159551998265034337380814484300509269199897 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 10843723815939 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 187951983690921276982825420175275993211716206020410255446258114418957360807387393226856236635710669775091180099950376050725390400126027005004173057590926865495942780348070367773626017166523525717514416129708998135097775628606696540721921997956713740589237887626226559412862939042034041792579127677284821315846732829490211662396086208918086125287902305 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 6169398096899 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1164578131874164266566132818399133637001308773908829124674132442608351014510445956168955970128588104463367690600262966080384913319655128943017842494628450208595348362419866640139396950769258524539212287381271195300481257609316641856 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 12858643671374503870474851200580948133844590605984742227700753 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 187117892657617695175194166225598654771133476357134 true (.node 4836884158379996202677255 true .nil .nil) (.node 390108810722064281096461489724127326682900311519999622886671685980676812123086716390700949400847355037675416483360718618527241710205625288399179387891425648546085749847120814458616106990379109302942746807417964219651944058339959338621703673758350714529615847299035272266 true .nil .nil)) .nil) (.node 3258489626798127512682135032684587151907522781104870641695413172504446423426536544113793093168021171458008322245225295924055474421842981434576097802964170232167630041757739341135433896500656212393714940572479370811594099941037364799526267824229799546254103623 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 554882219517613539946447691179595346771501852847507263208237953067663132538168621641169026075301584452183442708135864233126432571432801399726432477693853562204724033161149700064323739038406868806410899205403324522681681539862380909222954013298144548063571974029357231960219961983642541372239642572454757704553350159845695634232070995487399645811696079545752329364988202200495621502235397236118448921646734584244850493039102934394914953132838627111944575309431199215864875836841913435846361372174903902164914906625251603570114450638993121643266437218553374183969287144360292039174600486158175485706954407866663719283036621653431896896766560119754103277480790503792824639144943772641975400352550084065498213569882235525732957019903721009416520232718522220827265211360125904364078017777511848222518538675756281251255415204587523265973427267210254772336091703228281786451538621770672904070153680232525699419744759503284456526185814926412894381722506281406287332629936767268684958932583237770152364473218391137636642806382541779282928247565717449495521194286716747379519220524171537283780419417567079830349663831634572957472982430420457584774177764166151835059977505439275344756549026698277764934690865663017791341343590770567825765605415478231409851050669683411211471710442487540370932454783359745207618776150850022787050080978348556053154796618959269139685754109697531485937801857788646166266102314835962176127159359254184278693905544982007851242772702122146540444318703955923451396774307883344293143048514240558472724382274849221812327451447506289505351791564811893880051021967956420060329927542622787086014976430108884380592242060752407846453946738035012726594766901737347173338913505663490907543361455840383319349864080880633818445186403484985780881099059258778143402159029371180855810784718044689708963772501493 true .nil .nil))))
def atlas28Trie_15 : WordTrie := (.node 2687962357312604242639004611726488703926983658033465977901584382958502913418971634738648605647379956646229796672586683917042590738405659553586431499648110896653826785754177747695629390023294670409686399940604522614362483068019674012063807935529519383834969159 false (.node 1392295584592445776905374707659024772426640685047717259833837515119242319088839520257747836289223763534109227177580973059833446652131142331508565162534535343441278636072890801235829222273537905178475362067034534470724366923137769033331274141192419954717214507558617648145968064222643451706296680877638740 false (.node 7937712053429894748467678179786998963561021253316312787274389426862047860405300615713411450207514075669354926409415356472650797070561752506003094510555701399097445514671247203849420368158308647255773574212062279746539120633219489231754099934896241640239267280123315101303691906820717190291515623506403362942557230602506932596160448584678997087 false (.node 645933551672429263501842532172932995303684923567616790895406826092587170233240627063786942751313026946013479911966591107873869641338925459999643010719296913726651846548924738015208256694664307125796182372288100079221780065958949065127487200487957066761606837168678698658135570052770116984182665821344917320044547402525223522309927820412014716967381136900288243490468398183 false (.node 4598702638345636546426324210545133042027675879213499407 true .nil (.node 52956987908272679933042927298039357383788579564860601798218707490829877353320203519460668281452826123301754684158758480558102378083697181403424938962585833368010135186885770892052705187304638979803474193675201449935135853224222178549424006572750822104742589134695996389736612244237907838637889446643108941581120783943160578120455544578803779056959409690381482052869440220990265013755197565468411345118922314269274568095884094826173082314788989719709378339078402231511055571320729424706960920705052422206756716684509187216 true .nil .nil)) (.node 5701757954 true (.node 17213426691 true .nil .nil) .nil)) (.node 15586844558339 true (.node 17213426691 true .nil .nil) .nil)) (.node 8884614581251 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 579171765595722680032128583115200881673861962751335747404916263966546223286109785014621780275049661277076529962430084278438100931749770817058985757634145487604843199770344506730537965980899692420339935765999111054085349313336046615611112174239131021555542995405272131260059550560029429620357760213210866695521404152920 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 766434888325602046874348707741380190464140694568158223 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 798873171714378782484105425646437031836152506266171509265288614725489474273348944155128015590072108833368796088240801157121248147931574168164006418676794072867314725147081945352968531552118271473514595729913576878119521042794252959405082142968350698536505325010692640119883 false (.node 522487707832232663970222602166269304009115707004716063305694638454064295704718442551921009337508180204935233889324865284054454999797355856852173737421610893334029176292531541041 false (.node 934735866706005422516346849492279550434283945771123171306963611408345878555784965637662008859710323854317198635892196714452101085163334698603700542499982619745417777465048534288861316900183478454042575526765555950926767401232082460993879275249771589 false (.node 433233652023062267395050527478644074014299130360831393957089380951773875351459592647194876895747113217324023656237506112646250691113532095828537405226478491045605716179717288143315154474253464577332080639960829602716017839294362435992295107928842645592858501633008889850398402757025518558896329802037318879044505894636077109126694958464327323734057106652720165445362375578370613357539501184782911843389145341250422822854968201184505154979949363499862980042861435742107886888741819610350856870190701054547537001860362515647932895889097993365013236017299045647897926172103077411938891586209907307930572527857774054270458377102376259478668592740372074510522140732986922621249646960167803938782619433887044998651173390876105393881694377087600359448902365176250435156949913708617732144679230762820017715542481435850582237337925229116284917050672188121287478578521567207098578471209012372942269858998976893084641450316661311910019498760983297879450633445110740251840488956222727136320162649999121118350695352077181527947498869493020 true .nil (.node 24935386926083 true .nil .nil)) (.node 4057115650 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 11324919587843 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 114840556646902212721551237392704746137740384451342681144368666825717636237986812655252297578513131009564132996571706345066318549126557286943308512576272492865973731419629902864237679807451666555024513834815808343754133527055393373891158536385595460889942514565450949616880461488952136777491875862912211172666627166476912753673442494626909 false (.node 41221873220027249732921883708345953050091438753135810251688486729588753086391266017385721101434034244601223907243960459326268391573548430985650285420662432773284424789040178768219931387406459819448358210620812789824368316109324829012315404543357034790420117922404238000898346094062664829002580808501283683521627012180667539995096365092813901941847800760868314350552664900302170834026 false (.node 241510534650696873875207958504674653653080787124207547578236204329405728032730083773806421795499622199914322248854667188131289565488578964037164202904032927463754484434713931385152865795793847109498119733910536873078093050132100393430274142814479665573396475191833866259175930021270294840571943375230454863175568354241170348232632459579569428922894016175361761837282135463861969327908847058255646287637098215221611014227061 true .nil (.node 23182545191939 true .nil .nil)) (.node 12837142481923 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 78859388134345168210640237128456690505561715958693918079620295652828072282627580449562954002146645471242417980735141618173380775156142721543811573054832309499911963518839612797478760627385083503486028787542396378011790054712106716626929277623556047101740022760492822195768888190836025796075694759598811008889142426021010134369914251338281205111170999732996362928583356175622759905317544315573792801273185729512031751655216497083556816283733806996044523057722495 false (.node 4411071615765909197550324255993868005435255753619855121801541090315648976265882119269804499397121468307498437040608860265439374144190521081427730752508842564216044222041048547297430822887995197025485095415463471506758294896676465804569497822909484807055023072220506938443 true (.node 17213426691 true .nil .nil) (.node 16068040330243 true (.node 17213426691 true .nil .nil) .nil)) (.node 293341829508890990157268548641522365715692610693903351707660152173030768408212062699352926519826458506273658590022719540694454954133108642356108778802612679899697740691340444511725714304039684595475743234427125868449126258742447333122026559750236419488287752741079247028214378022208196366189976583423425016636280380117110910277304557641242158422215540468739402394891597178450089255113869626116736785439855086705 false (.node 5003819781271106821230985016266229343108195541104342331769454848254643192396553381702007036096943927424946419518494329686475937177159145329729449265549224664430787271202222389305173311999543518470117156382046919708275775426056709316567386371209728347739130533466048279964663146562640190586402230010375334388367330027153336341839211690907334065549440622189680403368008832782016622010732254143390625530486383691228399292475410784912233538639584090515937789244666086529 true .nil (.node 18886310853635 true (.node 17213426691 true .nil .nil) .nil)) (.node 27873038375968929193854483016194092107230470667714329105520864184175736734720577716025138922990095874169448436015503068360715526427977093172374148477931749540431155780434314257718662540314519919672372986133321887430727526750310907989095284358037252878398136123351893270711473410865447386199277912254321024372791136681497244003346319842902370382826514525884330764826256518253161424694473871977911606891189737712522482992365436962910121954133986802103105726289753076271083135797914112860191616684397980470487397572913277836423929073420027036600378458713608689254641857678807096431983793978545850349278384782445025560605568312681438491823 false (.node 133172709666196885052307905840773315603439382747478495955664482682580779156357575974756897997004708470545112181034865869258660515024981763131755213272007282404160048447870683328377756991391466369677920501647798672760112079313580146250812593493340183586488478840361364090633920718183045576433860582941606603213678250180068949663224616562063486814155873 true .nil (.node 23663740963843 true .nil .nil)) (.node 762833441068522536566531379710762986739370251078264762498180609317244025282268887086647960786066410362370121132448888887299884609034221706434238723688315889981275771241897184082471324466905271548053222906423895297220006433588039996744937863234580580241670019603255873142882012233766774537734070122831062914931049058003243244451646013719509352834165412455538169930602646240389228537438010029747134764446082779169212960389414835554808380779286955024311778480015367086066842420037813381 false (.node 4598702638345636546426324210545133042027543903265428495 true .nil (.node 19056809630868293225092473540965912112139 true (.node 4836884158379996202677255 true (.node 194548402498834978734106168118359235945492623802179177459967793952008363110427085261551626120042576910316098936154334540535659827079977184885755633758657267601752181771849712541371166796835574670602873851102766392595337875677033797373835705392199867195420379736875909444053099369368356055133643835726619635726945278527562720098179470794681085203962929677249094532929030978488640356132307230700509332498542864293604386627186470203528712514343014208797104586837328226259535819907699252051603900337895648212550011348878046981885971750896934221333719374711339714695370155851799586233505 true .nil .nil) .nil) .nil)) (.node 13179055933830847515577928329120921121633041900169344554803604894398249717335593972476003567002923352338631437721278660153906973475893492380873675376556635873188818476059349204136369215903797314327328203300468480873801719993711522947785950374631208031571399138486432366149036089882916171603678368327547646870963603285831576403864517388824767100065450651012871768836233182151989451626721433435109332073064766740796515708923714555769677325079170774497742889442360578979007573006049212691542738511594731888130273166021543288902028119066923776852010528813651774540485718515387444227981113028935763108 true (.node 4836884158379996202677255 true .nil .nil) .nil))))))))
def atlas28Trie : Fin 16 → WordTrie
  | ⟨0, _⟩ => atlas28Trie_0
  | ⟨1, _⟩ => atlas28Trie_1
  | ⟨2, _⟩ => atlas28Trie_2
  | ⟨3, _⟩ => atlas28Trie_3
  | ⟨4, _⟩ => atlas28Trie_4
  | ⟨5, _⟩ => atlas28Trie_5
  | ⟨6, _⟩ => atlas28Trie_6
  | ⟨7, _⟩ => atlas28Trie_7
  | ⟨8, _⟩ => atlas28Trie_8
  | ⟨9, _⟩ => atlas28Trie_9
  | ⟨10, _⟩ => atlas28Trie_10
  | ⟨11, _⟩ => atlas28Trie_11
  | ⟨12, _⟩ => atlas28Trie_12
  | ⟨13, _⟩ => atlas28Trie_13
  | ⟨14, _⟩ => atlas28Trie_14
  | ⟨15, _⟩ => atlas28Trie_15
  | ⟨_ + 16, h⟩ => by omega
def W_Atlas28 (w : Word) : Prop := ∃ (c : Fin 16) (ns : List Nat), TrieMem ns (atlas28Trie c) ∧ w = decWord ns
def B_Atlas28 (w : Word) : Prop := ∃ (c : Fin 16) (ns : List Nat), TrieMem ns (atlas28Trie c) ∧ w = invWord (decWord ns)
theorem Atlas28_inv_iff (w : Word) : B_Atlas28 w ↔ W_Atlas28 (invWord w) := by
  constructor
  · rintro ⟨c, ns, hm, rfl⟩; rw [invWord_invWord]; exact ⟨c, ns, hm, rfl⟩
  · rintro ⟨c, ns, hm, hw⟩; exact ⟨c, ns, hm, by rw [← hw, invWord_invWord]⟩

def atlas28ObsU : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 49, .neg 33, .neg 39, .pos 1, .pos 33, .neg 38, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 63, .neg 33, .neg 39, .neg 44, .neg 51, .neg 59, .pos 1, .pos 51, .pos 44, .pos 39, .pos 33, .neg 58, .neg 67, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 58, .neg 33, .neg 39, .neg 44, .neg 51, .pos 1, .pos 44, .pos 39, .pos 33, .neg 50, .neg 62, .pos 1, .pos 50, .neg 33, .neg 39, .neg 44, .pos 1, .pos 39, .pos 33, .neg 49, .neg 57, .neg 106, .neg 122, .neg 142, .neg 167, .neg 1, .pos 7, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 49, .neg 33, .neg 39, .pos 1, .pos 33, .neg 38, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1]
  | ⟨_ + 3, h⟩ => by omega
def atlas28ObsV : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 49, .neg 33, .neg 39, .pos 1, .pos 33, .neg 38, .neg 56]
  | ⟨1, _⟩ => [.pos 816, .pos 672, .pos 550, .pos 450, .pos 56, .pos 38, .neg 33, .neg 1, .pos 39, .pos 33, .neg 49, .neg 1, .pos 57, .pos 49, .neg 33, .neg 39, .neg 1, .pos 44, .pos 39, .pos 33, .neg 50, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 62, .pos 50, .neg 33, .neg 39, .neg 44, .neg 1, .pos 51, .pos 44, .pos 39, .pos 33, .neg 58, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 67, .pos 58, .neg 33, .neg 39, .neg 44, .neg 51, .neg 1, .pos 59, .pos 51, .pos 44, .pos 39, .pos 33, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 80, .pos 63, .neg 33, .neg 39, .neg 44, .neg 51, .neg 59, .neg 1, .pos 64, .pos 59, .pos 51, .pos 44, .pos 39, .pos 33, .neg 73, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 81, .pos 73, .neg 74, .neg 373]
  | ⟨2, _⟩ => [.pos 92, .pos 83, .pos 77, .pos 71, .pos 56, .pos 38, .neg 33, .neg 1, .pos 39, .pos 33, .neg 49, .neg 1, .pos 57, .pos 49, .neg 33, .neg 39, .neg 1, .pos 44, .pos 39, .pos 33, .neg 50, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => by omega
def atlas28ObsM1 : Word := [.pos 1]
def atlas28ObsM2 : Word := [.pos 38]
def atlas28ObsM3 : Word := [.neg 33]
def atlas28ObsPre : Word := [.pos 3, .neg 5]
def atlas28ObsTail : Word := [.neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
def atlas28ObsP1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 73, .neg 33, .neg 39, .neg 44, .neg 51, .neg 59, .neg 64, .pos 1, .pos 59, .pos 51, .pos 44, .pos 39, .pos 33, .neg 63, .neg 80, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7]
  | ⟨2, _⟩ => [.pos 81, .pos 73, .neg 74, .neg 87, .pos 1, .pos 74, .neg 33, .neg 39, .neg 44, .neg 51, .neg 59, .neg 64, .neg 1, .pos 6, .neg 7, .pos 1, .pos 64, .pos 59, .pos 51, .pos 44, .pos 39, .pos 33, .neg 73, .neg 81, .neg 118, .neg 145, .neg 170, .neg 206, .neg 1, .pos 7, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 73, .neg 33, .neg 39, .neg 44, .neg 51, .neg 59, .neg 64, .pos 1, .pos 59, .pos 51, .pos 44, .pos 39, .pos 33, .neg 63, .neg 80, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7]
  | ⟨_ + 3, h⟩ => by omega
def atlas28ObsQ1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 33, .neg 38, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨1, _⟩ => [.pos 184, .pos 153, .pos 130, .pos 113, .pos 80, .pos 63, .neg 33, .neg 39, .neg 44, .neg 51, .neg 59, .neg 1, .pos 64, .pos 59, .pos 51, .pos 44, .pos 39, .pos 33, .neg 73, .neg 1, .pos 81, .pos 73, .neg 74, .neg 99]
  | ⟨2, _⟩ => [.pos 345, .pos 288, .pos 235, .pos 132, .pos 80, .pos 63, .neg 33, .neg 39, .neg 44, .neg 51, .neg 59, .neg 1, .pos 64, .pos 59, .pos 51, .pos 44, .pos 39, .pos 33, .neg 73, .neg 1, .pos 81, .pos 73, .neg 74, .neg 99, .neg 1, .pos 163, .pos 99, .pos 74, .neg 73, .neg 81, .neg 1, .pos 118, .pos 81, .pos 73, .neg 33, .neg 39, .neg 44, .neg 51, .neg 59, .neg 64, .neg 1, .pos 7, .neg 6, .pos 1, .pos 64, .pos 59, .pos 51, .pos 44, .pos 39, .pos 33, .neg 74, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => by omega
def atlas28ObsP2 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 56]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 50, .neg 33, .neg 39, .neg 44, .pos 1, .pos 39, .pos 33, .neg 49, .neg 57, .pos 1, .pos 49, .neg 33, .neg 39, .pos 1, .pos 33, .neg 38, .neg 56, .neg 71, .pos 1, .pos 56]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 33, .neg 38, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 56]
  | ⟨_ + 3, h⟩ => by omega
def atlas28ObsQ2 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 33, .neg 1, .pos 39, .pos 33, .neg 49, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 57, .pos 49, .neg 33, .neg 39, .neg 1, .pos 44, .pos 39, .pos 33, .neg 50, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 62, .pos 50, .neg 33, .neg 39, .neg 44, .neg 1, .pos 51, .pos 44, .pos 39, .pos 33, .neg 58, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 67, .pos 58, .neg 33, .neg 39, .neg 44, .neg 51, .neg 1, .pos 59, .pos 51, .pos 44, .pos 39, .pos 33, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 80, .pos 63, .neg 33, .neg 39, .neg 44, .neg 51, .neg 59, .neg 1, .pos 64, .pos 59, .pos 51, .pos 44, .pos 39, .pos 33, .neg 73, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 81, .pos 73, .neg 74, .neg 449]
  | ⟨1, _⟩ => [.neg 33, .neg 1, .pos 39, .pos 33, .neg 49, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.neg 33, .neg 1, .pos 39, .pos 33, .neg 49, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 105, .pos 94, .pos 84, .pos 78, .pos 57, .pos 49, .neg 33, .neg 39, .neg 1, .pos 44, .pos 39, .pos 33, .neg 50, .neg 1, .pos 62, .pos 50, .neg 33, .neg 39, .neg 44, .neg 1, .pos 51, .pos 44, .pos 39, .pos 33, .neg 58, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => by omega
def atlas28ObsP3 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 62, .pos 50]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 63, .neg 33, .neg 39, .neg 44, .neg 51, .neg 59, .pos 1, .pos 51, .pos 44, .pos 39, .pos 33, .neg 58, .neg 67, .pos 1, .pos 58, .neg 33, .neg 39, .neg 44, .neg 51, .pos 1, .pos 44, .pos 39, .pos 33, .neg 50, .neg 62, .neg 85, .neg 95, .neg 107, .neg 123, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 62, .pos 50]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 33, .neg 38, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 56, .pos 38, .neg 33, .neg 1, .pos 39, .pos 33, .neg 49, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 57, .pos 49, .neg 33, .neg 39, .neg 1, .pos 44, .pos 39, .pos 33, .neg 50, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 62, .pos 50]
  | ⟨_ + 3, h⟩ => by omega
def atlas28ObsQ3 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 39, .neg 44, .neg 1, .pos 51, .pos 44, .pos 39, .pos 33, .neg 58, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 67, .pos 58, .neg 33, .neg 39, .neg 44, .neg 51, .neg 1, .pos 59, .pos 51, .pos 44, .pos 39, .pos 33, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 80, .pos 63, .neg 33, .neg 39, .neg 44, .neg 51, .neg 59, .neg 1, .pos 64, .pos 59, .pos 51, .pos 44, .pos 39, .pos 33, .neg 73, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 81, .pos 73, .neg 74, .neg 216]
  | ⟨1, _⟩ => [.neg 39, .neg 44, .neg 1, .pos 51, .pos 44, .pos 39, .pos 33, .neg 58, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 263, .pos 218, .pos 180, .pos 152, .pos 67, .pos 58, .neg 33, .neg 39, .neg 44, .neg 51, .neg 1, .pos 59, .pos 51, .pos 44, .pos 39, .pos 33, .neg 63, .neg 1, .pos 80, .pos 63, .neg 33, .neg 39, .neg 44, .neg 51, .neg 59, .neg 1, .pos 64, .pos 59, .pos 51, .pos 44, .pos 39, .pos 33, .neg 73, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 81, .pos 73, .neg 74, .neg 129]
  | ⟨2, _⟩ => [.neg 39, .neg 44, .neg 1, .pos 51, .pos 44, .pos 39, .pos 33, .neg 58, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 169, .pos 144, .pos 124, .pos 109, .pos 67, .pos 58, .neg 33, .neg 39, .neg 44, .neg 51, .neg 1, .pos 59, .pos 51, .pos 44, .pos 39, .pos 33, .neg 63, .neg 1, .pos 80, .pos 63, .neg 33, .neg 39, .neg 44, .neg 51, .neg 59, .neg 1, .pos 64, .pos 59, .pos 51, .pos 44, .pos 39, .pos 33, .neg 73, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => by omega

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private theorem atlas28Trie_0_ok : checkTrieNfa4 m4_3 atlas28Signed atlas28Trie_0 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas28Trie_1_ok : checkTrieNfa4 m4_3 atlas28Signed atlas28Trie_1 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas28Trie_2_ok : checkTrieNfa4 m4_3 atlas28Signed atlas28Trie_2 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas28Trie_3_ok : checkTrieNfa4 m4_3 atlas28Signed atlas28Trie_3 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas28Trie_4_ok : checkTrieNfa4 m4_3 atlas28Signed atlas28Trie_4 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas28Trie_5_ok : checkTrieNfa4 m4_3 atlas28Signed atlas28Trie_5 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas28Trie_6_ok : checkTrieNfa4 m4_3 atlas28Signed atlas28Trie_6 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas28Trie_7_ok : checkTrieNfa4 m4_3 atlas28Signed atlas28Trie_7 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas28Trie_8_ok : checkTrieNfa4 m4_3 atlas28Signed atlas28Trie_8 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas28Trie_9_ok : checkTrieNfa4 m4_3 atlas28Signed atlas28Trie_9 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas28Trie_10_ok : checkTrieNfa4 m4_3 atlas28Signed atlas28Trie_10 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas28Trie_11_ok : checkTrieNfa4 m4_3 atlas28Signed atlas28Trie_11 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas28Trie_12_ok : checkTrieNfa4 m4_3 atlas28Signed atlas28Trie_12 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas28Trie_13_ok : checkTrieNfa4 m4_3 atlas28Signed atlas28Trie_13 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas28Trie_14_ok : checkTrieNfa4 m4_3 atlas28Signed atlas28Trie_14 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas28Trie_15_ok : checkTrieNfa4 m4_3 atlas28Signed atlas28Trie_15 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas28Trie_all_ok : ∀ c : Fin 16, checkTrieNfa4 m4_3 atlas28Signed (atlas28Trie c) true [0] m4_1 false [] = true
  | ⟨n, hn⟩ => by
    match n, hn with
    | 0, _ => exact atlas28Trie_0_ok
    | 1, _ => exact atlas28Trie_1_ok
    | 2, _ => exact atlas28Trie_2_ok
    | 3, _ => exact atlas28Trie_3_ok
    | 4, _ => exact atlas28Trie_4_ok
    | 5, _ => exact atlas28Trie_5_ok
    | 6, _ => exact atlas28Trie_6_ok
    | 7, _ => exact atlas28Trie_7_ok
    | 8, _ => exact atlas28Trie_8_ok
    | 9, _ => exact atlas28Trie_9_ok
    | 10, _ => exact atlas28Trie_10_ok
    | 11, _ => exact atlas28Trie_11_ok
    | 12, _ => exact atlas28Trie_12_ok
    | 13, _ => exact atlas28Trie_13_ok
    | 14, _ => exact atlas28Trie_14_ok
    | 15, _ => exact atlas28Trie_15_ok
    | _ + 16, h => omega

private theorem atlas28_obs_diag : ∀ i : Fin 3, W_Atlas28 (atlas28ObsU i ++ atlas28ObsV i)
  | ⟨0, _⟩ => ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨4, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem atlas28_obs_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas28 (atlas28ObsU i ++ atlas28ObsV j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨15, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
  · exact ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
  · exact ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))), by rfl⟩
private theorem atlas28_obs_ann : ∀ i : Fin 3, B_Atlas28 (atlas28ObsU i ++ ((List.replicate (4 + 1) atlas28ObsM1 ++ [atlas28ObsM2, atlas28ObsM3]).flatten ++ atlas28ObsTail))
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem atlas28_obs_pre : W_Atlas28 (atlas28ObsPre ++ atlas28ObsTail) :=
  ⟨⟨10, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))), by rfl⟩
private theorem atlas28_obs_p1_diag : ∀ i : Fin 3, W_Atlas28 ((atlas28ObsP1 i ++ atlas28ObsM1) ++ atlas28ObsQ1 i)
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨5, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨13, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem atlas28_obs_p1_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas28 ((atlas28ObsP1 i ++ atlas28ObsM1) ++ atlas28ObsQ1 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨14, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))), by rfl⟩
  · exact ⟨⟨6, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))), by rfl⟩
  · exact ⟨⟨6, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))), by rfl⟩
private theorem atlas28_obs_p2_diag : ∀ i : Fin 3, W_Atlas28 ((atlas28ObsP2 i ++ atlas28ObsM2) ++ atlas28ObsQ2 i)
  | ⟨0, _⟩ => ⟨⟨12, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem atlas28_obs_p2_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas28 ((atlas28ObsP2 i ++ atlas28ObsM2) ++ atlas28ObsQ2 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
  · exact ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))), by rfl⟩
  · exact ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))), by rfl⟩
private theorem atlas28_obs_p3_diag : ∀ i : Fin 3, W_Atlas28 ((atlas28ObsP3 i ++ atlas28ObsM3) ++ atlas28ObsQ3 i)
  | ⟨0, _⟩ => ⟨⟨12, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨5, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem atlas28_obs_p3_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas28 ((atlas28ObsP3 i ++ atlas28ObsM3) ++ atlas28ObsQ3 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨14, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))), by rfl⟩
  · exact ⟨⟨6, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))), by rfl⟩
  · exact ⟨⟨6, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))), by rfl⟩
end

/-- Concrete `EmThreeFactorObsSchema 4` (`1^5`, standalone active `e4`) instantiation on `ZeroC_k6_d7_e4(6734)`! -/
def atlas28ObsE4Schema : EmThreeFactorObsSchema 4 W_Atlas28 B_Atlas28 where
  u := atlas28ObsU; v := atlas28ObsV; hdiag := atlas28_obs_diag; hupper := atlas28_obs_upper
  m1 := atlas28ObsM1; m2 := atlas28ObsM2; m3 := atlas28ObsM3; pre := atlas28ObsPre; tail := atlas28ObsTail
  hann := atlas28_obs_ann; hpre := atlas28_obs_pre
  p1 := atlas28ObsP1; q1 := atlas28ObsQ1; hdiag1 := atlas28_obs_p1_diag; hupper1 := atlas28_obs_p1_upper
  p2 := atlas28ObsP2; q2 := atlas28ObsQ2; hdiag2 := atlas28_obs_p2_diag; hupper2 := atlas28_obs_p2_upper
  p3 := atlas28ObsP3; q3 := atlas28ObsQ3; hdiag3 := atlas28_obs_p3_diag; hupper3 := atlas28_obs_p3_upper

theorem atlas28NFA4_certifies : NFAPromiseCertifies atlas28NFA4 W_Atlas28 B_Atlas28 := by
  constructor
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_3 atlas28Signed rfl (atlas28Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact (evalNfa4Nat_iff m4_3 atlas28Nfa4OpNat ns hpd.1).mp hc.2.1
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_3 atlas28Signed rfl (atlas28Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    intro hacc
    rw [← decWord_invWordNat hpd.1] at hacc
    have ht := (evalNfa4Nat_iff m4_3 (signedOpAt atlas28Signed) (invWordNat ns) (invWordNat_ge_one hpd.1)).mpr hacc
    rw [hc.2.2] at ht; cases ht

/-- Concrete `ActiveEmSideBSchema 4` instantiation for `ZeroC_k6_d7_e4(6734)`! -/
def atlas28SideBSchema : ActiveEmSideBSchema 4 W_Atlas28 B_Atlas28 where
  obs := atlas28ObsE4Schema
  A4 := atlas28NFA4
  hA4 := atlas28NFA4_certifies

/-- `[机证]` 28TH ATLAS FAMILY `ZeroC_k6_d7_e4(6734)` (`38`c / `46` AST, `2,936` UNFILTERED WORDS):
    Direct instantiation of `theorem_general_em_3factor_obs_forces_rK_ge_4_every_field` at `m = 4` (`1^5`)
    proves `4 <= r_K` over EVERY `[FieldK K]` (char 0 AND every finite characteristic)! -/
theorem theorem_Atlas28_ZeroCK6D7E4_rK_ge_4_every_field (K : Type) [FieldK K] :
    utZeroCK6D7E4.isClosed 0 = true ∧
    utZeroCK6D7E4.astSize = 46 ∧
    (∀ w, B_Atlas28 w ↔ W_Atlas28 (invWord w)) ∧
    (∀ w, W_Atlas28 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas28 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas28 B_Atlas28) := by
  refine ⟨utZeroCK6D7E4_isClosed, utZeroCK6D7E4_astSize, Atlas28_inv_iff, ?_, ?_,
    theorem_general_em_3factor_obs_forces_rK_ge_4_every_field K 4 W_Atlas28 B_Atlas28 atlas28ObsE4Schema⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_3 atlas28Signed rfl (atlas28Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_3 atlas28Signed rfl (atlas28Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩

/-- `[机证]` 28TH ATLAS FAMILY CROWN JEWEL (`ZeroC_k6_d7_e4(6734)`, `38`c / `46` AST, `2,936` UNFILTERED WORDS):
    Direct instantiation of `theorem_universal_dormant_vs_active_em_dichotomy` at `m = 4` proves
    EXACT Side-B `4 = r_K = r_+ = r_NFA` over EVERY `[OrderedFieldK K]` (pushing cumulative Atlas to `41,186` words)! -/
theorem theorem_Atlas28_ZeroCK6D7E4_exact_rK_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utZeroCK6D7E4.isClosed 0 = true ∧
    utZeroCK6D7E4.astSize = 46 ∧
    (∀ w, B_Atlas28 w ↔ W_Atlas28 (invWord w)) ∧
    (∀ w, W_Atlas28 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas28 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas28 B_Atlas28) ∧
    SignedPromiseCertifies (nfaToNonNeg K atlas28NFA4).rep W_Atlas28 B_Atlas28 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_Atlas28 B_Atlas28) ∧
    NonNegPromiseCertifies (nfaToNonNeg K atlas28NFA4) W_Atlas28 B_Atlas28 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_Atlas28 B_Atlas28) ∧
    NFAPromiseCertifies atlas28NFA4 W_Atlas28 B_Atlas28 := by
  have hbase := theorem_Atlas28_ZeroCK6D7E4_rK_ge_4_every_field K
  have hdich := (theorem_universal_dormant_vs_active_em_dichotomy K).2 4 W_Atlas28 B_Atlas28 atlas28SideBSchema
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1,
    hdich.1, hdich.2.1, hdich.2.2.1, hdich.2.2.2.1, hdich.2.2.2.2.1, hdich.2.2.2.2.2⟩

end Track67E2Atlas28SideB
