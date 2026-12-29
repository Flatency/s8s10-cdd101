/-!
# Sprint 69E1 Pillar 2 (32/32 Global Unfiltered Atlas Milestone — `50,672 > 50,000` Unfiltered Words!):
#   `Cpl_XL7_zc6e4(7075)` (`40`c / `48` AST, `3,024` Unfiltered Words)
#   Coupled-Left Active-`e4` `1^5` Side-B Closure `omega = 3 < 4 = r_K = r_+ = r_NFA` — Pure-Kernel Constructive Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  100% constructive foundations (strictly `[propext, Quot.sound]` only!).
* **32ND ATLAS FAMILY (`Cpl_XL7_zc6e4(7075)`) — COMPLETES `32 / 32` & SMASHES THE `50,000` UNFILTERED WORDS MILESTONE (`50,672` TOTAL!)**:
  `utCplXL7Zc6E4 = (\x. x (L_7 x)) zc6_e4` (`40`c / `48` AST, zero Church numerals, `K_4`-free `omega = 3`!)
  instantiates `ActiveEmSideBSchema 4` (`m = 4`, `mid = [1, 1, 1, 1, 1, 45, -40]`,
  `1,512` pos + `1,512` neg = `3,024` unfiltered words, verified via pure-kernel `3.20x`-compressed
  Radix Prefix Trie `WordTrie` + zero-check signed-pair `T2048` NFA4 table with `132` custom letters!) and proves:
  1. `theorem_Atlas32_CplXL7Zc6E4_rK_ge_4_every_field`: `4 <= r_K` over EVERY `[FieldK K]`;
  2. `theorem_Atlas32_CplXL7Zc6E4_exact_rK_rplus_rNFA_4`: exact Side-B `4 = r_K = r_+ = r_NFA` over EVERY `[OrderedFieldK K]`!
-/

namespace Track69E1Atlas32SideB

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
-- SECTION 6: 32ND ATLAS FAMILY `Cpl_XL7_zc6e4(7075)` (`40`c / `48` AST, `3,024` WORDS)
--   COUPLED-LEFT ACTIVE-`e4` `1^5` OBSTRUCTION SIDE-B CLOSURE (`4 = r_K = r_+ = r_NFA`)
--   COMPLETES `32 / 32` GLOBAL UNFILTERED ATLAS (`50,672 > 50,000` UNFILTERED WORDS!)
-- ============================================================================

def utZc6E4Body : UTerm := (.lam (.lam (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 5)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.app (.var 5) (.app (.var 6) (.var 0))))))) (.app (.var 1) (.var 0)))))))))))
def utDriverXL7 : UTerm :=
  .lam (.app (.var 0)
    (.app (.app (.app (.app (.app (.app (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0)))

/-- `40`-cell / `48`-AST zero-Church closed UTLC term `utCplXL7Zc6E4` (coupled-left active-`e4` Side-B family). -/
def utCplXL7Zc6E4 : UTerm := .app utDriverXL7 utZc6E4Body

theorem utCplXL7Zc6E4_isClosed : utCplXL7Zc6E4.isClosed 0 = true := rfl
theorem utCplXL7Zc6E4_astSize : utCplXL7Zc6E4.astSize = 48 := rfl

private def a32_d8 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a32_d64 : T64 Nfa4SignedOp := T64.mk a32_d8 a32_d8 a32_d8 a32_d8 a32_d8 a32_d8 a32_d8 a32_d8
private def a32_d512 : T512 Nfa4SignedOp := T512.mk a32_d64 a32_d64 a32_d64 a32_d64 a32_d64 a32_d64 a32_d64 a32_d64
private def a32_8_0_0_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨(.mat m4_0 m4_13 m4_0 m4_1), .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a32_8_0_0_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_0_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_0 m4_2 m4_1), (.mat m4_6 m4_1 m4_3 m4_1)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a32_8_0_0_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_0_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_4 m4_7 m4_2), (.mat m4_4 m4_13 m4_11 m4_11)⟩ ⟨(.mat m4_8 m4_0 m4_7 m4_12), (.mat m4_9 m4_3 m4_1 m4_1)⟩
private def a32_8_0_1_0 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_1 m4_3 m4_6 m4_4), (.mat m4_2 m4_11 m4_12 m4_0)⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_1 m4_0 m4_4 m4_8)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_5 m4_1 m4_2 m4_8), (.mat m4_9 m4_7 m4_15 m4_3)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a32_8_0_1_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_5 m4_2 m4_4 m4_1), (.mat m4_9 m4_12 m4_15 m4_8)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a32_8_0_1_2 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_1 m4_2 m4_4 m4_10), .id⟩ ⟨(.mat m4_4 m4_1 m4_4 m4_0), (.mat m4_11 m4_6 m4_5 m4_8)⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_8 m4_0 m4_1), (.mat m4_7 m4_2 m4_8 m4_0)⟩
private def a32_8_0_1_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a32_8_0_1_4 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_4 m4_12 m4_10 m4_12), (.mat m4_12 m4_13 m4_3 m4_3)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a32_8_0_1_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_0 m4_2 m4_1 m4_8)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a32_8_0_1_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a32_8_0_1_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a32_8_0_2_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a32_8_0_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨(.mat m4_1 m4_0 m4_4 m4_10), .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_0 m4_8 m4_4 m4_1), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_2_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a32_8_0_2_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a32_8_0_2_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_10 m4_0 m4_11 m4_14), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_2_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_2_6 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_14 m4_9 m4_11 m4_7), (.mat m4_4 m4_4 m4_11 m4_12)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_2_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨(.mat m4_10 m4_13 m4_9 m4_7), .full⟩ ⟨(.mat m4_12 m4_13 m4_11 m4_5), .full⟩ ⟨(.mat m4_13 m4_9 m4_9 m4_7), .full⟩ ⟨(.mat m4_8 m4_5 m4_9 m4_6), .id⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_13 m4_11 m4_1 m4_2)⟩ ⟨(.mat m4_10 m4_0 m4_9 m4_7), .id⟩
private def a32_8_0_3_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_0 m4_9 m4_0 m4_14), (.mat m4_14 m4_3 m4_5 m4_9)⟩ ⟨(.mat m4_14 m4_9 m4_2 m4_2), .id⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, .full⟩ ⟨.id, (.mat m4_0 m4_8 m4_2 m4_0)⟩
private def a32_8_0_3_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_3_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_14 m4_5 m4_2 m4_6), (.mat m4_14 m4_13 m4_0 m4_6)⟩
private def a32_8_0_3_3 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_8 m4_0 m4_0 m4_0), .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_3_4 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_6 m4_12 m4_2 m4_7), .id⟩ ⟨(.mat m4_4 m4_13 m4_11 m4_3), .id⟩ ⟨(.mat m4_6 m4_9 m4_1 m4_6), .id⟩ ⟨(.mat m4_15 m4_1 m4_6 m4_3), .full⟩ ⟨(.mat m4_8 m4_12 m4_8 m4_7), .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_4 m4_0 m4_11 m4_7), .id⟩ ⟨(.mat m4_13 m4_2 m4_11 m4_2), (.mat m4_14 m4_13 m4_9 m4_1)⟩
private def a32_8_0_3_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_12 m4_11 m4_7), .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_4 m4_13 m4_12 m4_7), (.mat m4_8 m4_9 m4_9 m4_9)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_3_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨(.mat m4_1 m4_0 m4_0 m4_0), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_3_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨(.mat m4_2 m4_0 m4_2 m4_0), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_4_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_12 m4_0 m4_11 m4_7), (.mat m4_7 m4_0 m4_11 m4_7)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_4_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_12 m4_13 m4_0 m4_7), .id⟩ ⟨(.mat m4_10 m4_9 m4_3 m4_5), .id⟩ ⟨(.mat m4_10 m4_13 m4_10 m4_2), .id⟩ ⟨.full, .id⟩ ⟨(.mat m4_8 m4_13 m4_8 m4_7), .id⟩
private def a32_8_0_4_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨(.mat m4_0 m4_9 m4_8 m4_2), .full⟩ ⟨(.mat m4_0 m4_0 m4_10 m4_4), .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_2 m4_12 m4_3 m4_7), (.mat m4_9 m4_9 m4_4 m4_3)⟩ ⟨(.mat m4_11 m4_8 m4_10 m4_10), (.mat m4_10 m4_5 m4_15 m4_7)⟩ ⟨.zero, .full⟩
private def a32_8_0_4_3 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.id, (.mat m4_0 m4_0 m4_8 m4_0)⟩ ⟨(.mat m4_1 m4_0 m4_4 m4_8), .id⟩ ⟨.full, .id⟩ ⟨(.mat m4_0 m4_1 m4_9 m4_10), .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_4_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.id, (.mat m4_1 m4_2 m4_4 m4_0)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_4_5 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_4 m4_13 m4_15 m4_7), .full⟩ ⟨(.mat m4_0 m4_1 m4_4 m4_8), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩
private def a32_8_0_4_6 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_14 m4_0 m4_1 m4_2), .full⟩ ⟨(.mat m4_0 m4_1 m4_0 m4_8), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_4_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_5_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_10 m4_15 m4_8 m4_7), .id⟩ ⟨(.mat m4_12 m4_13 m4_14 m4_5), .id⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_1), .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_8 m4_5 m4_8 m4_7), .id⟩
private def a32_8_0_5_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, (.mat m4_1 m4_8 m4_12 m4_8)⟩ ⟨(.mat m4_0 m4_0 m4_15 m4_1), .id⟩ ⟨(.mat m4_14 m4_1 m4_3 m4_1), .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨(.mat m4_12 m4_7 m4_10 m4_7), (.mat m4_10 m4_9 m4_3 m4_1)⟩ ⟨.zero, .full⟩
private def a32_8_0_5_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_5 m4_1 m4_2), .id⟩ ⟨.full, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_5_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.full, .id⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_5_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_1), .full⟩ ⟨(.mat m4_1 m4_1 m4_0 m4_5), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_5_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_4), .full⟩ ⟨(.mat m4_2 m4_2 m4_2 m4_14), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_5_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a32_8_0_5_7 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_0 m4_1 m4_8), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_6_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_10 m4_13 m4_11 m4_6), .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_13 m4_8 m4_7), .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a32_8_0_6_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, (.mat m4_1 m4_0 m4_5 m4_0)⟩ ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨(.mat m4_11 m4_13 m4_8 m4_7), (.mat m4_1 m4_0 m4_1 m4_2)⟩ ⟨(.mat m4_14 m4_12 m4_10 m4_3), .id⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, .full⟩
private def a32_8_0_6_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.full, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩
private def a32_8_0_6_3 : T8 Nfa4SignedOp := T8.mk ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_15 m4_3 m4_7), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_6_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_6_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_6_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.full, .full⟩
private def a32_8_0_7_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_7_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.id, .id⟩
private def a32_8_0_7_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_12 m4_0 m4_3), .id⟩ ⟨.id, (.mat m4_3 m4_3 m4_7 m4_3)⟩ ⟨.id, (.mat m4_1 m4_6 m4_1 m4_3)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_7_3 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_4), .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩
private def a32_8_0_7_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_1 m4_8 m4_7), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_0_7_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_0 m4_0 m4_1 m4_0), .full⟩ ⟨(.mat m4_1 m4_3 m4_0 m4_0), .id⟩
private def a32_8_0_7_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_1_0_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩
private def a32_8_1_0_2 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_1 m4_0 m4_2 m4_0), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_1_0_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩
private def a32_8_1_0_5 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_0 m4_1 m4_0), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_1_0_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_13 m4_8 m4_3), .id⟩
private def a32_8_1_0_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.full, (.mat m4_2 m4_3 m4_3 m4_3)⟩ ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨(.mat m4_0 m4_5 m4_1 m4_3), (.mat m4_9 m4_0 m4_15 m4_10)⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩
private def a32_8_1_1_0 : T8 Nfa4SignedOp := T8.mk ⟨.full, .zero⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_4), .full⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_4), .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_1_1_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩
private def a32_8_1_1_4 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_8 m4_13 m4_0 m4_11), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a32_8_1_1_5 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨(.mat m4_8 m4_12 m4_2 m4_7), (.mat m4_12 m4_9 m4_9 m4_9)⟩ ⟨(.mat m4_1 m4_8 m4_0 m4_4), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a32_8_1_1_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_1), .full⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_8), .full⟩ ⟨.zero, .full⟩
private def a32_8_1_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_2 m4_4 m4_4), .full⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_10), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_1_2_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩
private def a32_8_1_2_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_1_2_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_1 m4_0 m4_0), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_1_2_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨(.mat m4_0 m4_8 m4_0 m4_0), (.mat m4_0 m4_0 m4_0 m4_9)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩
private def a32_8_1_3_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_8 m4_13 m4_3), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_1_3_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_1_3_3 : T8 Nfa4SignedOp := T8.mk ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_1_3_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_2 m4_0 m4_0 m4_0)⟩ ⟨(.mat m4_14 m4_0 m4_0 m4_1), (.mat m4_0 m4_0 m4_0 m4_9)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_1_3_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_1_4_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a32_8_1_4_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_1_5_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_0 m4_0 m4_8 m4_0)⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_1), (.mat m4_0 m4_1 m4_0 m4_0)⟩
private def a32_8_1_5_1 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩
private def a32_8_1_5_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a32_8_1_5_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_1_5_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_4), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_1_5_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_1_5_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_1_6_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a32_8_1_6_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_1_6_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a32_8_1_6_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a32_8_1_7_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a32_8_1_7_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, (.mat m4_8 m4_0 m4_0 m4_0)⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_4), (.mat m4_0 m4_0 m4_1 m4_0)⟩
private def a32_8_1_7_7 : T8 Nfa4SignedOp := T8.mk ⟨.full, .zero⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a32_8_2_0_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a32_8_2_0_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_2_0_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a32_8_2_0_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a32_8_2_0_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a32_8_2_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩
private def a32_8_2_0_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_2_1_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a32_8_2_1_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a32_8_2_1_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_2_1_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a32_8_2_1_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_2_1_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a32_8_2_1_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a32_8_2_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a32_8_2_2_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a32_8_2_2_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_2_2_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a32_8_2_2_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a32_8_2_2_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a32_8_2_3_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a32_8_2_3_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a32_8_2_3_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a32_8_2_3_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a32_8_2_3_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a32_8_2_4_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a32_8_2_4_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a32_8_2_4_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a32_8_2_4_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a32_8_2_4_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a32_8_2_5_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a32_8_2_5_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a32_8_2_6_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a32_8_2_6_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a32_8_2_6_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a32_8_2_6_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a32_8_2_6_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a32_8_2_6_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a32_8_2_7_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a32_64_0_0 : T64 Nfa4SignedOp := T64.mk a32_8_0_0_0 a32_8_0_0_1 a32_8_0_0_2 a32_8_0_0_2 a32_8_0_0_2 a32_8_0_0_5 a32_8_0_0_6 a32_8_0_0_7
private def a32_64_0_1 : T64 Nfa4SignedOp := T64.mk a32_8_0_1_0 a32_8_0_1_1 a32_8_0_1_2 a32_8_0_1_3 a32_8_0_1_4 a32_8_0_1_5 a32_8_0_1_6 a32_8_0_1_7
private def a32_64_0_2 : T64 Nfa4SignedOp := T64.mk a32_8_0_2_0 a32_8_0_2_1 a32_8_0_2_2 a32_8_0_2_3 a32_8_0_2_4 a32_8_0_2_5 a32_8_0_2_6 a32_8_0_2_7
private def a32_64_0_3 : T64 Nfa4SignedOp := T64.mk a32_8_0_3_0 a32_8_0_3_1 a32_8_0_3_2 a32_8_0_3_3 a32_8_0_3_4 a32_8_0_3_5 a32_8_0_3_6 a32_8_0_3_7
private def a32_64_0_4 : T64 Nfa4SignedOp := T64.mk a32_8_0_4_0 a32_8_0_4_1 a32_8_0_4_2 a32_8_0_4_3 a32_8_0_4_4 a32_8_0_4_5 a32_8_0_4_6 a32_8_0_4_7
private def a32_64_0_5 : T64 Nfa4SignedOp := T64.mk a32_8_0_5_0 a32_8_0_5_1 a32_8_0_5_2 a32_8_0_5_3 a32_8_0_5_4 a32_8_0_5_5 a32_8_0_5_6 a32_8_0_5_7
private def a32_64_0_6 : T64 Nfa4SignedOp := T64.mk a32_8_0_6_0 a32_8_0_6_1 a32_8_0_6_2 a32_8_0_6_3 a32_8_0_6_4 a32_8_0_6_5 a32_8_0_6_6 a32_8_0_0_2
private def a32_64_0_7 : T64 Nfa4SignedOp := T64.mk a32_8_0_7_0 a32_8_0_7_1 a32_8_0_7_2 a32_8_0_7_3 a32_8_0_6_6 a32_8_0_7_5 a32_8_0_7_6 a32_8_0_7_7
private def a32_64_1_0 : T64 Nfa4SignedOp := T64.mk a32_8_1_0_0 a32_8_0_0_2 a32_8_1_0_2 a32_8_1_0_3 a32_8_0_0_2 a32_8_1_0_5 a32_8_1_0_6 a32_8_1_0_7
private def a32_64_1_1 : T64 Nfa4SignedOp := T64.mk a32_8_1_1_0 a32_8_0_0_2 a32_8_1_1_2 a32_8_0_0_2 a32_8_1_1_4 a32_8_1_1_5 a32_8_0_0_1 a32_8_1_1_7
private def a32_64_1_2 : T64 Nfa4SignedOp := T64.mk a32_8_0_0_2 a32_8_1_2_1 a32_8_1_2_2 a32_8_1_2_3 a32_8_0_0_2 a32_8_0_0_2 a32_8_1_2_6 a32_8_1_2_7
private def a32_64_1_3 : T64 Nfa4SignedOp := T64.mk a32_8_0_0_2 a32_8_1_3_1 a32_8_1_3_2 a32_8_1_3_3 a32_8_0_0_2 a32_8_1_3_5 a32_8_1_3_6 a32_8_0_0_2
private def a32_64_1_4 : T64 Nfa4SignedOp := T64.mk a32_8_0_0_2 a32_8_0_0_2 a32_8_0_0_2 a32_8_1_4_3 a32_8_1_4_4 a32_8_0_0_2 a32_8_0_0_2 a32_8_0_0_2
private def a32_64_1_5 : T64 Nfa4SignedOp := T64.mk a32_8_1_5_0 a32_8_1_5_1 a32_8_1_5_2 a32_8_0_0_2 a32_8_1_5_4 a32_8_1_5_5 a32_8_1_5_6 a32_8_1_5_7
private def a32_64_1_6 : T64 Nfa4SignedOp := T64.mk a32_8_1_6_0 a32_8_1_6_0 a32_8_1_6_2 a32_8_1_6_3 a32_8_0_0_2 a32_8_1_6_5 a32_8_0_0_6 a32_8_0_0_2
private def a32_64_1_7 : T64 Nfa4SignedOp := T64.mk a32_8_1_7_0 a32_8_0_0_1 a32_8_0_7_7 a32_8_1_3_2 a32_8_1_4_3 a32_8_1_3_2 a32_8_1_7_6 a32_8_1_7_7
private def a32_64_2_0 : T64 Nfa4SignedOp := T64.mk a32_8_2_0_0 a32_8_2_0_1 a32_8_2_0_2 a32_8_2_0_3 a32_8_2_0_4 a32_8_2_0_5 a32_8_0_7_7 a32_8_2_0_7
private def a32_64_2_1 : T64 Nfa4SignedOp := T64.mk a32_8_2_1_0 a32_8_2_1_1 a32_8_2_1_2 a32_8_2_1_3 a32_8_2_1_4 a32_8_1_6_0 a32_8_2_1_6 a32_8_2_1_7
private def a32_64_2_2 : T64 Nfa4SignedOp := T64.mk a32_8_0_0_6 a32_8_2_2_1 a32_8_2_0_7 a32_8_2_2_3 a32_8_2_2_4 a32_8_2_2_5 a32_8_2_2_6 a32_8_2_2_7
private def a32_64_2_3 : T64 Nfa4SignedOp := T64.mk a32_8_2_2_3 a32_8_2_1_6 a32_8_2_3_2 a32_8_0_1_6 a32_8_2_3_4 a32_8_2_3_5 a32_8_2_3_6 a32_8_2_3_7
private def a32_64_2_4 : T64 Nfa4SignedOp := T64.mk a32_d8 a32_8_0_1_6 a32_8_2_4_2 a32_8_2_4_3 a32_8_0_2_3 a32_8_2_4_5 a32_8_2_4_6 a32_8_2_4_7
private def a32_64_2_5 : T64 Nfa4SignedOp := T64.mk a32_8_2_5_0 a32_8_2_4_3 a32_8_2_5_2 a32_8_2_5_2 a32_8_0_1_6 a32_8_0_1_3 a32_8_2_5_2 a32_8_0_1_6
private def a32_64_2_6 : T64 Nfa4SignedOp := T64.mk a32_8_2_6_0 a32_8_2_5_2 a32_8_2_6_2 a32_8_2_6_3 a32_8_2_6_4 a32_8_2_6_5 a32_8_2_6_6 a32_8_2_3_5
private def a32_64_2_7 : T64 Nfa4SignedOp := T64.mk a32_8_2_3_7 a32_8_2_7_1 a32_8_0_2_0 a32_d8 a32_d8 a32_d8 a32_d8 a32_d8
private def a32_512_0 : T512 Nfa4SignedOp := T512.mk a32_64_0_0 a32_64_0_1 a32_64_0_2 a32_64_0_3 a32_64_0_4 a32_64_0_5 a32_64_0_6 a32_64_0_7
private def a32_512_1 : T512 Nfa4SignedOp := T512.mk a32_64_1_0 a32_64_1_1 a32_64_1_2 a32_64_1_3 a32_64_1_4 a32_64_1_5 a32_64_1_6 a32_64_1_7
private def a32_512_2 : T512 Nfa4SignedOp := T512.mk a32_64_2_0 a32_64_2_1 a32_64_2_2 a32_64_2_3 a32_64_2_4 a32_64_2_5 a32_64_2_6 a32_64_2_7
private def a32_1024_0 : T1024 Nfa4SignedOp := T1024.mk a32_512_0 a32_512_1
private def a32_1024_1 : T1024 Nfa4SignedOp := T1024.mk a32_512_2 a32_d512
private def a32Tbl : T2048 Nfa4SignedOp := T2048.mk a32_1024_0 a32_1024_1

def atlas32Signed (a : Nat) : Nfa4SignedOp :=
  match Nat.blt a 512 with
  | true => getT512Unchecked a32_512_0 a
  | false => getT2048 a32Tbl ⟨.id, .id⟩ a

def atlas32Nfa4OpNat (k : Nat) : Nfa4Op := signedOpAt atlas32Signed k
def atlas32NFA4Dec : DecidableNFA 4 := nfa4OfOpDec m4_3 (fun l => atlas32Nfa4OpNat (encLetter l))
def atlas32NFA4 : PromiseSafeNFA 4 := atlas32NFA4Dec.toNFA

def atlas32Trie_0 : WordTrie := (.node 16784386 true (.node 2361759842958982514694 false (.node 2240353220313793943962134856358363040161795792502922860918868753908735503500675245175832 false (.node 62279763117802864403652354365918333513086988933624146952185663993601708716772969495 false (.node 1861083438519719404649629395644798321005768676322434713887344113283191269328358127131682289374126379817224782447992942850853863243229022435788854458718505759480877 false (.node 13653115811039729382295977067939845993277575475866365475152043132017907383214625458380535745581318703755284523028747121793867828359804855753647261737928292542519199736029228206052084799350885516903391622585244721449544376189691994960823362 false (.node 33557506 true .nil (.node 319720211447957622988713164296146077722331839501 false (.node 10626188209452062157259187373034785358508209097836978987133056826133282711557006011129977175403218699289915746505729936616616845130361212568423711770646198997263569398110364968141402178402662299932391459743721395049023460533221286040305969692012239422456572351823430269080384146629657463038631674987514374584335236201456218125761185088156896944069960839753044230226089159103087721 false (.node 33557506 true .nil (.node 33670468160340089643965688206804002488209893179340708824575772323968753363194251387455670878913138404306712704031 true .nil .nil)) (.node 5282182146 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 715777 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143502422538947378186 true (.node 4836884158379996202677255 true (.node 19705814087964809139954660000594421139698795560432104541893344916107720014401614665342578118081811939756358194170912 true .nil .nil) (.node 900895658332350222383624483513531741999868212877476851064676061916300308 true .nil .nil)) (.node 11265 true (.node 3619386427930762640894994033638042797635176052695594657288599803337178788885 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971004621649516596372645260214608513535639250160658 true .nil (.node 48250190738805577040822454168215310698219551166497069127902135364300289261952789278575640 true .nil .nil)) .nil) (.node 437915710375570360112515950547223034370629945975869112360750933015678524017685 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 2001282050 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525232015773297922658468370564279602716259615918578230850611916703949697656554523 false (.node 33557506 true .nil (.node 19056809630868293225092480438717967221771 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068328340742345673641761742415594933093384468132154387 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666158214927833297418899614200615815925081104 true (.node 4836884158379996202677255 true .nil .nil) (.node 1144646908634038598423803875365425629688811126877558611977358910873186344175442671881326984548699522147989867309199521271988461642253492430581417380905 true .nil (.node 574824432303576965034289059474924919413643168123686498796428616375831251918948556668829307308740235615675000011769868727991563263985613041270975927913959700512595451289720969066988594 true .nil .nil))) .nil) (.node 10886817910101494446257792231263256253153971560253440293015498421497978195818030118412441567240127800129994481246085244849798926220017011750 true .nil (.node 4861409175665975498458508519542163349950188706832164115743510404110212501230594011952371364758418617177413312422189534675644049897335703531391799416955380987015622669124655 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 5722595621891 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525300777052570829285951304933917099203229824823280493019043089008221258251240475 false (.node 253944286895722655160247317249569373808463926312811237827754320835810904162581939751960 true .nil (.node 21670204857347 true (.node 17213426691 true .nil .nil) .nil)) (.node 11265 true (.node 1823522621099922658189667814203964169472725388321801399842967490213716806803994165042181024567546281283687871252710546453898953725612302224112599088590330765650383060457154701908647909556427305186486262821795302127450949531431322333694197766151777961178981303949238219223483532923184333078100716199440725535479102700859177764513863151127646 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 1374762828803 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 206212958211 false (.node 28388346090673266622206678245619816003113616853334060443560499609879154024341509714309724857334456444259357 true .nil (.node 21248355394885281224679276053587370349923718726206143004849495865506831042635218954171520449799447055435846011317048041116991795728604554212401612191407202313222096307530295006300027813816699957 true .nil (.node 305793131958008143061910638928111031688416055827158077910859783984661366100230713717730098498539939171869002525574494564951062590353792588716335273878340132716775486647088431209602113883278354953699131268200489480446741678521646795643735542433833210268437114369903104944143806261836647503 true .nil (.node 91941237371482310533620462753444056001746044800315318458135597779641091047967894054533519226023365940381633818578150310614986458876298556839369382642452104074191752473846112467022763336805530783924061816885839875837680360296248887514040617511272475801855678854362663739793124847677392788729171176406825512305510399792809935983328318579331208684719558445533532138632069999351996223393369195 true .nil .nil)))) (.node 6184288298753355439169047941760736073935416695656322302444085247899337748 false (.node 33557506 true .nil (.node 206212958211 false (.node 9120560121100329356493479976258999346433906410362509112786656399311709033535147299114316220017854196039670539492213656609 true .nil (.node 119198465469997250602825101670651698431125725122882819305963229069475667953522506443247294732444483597582166482338576810493617841843335101886829079722683068222245301994015878320630660252847084001689980517519590427707 true .nil (.node 35445562817664090724251798082496194461564645357824035079666692908893987265516260594086545748165872951773504701609644347764468266579692376931932094346407262657780645175794431362460477445457465703959860092138137511091550662103813243346684819714879238550224345119190999909133062661656970192455552179727516344685537791063 true .nil .nil))) (.node 103755140594457574927713978601580854671355707935630560922162055131689002897245206 false (.node 33557506 true .nil (.node 206212958211 false (.node 2976133879737150295675566978653446441989192579732034874667657372030864528721265467774006423796832356994715874615037309050067839065525285 true .nil (.node 823673758689211509038949010146631426094495489616016387663204137439380128929164567149784272956525426415970000697404770478438380993200776001909236924907105915137609764664668041130912578036867487424552516299609574660468693605366437863492673 true .nil .nil)) (.node 1740722404863583137398441869498760261515531120176577294338068731821379564311060183778328 false (.node 33557506 true .nil (.node 2636779534834282917405401314676483149416310929699647576885192521366011969796520463870695710424990951245454444586037687090579327939523926455002278270746136415276 true .nil (.node 29204475782435784830091338386843628492362384151886648499277393802141282209805387253725865706522 false (.node 33557506 true .nil (.node 489969798368694168223965730890120483761768420890643865362088875451748050051510818718770901350820611100 false (.node 33557506 true .nil (.node 19056809630868293225092480438717967080459 true (.node 4836884158379996202677255 true .nil (.node 117480130412938244 true .nil .nil)) .nil)) .nil)) .nil))) .nil))) .nil))) .nil))) (.node 2877833222791749778761523909810710264577739719693 false (.node 33557506 true .nil (.node 206212958211 false (.node 9120560121100329356493479976258999346433906410362509112786656399311709033535147299114316220017854196039670539492213656609 true .nil (.node 119198465469997250602825101670651698431125725122882819305963229069475667953522506443247294732444483597582166482338576810493617841843335101886829079722683068222245301994015878320630660252847084001689980517519590427707 true .nil (.node 35445562817664090724251798082496194461564645357824035079666692908893987265516260594086545748165872951773504701609644347764468266579692376931932094346407262657780645175794431362460477445457465703959860092138137511091550662103813243346684819714879238550224345119190999909133062661656970192455552179727516344685537791063 true .nil .nil))) (.node 103755140594457574927713978601580854671355707935630560922162055131689002897245206 false (.node 33557506 true .nil (.node 206212958211 false (.node 2976133879737150295675566978653446441989192579732034874667657372030864528721265467774006423796832356994715874615037309050067839065525285 true .nil (.node 823673758689211509038949010146631426094495489616016387663204137439380128929164567149784272956525426415970000697404770478438380993200776001909236924907105915137609764664668041130912578036867487424552516299609574660468693605366437863492673 true .nil .nil)) (.node 1740722404863583137398441869498760261515531120176577294338068731821379564311060183778328 false (.node 33557506 true .nil (.node 2636779534834282917405401314676483149416310929699647576885192521366011969796520463870695710424990951245454444586037687090579327939523926455002278270746136415276 true .nil (.node 29204475782435784830091338386843628492362384151886648499277393802141282209805387253725865706522 false (.node 33557506 true .nil (.node 489969798368694168223965730890120483761768420890643865362088875451748050051510818718770901350820611100 false (.node 33557506 true .nil (.node 19056809630868293225092480438717966826507 true (.node 1025 false (.node 1180879921479503852550 true .nil (.node 94917993076960097478026207352097414245772694652870152693761960783045903415664246488185380333768773651693216375490948233059157693888690387885094806747650480432029559802383637583768516490395397456704543532665289646102708632444201271829989193997009512706233767201253885368102195412751665690054038932955989988308100202767338642750499096333589974615397298109291711636203600893006069609102474838531702876525934462912002456140421839368799541696336377159095726867543532003550632576899918626941742606342119102423217789687528877030969578528810158102884670311816131748421405775109283839923468980409782553951795192060491515171551022472893031722234462967458700404633830342116273703467463037881764243892498971304826922025117608663575484172269765764771033962346022280197051773234388328687188966917674957336452206944754928875676977866188916182119880842348948296700251385118564560111 true .nil (.node 2227155230355150590935247613716481240701293717607641682964475372575686917214506442455325099253750113885552572402131637421161202730085835966762664820201025790360705202917372854005807304784442642229491310598694711601391146153078654134366599864559240825214627085685030165053166725803619250815830513507354908380266037231026362627551000260506697516036862823048403607224984766645677463240733902064311630972685248026836369490480087747661614941299127676368364164715005101230365174741532632574475206492554223372116193945970158124716033419302331790440690901762727984090666519470990477144411253359292235248065809438655546871865386129332156235816650628436185015921005589307480141579255196601111253784914038077794428197587992458792553925377759806405110274670928096606336278149247180835495748492850605056660174898919368929882197800753162912047387530347195540977124067196800595346862545431900271761994822902 true .nil .nil))) .nil) .nil)) .nil)) .nil))) .nil))) .nil))) .nil)) (.node 39762578326994969256774292469959174944272104218801327048994008956330566676 false (.node 1025 false (.node 106360958996106440975895026212633590784556700628702758253030161546907095737036698124722668975700698999218956653674088373615364591235034216090936992065108152126018478206639068249755602544192022559890510092471604968255065585650214881712504145546932997157517235361304579195342096129612289211709966885876205276833456690288479047960334672894226051684074684378460101640259431096810000580998779753143267108075429158127480859434897622710586467862631723493858781831433011708014204578082119315527746497734448434518254948756427764130104065170 true .nil (.node 2489390747720147389931752617654224248980031943751795941765363628727527355668326073037414648799384442158300498566582424541840965807651460028331983712614527672261778942722339385705125908055941468914450206214714676650521586913364579470208584841100551182282098446369073824210503841895117672634895507450008843630816327405095996975156913659206631413075411816253244087900747262063816750995168204194717024444612709044703057515557508874739154118850260573483243029685644405310090432092649744165657721661426422605320381943090881277414694491088503258857023851921945753 true .nil (.node 2191727257978313367782692821397845689712224716826603139107236814400679630287857988304606494972646112480631953961860762714725580736772981834933168669324845698592013269147989591261584424201253830454325367874197412656445002960560964849003036109802463518699396163477882921350055271310128646176396698800992001736326062522061493061640260935722226623257921526639265202195234481614386928941003491392378890583681707341149671300321842293891357858486549067320482208736893369742485336243873642956761111902852249528156205178267723271192170358239765246131879166137786847642664114171328119288986772184652125817996750086598486108748496661052140934550595789640719067604845164944295398236341107024655675148515021211767440665082858693 true .nil .nil))) (.node 292847992407392284911205234758363453894794993133341602004225000283895186054768932795507979201389418484765 false (.node 110929217250330412664987408855247397482739012022163552873572356300544218380949385591249602399714373339249180701266514462268995316537724538802388818822104107 false (.node 813977245755686529471260161598999115810242791077248735562362369875575107750814606849382837254635317911756005293101391653464554463840708658850831029120711204401049359403656205928517945575368134953530841404944323564532784161565443136 false (.node 33557506 true .nil (.node 319720211447957622988713164296146077722827021325 false (.node 38259749349192323291808011218953773901446130473902743122231900402762018229916842592484811562957257413339210863120691583229628723664435935788837224646389875976738139457943335405024110688469883776634392947340627149653570076547330837504572093208699987997562636009241156872651617527509611268081891222252431312217466926122100500072729972284034824335325360728488391214181 false (.node 33557506 true .nil (.node 33670468160340089643965688206804002488209893179340708824575772323968753363194251387455670878913136437075955594271 true .nil .nil)) (.node 6448550914 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 14727490298883 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 22526217161299963791998518503773756246123171467217427732420042747106116169566143497034009187402030298880295138486035083499268655110345342869832456465653847665785618797362728030192060466611402177963657175800973836098113628046791594352778883021672042618424391 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 2479557634 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525232015773297922658468370564279602716259615918578230850611916703949697656554523 false (.node 33557506 true .nil (.node 19056809630868293225092480438717967571979 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068328340742345673641761742415594933093384468132154387 true (.node 4836884158379996202677255 true (.node 12858643671374503870493911666562598239077238150878158607492113 true .nil .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil))) .nil) .nil)
def atlas32Trie_1 : WordTrie := (.node 79262014798973390169418237960 false (.node 1783015678310825740153437291528 false (.node 316020438976939836397534384852614613244437329069777856049925409810 false (.node 126866118068554075085089402558574303639762066783988008478049780558997891013470096311607134513821117618779487705924295011942986360479266769092392681554298401070539890988418096 false (.node 61847699904386262320563553395021373816950151764500239812312620972576485181298063503119452432147937396440167737234523329913331623459493783633457546151695345291269774197656624 true .nil (.node 10886817910101494446257792231263256253153971560253440293015498421497978195818030118412441567240127800129994481246085244849798926220017011750 true .nil .nil)) (.node 7062969467907 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525300777052570829285951304933917099203229824823280493019043089008221258251496475 false (.node 253944286895722655160247317249569373808463926312811237827754320835810904162581939751960 true .nil (.node 26447643354115 true .nil .nil)) (.node 11265 true (.node 1018766710508675825335394799039621374238768314699451234280241502126928688838122722234991641 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258065409786599211307665303969948234989882706639450443006789204033324436577924733678361971266236083517911482223546182945319046686824375344983886267850080122821808156509765926254883468660009168030017075806441475681462797632889160606001663048 true .nil .nil)) (.node 632806381909770754167486994588856914709102220072616596482693911072781476846128195376878059986609255726914458471706059924895412852917873840026024165351809516076951081888461672105026355622683712583777091772090864920566716699266123128900673 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092474526368905823243 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 67703388249882910177363975 false (.node 6347055690738208491424517133681922579916942469954956747331826620221960910230752073391539511380387618568353886100539427368013905441326194339264574980269770443730102992601739142136493558668172175609295150654496314978150410614865430375153002227508604068782011704827837620821132230966253227142084714928606876084792508455424321205418500210508164480265689943021699469899690496455021077103247391338925061485053052098775069918649123771024294654301145739855833517217920067446129604090151291712867649744432920586886303707879783382160 true .nil (.node 148523326396831410400701626591958918714642464083184070805534676083612414980248684258870795149608091071512764115657294725035827919696179621163166113917972285049269049610934994608054992036358745125750507616228108342639423719967009165853292946492325442694962534931505355777731049724011965747962807906383082587162882224869107110638741155734210749853496158485668416667608913044639296811891629799361483279407888439909210721740653218430314198247361149264739810429181333393185937059320208510914277177011891523076079238617722699730793326415875186688985674903 true .nil .nil)) .nil)) (.node 6347055690738208491424517133681922579916942469954956747331826620221960910230752073391539511380387618568353886100539427368013905441326194339264574980269770443730102992601739142136493558668172175609295150654496314978150410614865430375153002227508604068782011704827837620821132230966253227142084714928606876084792508455424321205418500210508164480265689943021699469899690496455021077103247391338925061485053052098775069918649123771024294654301145739855833517217920067446129604090151291712867649744432920586886303707879783382160 true .nil (.node 148523326396831410400701626591958918714642464083184070805534676083612414980248684258870795149608091071512764115657294725035827919696179621163166113917972285049269049610934994608054992036358745125750507616228108342639423719967009165853292946492325442694962534931505355777731049724011965747962807906383082587162882224869107110638741155734210749853496158485668416667608913044639296811891629799361483279407888439909210721740653218430314198247361149264739810429181333393185937059320208510914277177011891523076079238617722699730793326415875186688985674903 true .nil (.node 13593424795303023205867397984224850341274149963326969521546985898677813668258024113418667921711398774175005342547605121603970263167584280479442801814923008378750782976126170738073478563974613601853601855699785039294586717628633907480976046987754823954429297184416341589782179631648803386965893552921762258584198112685674574198432163923671750453904592859406662963567009635057747035693810254154752777439359690474641364807767909494177381238997443658626034913940198211722397470795756704009763662871085509567647151070517548032394172080105500091015071601406718581750933233270239090852069923075082052772 true .nil .nil)))) .nil)) (.node 541692060154496887818417159 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 45683079262113694913128592049158063260734325773 false (.node 316020438976939836397534384852614613244437329069777856049925485586 false (.node 62279763117802864403652354365918333513086988933624146952185663993601708716773166103 false (.node 110929217250330412664987408855247397482739012022163552873572356300544218380949385591249602399714373339249180701266514462268995316537724538802388818822261803 false (.node 813977245755686529471260161598999115810242791077248735562362369875575107750814606849382837254635317911756005293101391653464554463840708658850831029120711204401049359403656205928517945575368134953530841404944323564532784161565443136 false (.node 33557506 true .nil (.node 319720211447957622988713164296146077722827297805 false (.node 641892078937259033408494034750810758759724443324848684354198995147625376439252530212117660311031506391193221920122276761225458696722553212891452506733006569474946741124038253850536990228367949615490963506410327265202270345371103684275106995334492777832515817856416884942360680008414690320643794724233046650235881592406522463428206454683265599395810007219767092891155958887 true .nil (.node 7833070594 true .nil .nil)) .nil)) (.node 17820882050051 true (.node 1025 false (.node 33557506 true .nil (.node 430533571248138029951258065409786599211307665303969948234989882706639450443006789204033324436577924733678361971266236083517911482223546182945319046686824375344983886267850080122821808156509765926254883468660009168030017075806441475681462797632889160606001663048 true .nil .nil)) .nil) .nil)) (.node 2974643202 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525232015773297922658468370564279602716259615918578230850611916703949697656554523 false (.node 33557506 true .nil (.node 19056809630868293225092480438717967971339 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068328340742345673641761742415594933093384468132154387 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 8403460758531 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525300777052570829285951304933917099203229824823280493019043089008221258251772955 false (.node 253944286895722655160247317249569373808463926312811237827754320835810904162581939751960 true .nil (.node 32118636471299 true .nil .nil)) (.node 11265 true (.node 1018766710508675825335394799039621374238768314699451234280241502126928688838122722234991641 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258065409786599211307665303969948234989882706639450443006789204033324436577924733678361971266236083517911482223546182945319046686824375344983886267850080122821808156509765926254883468660009168030017075806441475681462797632889160606001663048 true .nil .nil)) (.node 632806381909770754167486994588856914709102220072616596482693911072781476846128195376878059986609255726914458471706059924895412852917873840026024165351809516076951081888461672105026355622683712583777091772090864920566716699266123128900673 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685706930297569548255715661085781740134337554 true .nil .nil)) (.node 45457687942593466129502090139227595439498250851721967686949984027079806484033222454941044216388588678743799445047596531566557565414356216333462256303810406363863585521192029717657738241368588654674474703240308556573050986154804227851469466326641308981520408604212310919579315375715282675586454161163102267678223738726279110110556135132231142593976957785722682916201853295854244671721539345007862520420296821281650895498356 true .nil .nil)) .nil) (.node 367261421811035917748143820792651285103261851686154502607098211078805738743269766923974631571329981582121177953498985302360797599547326411028836688756866659433904958801323845639667168305319255315475962173499957303703863395604106505020359359805732330337397906199441376126449511826648752595069527615974404091859620462802276690754004041563372653122659381673018364273812805945042576635186407977624664189381651475569 true .nil (.node 8670623670216147132191766589696843959287309379905965010043457009272334343170373711038582863988534459967455025783675270048522173954749595839818323761610603704884789914270218173084257738387335274878682644228645802766902470173767281967728223190019873972189733114394331845460722254241614155531255728785532038729701328871193598185549440288333480096520385387722037351010158566850591091134271810146776445734337297847010935917100535714724983928 true .nil (.node 145724127924776390579213654571969854844020505257824389041853799283980023073775244191178068829398295249981951933082229960760354193082593286705353581202070449949388113757171184043150559548192297412367858939588981413367841640827458266799932810580288790558499861825933337680598028976696243095256941921803964860239164451374644809804696323603419247091220269213496587811768407421767977826920499507591469933590619354009192576456879941594930673589683322 false (.node 157164307483653203355362439958128793447616797719807189443124460937881708510317467318705712825508315617277256553828705482683230288951097007102816136727594 true .nil (.node 19056809630868293225092474526369192766475 true (.node 4836884158379996202677255 true (.node 19705814087964809140017237745784380287070511913936938187540267701670203815524876163963815112202661212361708827315232 true .nil .nil) (.node 17488434099377117895646034561519514235243153390726994970005553104853211616323716721709803464821787 true .nil .nil)) .nil)) (.node 505862467217829324033347290512263154364849251728201936167698406677288324951362295796698896880787070105409485360795041682793992679054420265064267454581558509155833731609218900657875757954797003787140551190340564587016134792038155418533635248966678057659653872110006408211654612156693944842405567903937793702235878880717692587709215382145213521678363455039987430979609049275654219762815052256341631772540582246104849128369162599774283889427522693258352611956336768675840804308066999929994425403016101405873399715478498610492936939516887560454343363660952 true .nil .nil))))) (.node 164042292507524189131731447579657 false (.node 274104037190896762316653909781322314251036298253 false (.node 295437833966552492109885688525979278314073299396370164625201719151238300914926412902220732762115316648989 true .nil (.node 1430682626 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143502422538946716682 true (.node 4836884158379996202677255 true (.node 19705814087964809139954660000594421139698795560432104541893344916107720014401614665342578118081811939756358194170912 true .nil .nil) (.node 900895658332350222383624483513531741999868212877476851064676061915139092 true (.node 4836884158379996202677255 true (.node 19705814087964809140017237745784380287070511913936938187540267701670203815524876163963815112202661212361708827315232 true .nil .nil) (.node 17488434099377117895646034561519514235243153390726994970005553104853211616323716721709803464821787 true .nil .nil)) (.node 73979701514564612 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640894994033638042797635176052695594657288599803337178788885 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971004621649516596372645260214608513535639250160658 true (.node 4836884158379996202677255 true (.node 12858643671374503870493911666562598239077238150878158607492113 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) (.node 48250190738805577040822454168215310698219551166497069127902135364300289261952789278575640 true .nil (.node 1130535603878975583618957053389475850079512908509516381457120273973052610354438762131997767875158706462227366425631 true .nil (.node 238395943981412573949676924333219401371150866531849934378772626463186203704593993388826574674154943375022304568235045076816564223788978954205641957133134671032811238986894825443704483700861335604690351396488594066491 true .nil .nil)))) .nil) (.node 437915710375570360112515950547223034370629945975869112360750933015678524017685 true .nil (.node 9730378162881558338041023403953863592389978591993418170934057858777735835673038853566690499661223965724 true .nil (.node 895203567087313444432424040429840933326192738629005334908170105168482944424074652547511722260533671320538534124664564316153382334509760554423737005097 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 4810989767569533877717695712573384530642278704214853566120999547342929776270858256681984760203391958394832161823 true .nil (.node 376938334722374554608071619894633144530494661488709520011342630337657105060504074654889950858859590322431310595842504663336160467191267301257511140484674790229057319014613849270701042847790746046678529252983692427074277987051515617996292066255759770332723058642381728764680649456341572745459232953498976192400308286146601414204726101347899207907772212316308341552790741453927 true .nil .nil)) .nil) (.node 3039479944487934999640158468485568512455088283769555963083631090529649159550910451275311725494307362202846341781373001716141397112497126512074635228056537323281054406641165041820134059379637881118551952158134274769552089322758694146835023614062499254207778547293122873301744551212071793352867637863127798025884779364145369811649924275543649175549244154334465231972 true .nil .nil)) (.node 17488434099377117895646034561519514235243153390726994970005553104853211616323716721709803464821787 true .nil .nil)) (.node 543350336297078322425631675159795799733828337475840027709520568031939588056562205862710626296477004783423512795754491048640533440471889684983337428482005108888180991574124996588303206718175803029020622302238743564651580 true .nil (.node 8309247785530615915838892946678252701895867574983446629580056466921509928366680414426280899031624151797722009418053765030828428395708264547040413657958420617388900739902437560591607264677524576958977870654147891038345456318929153512490142786 true .nil .nil)))))) (.node 1376982771351419699320062491814057422342857518337431242077503866085792590576792834386163113897452504761732703664174719391761443 false (.node 33557506 true .nil (.node 102554495813888827539790067620187905515914125444329561900291659923100712402824135082956035929099291 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092474526368905991179 true (.node 4836884158379996202677255 true (.node 19705814087964809139875394856680257351911467503761616367429878204976229556384798318572262099816910535320066611743776 true .nil .nil) (.node 17346591210272994960486990151344192415132763894033020710865475259461658603937966044668161249250331 true .nil (.node 12458584353010692 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139875394856680257351911467503761616367429878204976229556384798318572262099816910535320066611743776 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil)) (.node 9250343975643057110340948837137417 true (.node 4836884158379996202677255 true (.node 45683079262113693170268687055618988791887426573 true .nil .nil) .nil) .nil))) .nil)
def atlas32Trie_2 : WordTrie := (.node 79262014798973390169418237960 false (.node 9250343975643057110340948837137417 false (.node 1025 false (.node 4836884158380047780022279 false (.node 11153095522976976403536033235144427639534604 false (.node 4836884158379996202677255 true (.node 187117892657617687224984787179733384579220099826702 false (.node 316020438976939836397534384852614613244437329069777856049925565458 false (.node 62279763117802864403652354365918333513086988933624146952185663993601708716773286935 false (.node 110929217250330412664987408855247397482739012022163552873572356300544218380949385591249602399714373339249180701266514462268995316537724538802388818822446123 false (.node 813977245755686529471260161598999115810242791077248735562362369875575107750814606849382837254635317911756005293101391653464554463840708658850831029120711204401049359403656205928517945575368134953530841404944323564532784161565443136 false (.node 33557506 true .nil (.node 319720211447957622988713164296146077722827635725 false (.node 641892078937259033408494034750810758759724443324848684354198995147625376439252530212117660311031506391193221920122276761225458696722553212891452506733006569474946741124038253850536990228367949615490963506410327265202270345371103684275106995334492777832515817856416884942360680008414690320643794724233046650235881592406522463428206454683265599395810007219767092891155958887 true .nil (.node 9469357058 true .nil .nil)) .nil)) (.node 21979543192579 true (.node 17213426691 true .nil .nil) .nil)) (.node 3620750338 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525232015773297922658468370564279602716259615918578230850611916703949697656554523 false (.node 33557506 true .nil (.node 19056809630868293225092480438717968479243 true .nil .nil)) (.node 11265 true (.node 215732242341683068328340742345673641761742415594933093384468132154387 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 10293741454339 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208481945219657970256698365618415883493891204325184494842139547868746334437363649566342950944551095053635176804682585169043222050944093091878185840990746301000971139943475 true .nil (.node 11265 true (.node 1018766710508675825335394799039621374238768314699451234280241502126928688838122722234991641 false (.node 4836884158379996219444231 true .nil (.node 632806381909770754167486994588856914709102220072616596482693911072781476846128195376878059986609255726914458471706059924895412852917873840026024165351809516076951081888461672105026355622683712583777091772090864920566716699266123128900673 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685706930297569548255715661085781740134337554 true .nil .nil)) .nil) (.node 164042292507524189131731447579657 false (.node 274104037190896762316653909781322314251036351501 false (.node 295437833966552492109885688525979278314073299396370164625201719151238300914926412902220732762115316648989 true .nil (.node 1749529602 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143502422538946901002 true (.node 4836884158379996202677255 true (.node 19705814087964809139954660000594421139698795560432104541893344916107720014401614665342578118081811939756358194170912 true .nil .nil) (.node 900895658332350222383624483513531741999868212877476851064676061915479060 true (.node 4836884158379996202677255 true (.node 19705814087964809140017237745784380287070511913936938187540267701670203815524876163963815112202661212361708827315232 true .nil .nil) (.node 17488434099377117895646034561519514235243153390726994970005553104853211616323716721709803464821787 true .nil .nil)) (.node 90872840074793988 true .nil .nil))) (.node 11265 true (.node 3619386427930762640894994033638042797635176052695594657288599803337178788885 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971004621649516596372645260214608513535639250160658 true (.node 4836884158379996202677255 true (.node 12858643671374503870493911666562598239077238150878158607492113 true .nil .nil) .nil) (.node 48250190738805577040822454168215310698219551166497069127902135364300289261952789278575640 true .nil (.node 1130535603878975583618957053389475850079512908509516381457120273973052610354438762131997767875158706462227366425631 true .nil (.node 238395943981412573949676924333219401371150866531849934378772626463186203704593993388826574674154943375022304568235045076816564223788978954205641957133134671032811238986894825443704483700861335604690351396488594066491 true .nil .nil)))) .nil) (.node 437915710375570360112515950547223034370629945975869112360750933015678524017685 true .nil (.node 9730378162881558338041023403953863592389978591993418170934057858777735835673038853566690499661223965724 true .nil (.node 895203567087313444432424040429840933326192738629005334908170105168482944424074652547511722260533671320538534124664564316153382334509760554423737005097 true (.node 4836884158379996202677255 true .nil .nil) (.node 543350336297078322425631675159795799733828337475840027709520568031939588056562205862710626296477004783423512795754491048640533440471889684983337428482005108888180991574124996588303206718175803029020622302238743564651580 true .nil (.node 8309247785530615915838892946678252701895867574983446629580056466921509928366680414426280899031624151797722009418053765030828428395708264547040413657958420617388900739902437560591607264677524576958977870654147891038345456318929153512490142786 true .nil .nil)))))) (.node 23101937383241380202147741558662673211049346642382943680447453692715798527485712023052070714979356876696285454647501517721851698088997 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092474526368906021899 true (.node 4836884158379996202677255 true (.node 19705814087964809139875394856680257351911467503761616367429878204976229556384798318572262099816910535320066611743776 true .nil .nil) (.node 17346591210272994960486990151344192415132763894033020710865475259461658603937966044668161249250331 true .nil (.node 15555874559192068 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139875394856680257351911467503761616367429878204976229556384798318572262099816910535320066611743776 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil)) (.node 17529367247832387372099462314983583812465393757774200118303742597836105743616917557024577738585015890567686608085411643916177214206536284848520933733985685238179554029335153322944108642434286540157814112393531030448226957750980971528200695690064322908529265567810620749003734823195941071248900634906357026268616714976642980540319698633233473036909664 true .nil (.node 413035394123608778694481936968649285070726367301171535828026007768647912787589848980681288176149192595843920660485342375316201083443991890698520166808436409761858128294554085923144367556841750930820353660013455268368587663015265511171245567407009037224748258862283678873565810391158963427835664160737604728093805369018244461567940643183094923206043087773739031482335282345063 true .nil .nil))) (.node 145995577910003761069282752588621737875312840571566526265111368261064010850368056859577689394441368340984963116142957540776145178668282960876932552282081790785150227006063891056669482813180207911731091586741573503867853628506852011213279688432458928221900749424802908555188351353592499703517879573412132813757414370437260504030020056415325 true .nil (.node 3374956521563747967063592864591369703714056044813847380470940608989762640884615292358598248474104316126109639049443299163216102929212339907775650202786403857317117860411564406462785260366261485366391998881913145221228383882442416715152819000049003644108200446192076248337102591341592681866817928323662485161434299826042864024013425961144743248382812953108577006692 true .nil (.node 56766813627399330571707508174388289961505362925306666137062123124416743399420097874040194965840653112997624091396903775044911839351379299467379695811186436557589616309681026163489260547638395359045640486781937543544312857992861677776927975896160520936786848497563478728610527932755732878763454396480535601431861464576720628914431077130393116949797770112384017174961849446 false (.node 157164307483653203355362439958128793447616483015101097749471923747481738739155798977244159110645640840287071237819340125151806153285313448096609857440810 true .nil (.node 19056809630868293225092474526369192217611 true (.node 4836884158379996202677255 true (.node 19705814087964809140017237745784380287070511913936938187540267701670203815524876163963815112202661212361708827315232 true .nil .nil) (.node 17488434099377117895646034561519514235243153390726994970005553104853211616323716721709803464821787 true .nil .nil)) .nil)) (.node 195396780124652975061850123342891028444522049818241924273258328314440258633336982409389493496216335642801083056229846368667524252155411259819516103551519971940783241537532193848799621235801792514462125159786332700837966660276473576121746422371961371389826790949148026130938164603943073608547902096100943921851002015629994940216827702714335275860855100552738804013536274976248584013656973172780399915697643989239830369390728705509004740642961343198828148278257250896123245679873156 true .nil .nil))))) (.node 164478047507606182644082247101449 false (.node 3186832897284093690974129010727892013273415610300901624848 true .nil (.node 2869789135875 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194375265490923994876549692618435654367750855330571195780117 true .nil (.node 11265 true (.node 187117892657617687224984787179733384579220099826702 false (.node 66919930954808779862464333442705643127694348 false (.node 49834573321105673983369613491038635513411503249650242329177657610830122031488338659701244156479251859723234917590683208363188217553357862 true .nil (.node 2411923049403436997638 false (.node 62279763117802864403652354365918333513086988933624146952185663993601708716773669911 false (.node 110929217250330412664987408855247397482739012022163552873572356300544218380949385591249602399714373339249180701266514462268995316537724538802388818823029803 false (.node 13656272071128236133229697523341313549757458318345874722256634949674416706958690835067175327313863729834199440099505357670771978583619758762610703955060461949856555729376771356603226132794195479632536888912494384416056458959962336588205122 true .nil (.node 33390332775427 true .nil .nil)) (.node 5584268290 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233809443741423622095681339261244508254683274651074613293008131981662666477409169240493086 true .nil .nil)) .nil) .nil)) (.node 15449271358467 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 19056809630868293225092474526368905823243 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 157164307504997375777778869191816062404837008118520532873008857821861273035915703653630014792965529972726090803043148537489338256098271363594051429338154 true .nil (.node 183319465614985956486029115826008085416236149557490631951581077540769804060537620068406304305353487213206934877406363218094304304603588450419963252968490 true .nil .nil))) (.node 112389433722235206860800529638562891380184097843525967897448603876813082867672435232680402696178268596407543798476962676298746915 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 2554001766240344725054741894657875869912567382381310894026033687996905396141048205284215030405877797938229373166861007803422443737146063143548835953808998792903142696973718090636510556039285041747137449856733083835897033136817047837168209257000359576753378294237313781470803635788948178254086009086778419840206956020683563696622805088422777323027045526849677933020933397844233742740319366323780536902920764352283091436130309282267260899421393180326341981649456974007316379644504212208480442221388774201990796705783342410482526620435353973710134476358342613279899 true (.node 4836884158379996202677255 true (.node 19705814087964809139954660000594421139698795560432104541893344916107720014401614665342578118081811939756358194170912 true .nil .nil) (.node 900895658332350222383624483513531741999868212877476851064676061916572692 true .nil .nil)) (.node 176973090436602916030405466839518449640459 true (.node 4836884158379996202677255 true (.node 766434888325602046875484800045469858115157998581185551 true (.node 4836884158379996202677255 true (.node 45683079262113693170268687055618988791887426573 true (.node 4836884158379996202677255 true (.node 796870256635228072893212126107997618027896266443493826973370219844049178705937168407692067031779040002774107977121281702218897375947927965858744807177132784856717927438470675163174833652861284671979417124947229377548210849069579859365462928377297356387698903839730886928112836043106679695639561328250525109126105984529943050648392895652879420111594041359889397320370456487173565259998072644732070944320130077333188225787857659132487602912291588347161575546605342262767161258471346699175734273709456436962350917813110320433805493647239653661192285522386877533209880964829096448152831138 false (.node 33557506 true .nil (.node 378307309121522316082849670062289370907438348267504777504829261607775590910699809615734108260227298414300349140948930286859474913491795281242615958676279045606295906065228350518315259984417520864552457937129941179797777776024062867739058373734919321692463172238804301928206449338307387523060277176660865692552819976517377338419928761345540605676106579376611970171101049097708722370101270311907500742109670429045978827892 true .nil .nil)) .nil) .nil) .nil) .nil) .nil) .nil) .nil))) .nil)
def atlas32Trie_3 : WordTrie := (.node 79262014798973390169418237960 false (.node 176973090436602916030405466839518449640459 false (.node 1025 false (.node 4836884158380047780022279 false (.node 187117892657617696311286470315266305788437489384462 false (.node 441819632315766925080481081409170867413879718046877776231677715638514708 false (.node 1809693213965381325129650509451963872927251324684256371362958410904556798997 false (.node 316020438976939836397534384852614613244437329069777856049925678098 false (.node 62279763117802864403652354365918333513086988933624146952185663993601708716773444631 false (.node 7622997764176770681444882004561093922839628498216692588082561488007951439168954888731370657276421651731352708907744406325701773428907117510607087736312658164757781550 true .nil (.node 4375972866 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 430100999613400620627354978744026280792418082124960779164874288343025391878579858716172130718708628720669 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 12321612125187 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208481945219657970256698365618415883493891204325184494842139547868746334437363848177350643556944506227089796719053287687211604479728530115571997893167473226329824021187635 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685706930297569548255715661085781740134337554 true .nil .nil)) (.node 164042292507524189131731447579657 false (.node 274104037190896762316653909781322314251036429325 false (.node 295437833966552492109885688525979278314073299396370164625201719151238300914926412902220732762115316648989 true .nil (.node 2076797954 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143502422538947146762 true (.node 4836884158379996202677255 true (.node 19705814087964809139954660000594421139698795560432104541893344916107720014401614665342578118081811939756358194170912 true .nil .nil) (.node 900895658332350222383624483513531741999868212877476851064676061915880468 true (.node 4836884158379996202677255 true .nil .nil) (.node 109878106364011524 true .nil .nil))) (.node 11265 true (.node 3619386427930762640894994033638042797635176052695594657288599803337178788885 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971004621649516596372645260214608513535639250160658 true (.node 4836884158379996202677255 true .nil .nil) (.node 48250190738805577040822454168215310698219551166497069127902135364300289261952789278575640 true .nil (.node 1130535603878975583618957053389475850079512908509516381457120273973052610354438762131997767875158706462227366425631 true .nil (.node 238395943981412573949676924333219401371150866531849934378772626463186203704593993388826574674154943375022304568235045076816564223788978954205641957133134671032811238986894825443704483700861335604690351396488594066491 true .nil .nil)))) .nil) (.node 437915710375570360112515950547223034370629945975869112360750933015678524017685 true .nil (.node 9730378162881558338041023403953863592389978591993418170934057858777735835673038853566690499661223965724 true .nil (.node 895203567087313444432424040429840933326192738629005334908170105168482944424074652547511722260533671320538534124664564316153382334509760554423737005097 true .nil .nil)))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092474526368906124299 true (.node 4836884158379996202677255 true (.node 19705814087964809139875394856680257351911467503761616367429878204976229556384798318572262099816910535320066611743776 true .nil .nil) (.node 17346591210272994960486990151344192415132763894033020710865475259461658603937966044668161249250331 true .nil (.node 24566029649292292 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139875394856680257351911467503761616367429878204976229556384798318572262099816910535320066611743776 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil)) (.node 164478047507606182644082247146505 false (.node 3186832897284093690974129010727892013273415610300901624848 true .nil (.node 3832189068291 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194375265490923994876549692618435654367750855330571195780117 true .nil (.node 11265 true (.node 187117892657617687224984787179733384579220099826702 false (.node 66919930954808779862464333442705643127694348 false (.node 49834573321105673983369613491038635513411503249650242329177657610830122031488338659701244156479251859723234917590683208363188217553357862 true .nil (.node 2411923049403437603846 false (.node 1044881038256212101518786738105554919709099240129021976232560556924078485110409433006777369 true .nil (.node 27719297711107 true .nil .nil)) .nil)) (.node 19056809630868293225092474526368905823243 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 157164307504997375777778869191816062404837008118520532873008857821861273035915703653630014792965529972726090803043148537489338256098271363594051429338154 true .nil (.node 183319465614985956486029115826008085416236149557490631951581077540769804060537620068406304305353487213206934877406363218094304304603588450419963252968490 true .nil .nil))) (.node 112389433722235206860800529638562891380184097843525967897448603876813082867672435232680402696178268596407543798476962676298746915 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 407653871504787198089105346692510833252697355684925652532115199637151585410765875759989159826671897761083629155268409344754248770941629140850403570264719487676272883970679071348263056663661165553176292444738906061607975342778178732704901196630840856532682904892510430282 true .nil (.node 9442254628925529279864866860447845848803848807750561198847289797548533795274378017073961613482807620971382786502167745565537927706689624404007656163904676348063433040620728325184870166081818485040808618942723496072446612717232038423411921017608985403521829342806467156714551624633333724227843153 true .nil .nil))) (.node 3438695697413641359911608496059303082528057075857093777457816233187618667268005355709537471366129282816084137232549070959789662434166098853450817720158720709786057616739742685790951238462784724706543911854586094572336682268431682062395144131158670764245640263 true .nil (.node 79583532777585379382300632445502978320349977969784304618222523485072743196067628995161089802189846848860343534303085785944111352235044259753480413540557807873199815467595606428982328789881853478374163804195467114235434682968034544379753431276073645821218592897880754658936071198356558 true .nil (.node 1340062776458329867878980978668749290079266889423110255753150765802744662658340175310913365939677338719861989767321984031405849669432021862467536643387419429884939554109970726224960585118611497111211074759108667185861405329008934083993582525067577670656495585749682451176461328744573732652112 false (.node 9367722718933415612898018357642221060253159641910268716711678599340237646589300783961850778471061461650765232516295011341591947321561408262374440 false (.node 33557506 true .nil (.node 139716131842842967511227132634407094890608521943873909352932694048387261684673163755731273761498287439508283325408208134100758780636802155261225382138239632189570178440684138674597515589586936740186871305474193300969387820060407060067459982950899819567039658995558746052620745259989721140995153 true .nil .nil)) (.node 19056809630868293225092474526369191853067 true (.node 1025 false (.node 1180879921479503852550 true (.node 19705814087964809140017237745784380287070511913936938187540267701670203815524876163963815112202661212361708827315232 true .nil .nil) (.node 116663499860425560715966367694477216101788776804567047598782832939245218287435390812211881707499749088928583633981376064465928293634181457238438397653475942311255790906458442587698592558738620304396672451290934009312233435614230039745320250223265086498504644783511619511120611409067182749192486594333461492251909743288587072088165244781722652761156563456433320105179585811016681103867350172543578414280714983122201876800432558740528265271293535408384767851583774462983023508264796368543678234833668899362759757589514703051524851709614657361877864912305309976766467199211618019585543798233944539347624145997529484687488464783802162236126393959893690984070944440771799817550114612264895641482081275244926585464834841970531494376594703850164283386080474391926440961457806981386078446433047712790480146141838965296658871041286876751524606570199863989494076809481132732526120725638390040299254816610287312029143712054483786365006774233515863580957498092718813217905262518099240874222148325539092043476877705420707522027757197061931261832769259292274428969738408873253 true .nil (.node 2731352860839819296970209307240300589844496451341592039633255704549390564264601256963035530019605339681704641231631824160630970274005034190452084446400997780700080872579757285835516144593689888696707697150822507906766434659753040587091263224287765399786547165358732382884655577401958474314399385817331087259971489910478446354324147860473244651827856556706991745579532686649916805024103365833647751185017705174159184304920098989790491175753053612672981856852078315616524621389556638796782315682994113201287393042672823708440670146267599810498397677561938385271035763376966700536483683593492226190937030073141693007448864244469768889604443634521409606879373496356595122991662888811971550312991984125894829987020748656652532201780253024242662433059104370013295412815344601789366357407826564371099677324389232017684959603082133885056747308519038530498914272749856865994847235988418240011283098034182407983521025137672188739052911855749241007666834542036923180621933253557683023199583662768053250249442693091977067592254146099634959347977486294693142234654494666192265149901160195876913689900 true .nil .nil))) (.node 1042391902171201580503346595854730262472817503853261170983645505002332426090462012392866841 false (.node 33557506 true .nil (.node 8327730407884297818614669599199717932379753705494040808256429079078868727962563261731342897504466023415820796812069900876328872480201849654985987075462319385383735802214392344629616474484618707906417328445565301237665880922103348974434136328154791567745188414785787227906033113859042383 false (.node 51427922071394432102131899324051875861504819354908225372817500457453421751363623115020677463908930408075743937987525877806206803517281215616455041371266706891736570774748806173096620314030078414378027715354754306044732616797925663188415839514096812149816124971964809915057686517810643797234690926178220498277235200261905806786095042237627700780238912724658841574330613320812462464146163215356917714031 true .nil (.node 8840004610 true .nil .nil)) .nil)) .nil)) .nil)) (.node 4554762517806455760199863341592648496273945965895911640499913396653129344989348763379405775716204311172275722418910097780142384484725423920069718263517286183695081053583482139341032172663978821922453936274012763084811670063280249190288014429859540582512569663197931896102818787976608880512592725269723242275233991295157650008295560650778724743943461581360722324835732793377421546357078633305289526382 true .nil (.node 608602736522513805369878926635639326450062008765822411666724522365213785089849275618299929344467060616698849104038024031511071996129987765795636408427864423317065232858878469457618758654718901749423254424227249028716585644732719424775553791555290318787234722944836697481149191186431332648896443543959742532022908832879151665930514382874205235655604374833716610098229070574151174477878933993981239889117858262899766198308484536217654399177591858325186681300301129068932686886888600709 false (.node 2889365709583078493502684615161302623431729009086525929468068735721333615875225489228475188826305545649322807349690936607592603825058370833533277293011214754038587251608658364676419838617718224943590095477205089536687953986622722544657786273219906364728983163653558905362815764108322348526045149713779855927380149608533311238692227310511270837385208524124299807698081486602337050226694385831021 true .nil (.node 8101592066 true .nil .nil)) .nil)))))) (.node 2760148344291741669630953385891060687883 false (.node 53479073902063085938139763302753356750330248882652584415074454546 true .nil (.node 3110399607811 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 91077429329889854603936704226999934347197078271005750648066822196606887841476119575 true .nil (.node 11265 true (.node 45683079262113693170268687055618988791887426573 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 45683079262113694913128592049158063260734325773 false (.node 316020438976939836397534384852614613244437329069777856049926431762 false (.node 1044881038256212101518786738105554919709099240129021976232560556924078485110409501743035417 true .nil (.node 27753674230787 true .nil .nil)) (.node 368612307235798563907685706930297569548255715661085781740134337554 true .nil .nil)) (.node 28388346090673266622206678245619816003113616853334060443560499609879154024341509714309724857334456444259357 true .nil .nil)) .nil) (.node 325468452829001490387804815284886971398170061820270098707562311577160287193911929216302256753690 true .nil .nil)) (.node 164042292507524189131731447579657 false (.node 274104037190896762316653909781322314251037117453 false (.node 17609467146787195927493911297677712340001660549424300469470126578285592848952198797596736714966043 false (.node 33557506 true .nil (.node 118237283590704960382356665633082277710035972588442298865457731467356187457017624083487918971880469013113453049547808 true .nil .nil)) (.node 5617828866 true (.node 17213426691 true .nil .nil) .nil)) (.node 19056809630868293225092474526368906941451 true (.node 4836884158379996202677255 true (.node 1174558048723030635111057451765552601332155913338757536854140651522650096200990576658979779470974834878448670 false (.node 33557506 true .nil (.node 118237283590704960382356665633082277710035972588442298865457731467356187457017624083487918971880469013113453049547808 true .nil .nil)) .nil) (.node 1033937407152235207586705097636234308191106551529945177487461284366944945093272092620620825 false (.node 33557506 true .nil (.node 118237283590704960382356665633082277710035972588442298865457731467356187457017624083487918971880469013113453049547808 true .nil .nil)) (.node 94392308344345604 true .nil .nil))) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 3197475395275375011995925538957075109916937702413 true (.node 4836884158379996202677255 true (.node 12858643671374503870493911666562598239077238150878158607492113 true (.node 4836884158379996202677255 true (.node 766434888325602046875484800045469858115157998581185551 true .nil .nil) .nil) .nil) .nil) .nil)) .nil)
def atlas32Trie_4 : WordTrie := (.node 7240097775427866728233025662010036693905713900164483180575905195814964841493 false (.node 1025 false (.node 4836884158380047780022279 false (.node 3139317302581666158214927833297418899614200615815925081104 false (.node 7412503404402201907731048486715244023510021427853825854384592529737534339677206 false (.node 4836884158379996202677255 true (.node 45683079262113693170268687055618988791887426573 true (.node 4836884158379996202677255 true (.node 187117892657617687224984787179733384579220099826702 false (.node 316020438976939836397534384852614613244437329069777856049925798930 false (.node 62279763117802864403652354365918333513086988933624146952185663993601708716773628951 false (.node 110929217250330412664987408855247397482739012022163552873572356300544218380949385591249602399714373339249180701266514462268995316537724538802388818822970411 false (.node 13656272071128236133229697523341313549757458318345874722256634949674416706958690835067175327313863729834199440099505357670771978583619758762610703955060461949856555729376771356603226132794195479632536888912494384416056458959962336588205122 true .nil (.node 32290485509123 true .nil .nil)) (.node 5391270914 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233809443741423622095681339261244508254683274651074613293008131981662666477409169240493086 true .nil .nil)) .nil) .nil)) (.node 14968067202051 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 368612307235798563907685706930297569548255715661085781740134337554 true .nil .nil)) .nil) (.node 164042292507524189131731447579657 false (.node 274104037190896762316653909781322314251036521485 false (.node 295437833966552492109885688525979278314073299396370164625201719151238300914926412902220732762115316648989 true .nil (.node 2605425666 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143502422538947482634 true (.node 4836884158379996202677255 true (.node 19705814087964809139954660000594421139698795560432104541893344916107720014401614665342578118081811939756358194170912 true .nil .nil) (.node 900895658332350222383624483513531741999868212877476851064676061916478484 true .nil .nil)) (.node 11265 true (.node 3619386427930762640894994033638042797635176052695594657288599803337178788885 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971004621649516596372645260214608513535639250160658 true .nil (.node 48250190738805577040822454168215310698219551166497069127902135364300289261952789278575640 true .nil .nil)) .nil) (.node 437915710375570360112515950547223034370629945975869112360750933015678524017685 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092474526368906345483 true (.node 4836884158379996202677255 true (.node 19705814087964809139875394856680257351911467503761616367429878204976229556384798318572262099816910535320066611743776 true .nil .nil) (.node 17346591210272994960486990151344192415132763894033020710865475259461658603937966044668161249250331 true .nil (.node 43852564765154308 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139875394856680257351911467503761616367429878204976229556384798318572262099816910535320066611743776 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil)) .nil) (.node 164478047507606182644082247248905 false (.node 3186832897284093690974129010727892013273415610300901624848 true .nil (.node 6031933965315 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194375265490923994876549692618435654367750855330571195780117 true .nil (.node 11265 true (.node 187117892657617687224984787179733384579220099826702 false (.node 12451839294756686828686575838858831908103826917033425646944225760257261150356944288839965351113288798785177794337923532565794873566853102897373757790316417312846298716922642587192370 true .nil (.node 19056809630868293225092474526368905823243 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 157164307504997375777778869191816062404837008118520532873008857821861273035915703653630014792965529972726090803043148537489338256098271363594051429338154 true .nil (.node 183319465614985956486029115826008085416236149557490631951581077540769804060537620068406304305353487213206934877406363218094304304603588450419963252968490 true .nil .nil))) (.node 112389433722235206860800529638562891380184097843525967897448603876813082867672435232680402696178268596407543798476962676298746915 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 2760148344291741669630953385891060747275 false (.node 53479073902063085938139763302753356750330248882652584415074454546 true .nil (.node 4450848965635 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 91077429329889854603936704226999934347197078271005750648066822196606887841476119575 true .nil (.node 11265 true (.node 45683079262113693170268687055618988791887426573 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 4810989767569533664953350866616162571876214945394756548744299606365814706948641854206042739627359170955600464927 true .nil (.node 28388346090673266622206678245619816003113616853334060443560499609879154024341509714309724857334456444259357 true .nil .nil)) .nil) (.node 325468452829001490387804815284886971398170061820270098707562311577160287193911929216302256753690 true .nil .nil)) (.node 164042292507524189131731447579657 false (.node 274104037190896762316653909781322314251038004237 false (.node 17609467146787195927493911297677712340001660549424300469470126578285592848952198797596736714966043 false (.node 33557506 true .nil (.node 118237283590704960382356665633082277710035972588442298865457731467356187457017624083487918971880469013113453049547808 true .nil .nil)) (.node 9922468866 true .nil .nil)) (.node 19056809630868293225092474526368907828235 true (.node 4836884158379996202677255 true (.node 19705814087964809139875394856680257351911467503761616367429878204976229556384798318572262099816910535320066611743776 true .nil .nil) (.node 17346591210272994960486990151344192415132763894033020710865475259461658603937966044668161249250331 true .nil .nil)) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 574824432303576965034289059474924919413643168123686498796428616375831251918948556668829307308740235615675000011769868727991563263985613041270975927913959700512595451289720969066988594 true .nil (.node 13406696126814123799712812797608066412295306587896503383994636130081752877176869433125551784197441946860813150687526242306718412651688153630204134929270385206951234440225662403266321672041567407302269519017017 true .nil (.node 44329692238659084902365746062259894375084947573430431039514893211672636825685759600608116942862757362130127834547346004451863027384560804016450297242569349536657107739010044262088763535686759786609273007552472838182379088768680236888451641402027455338605105106929080529548290591402798230947660631631368863760251613735890639606783345852223684005269719324111245552607636963403621601387055469039331755220255219950379463948470062944750481901655219624884304229502 true .nil (.node 1040908116102148225079617537127280431992902109194890616614515165198530873167491528147402517413678976606220545430810954935479249814232693707133470482171165221045710843351633830522868884681197987866579406645113295129687082709298462544948942630062741734534836434102510529827330739474753781463886813294071014824196389282246285673335690483352692930675890316909580888658959800622970006801101241368590404105768903963124166620326530413782663869993409496880704922123213615128385010152247407749 true .nil .nil))))) (.node 4861409175665975498458508519542163349950188706832164115743510404110212501230594011952371364758418617177413312422189534675644049897335703531391799416955380987015622669124655 true .nil (.node 111553101126454320990886027862895112465316620217607095269527135373561122825316356227939245123416579137761973702732444732961255804638897817195704046068304005989863543662167946238169266831911660041270 true .nil (.node 1881348239689682142271324621640612966383953909346004972391901799124708287575495877260310773930124370594693894576512263335237263914688044830190926495718472617028859234812194500474352989716926166794810426424 false (.node 274104037190896762316653909781322314251044963341 false (.node 691362848725576825021001545535580728437014738411927360702238355934869285764370057931930019249834950577993571355389139030779191437022133093589319454677396736043113899568787071824268851857004679617336433338836958207814550917085471311558485092819076309866536176754018543979891303978750460568643342780587235284354608189444849300780449715233241525635972377396958019000862977633560988379066076160552596048610288641800040451890374519174081741935343569247257452766004497986378623157992300930226187745017912419839096757275837152326499991230653737300470622730812113912988559964245639368209565765567339802621892625521453095670967194140832474622860496870099719340923504837113013616110885679177630445108005321895778375482957284532820443727551942573931972181438554954887284793868757512034309939427631512587088004456089502066469162342132335832969610930715963894807473543341794963358735976098630934524446776107986523147136961300325540768367424737345359155529243617131111461835565714083764443089579721444973177583177876845873590140549837377867518718809877879928044414221568682585519830431981998079556013954635878551755902951064846747385359404666900560820511940275784077018488443490138773226718798169681693857603640114962478856481540103047961741130425610298474519523731085199059025920355216311813645992932263160478552802072173959346883449724548616191943853885292393178664277608046645511876888379600096066843850061405262228624321490815621530353744285270037381057984969770220777523781343857529484994951758950638351364870448998674696286182950782334220012645993779475604217262201276486523579125497313191792314221607709700489024861729260646178413218139045477141788717758264796447210737101 true .nil (.node 17613638996466728954998589074447574746475493956697726066672511693622203650057883659147852700976155 false (.node 33557506 true .nil (.node 16745106196933008329492583717685295497071559933418806014569817440717858428259564234792214511886133916009312149721094115243966003961116317706323553092147467097342283411673624854897594395461777944943671 false (.node 6956024763784979576126279597213149134198355174757822555022485251630418959255936224626650928151545637086665293453950575416201652859865164889595422785983213296821525919097618550271093366672271817858919237132836757411483320531950227831116434312056415418319895040369302522888088663243297630228367626024979264905240752959126588506 true .nil (.node 4988507138 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil)) (.node 19056809630868293225092474526369191611403 true (.node 1025 false (.node 1180879921479503852550 true (.node 19705814087964809140017237745784380287070511913936938187540267701670203815524876163963815112202661212361708827315232 true .nil .nil) (.node 4721382813670060355671880126314058694998340465100504275539544798596917687685306290866394582393208471953789936652323651071696731653690721189830031572077476722119580659031855040314286506568505343128857546767200544198028072065908746901319232786478692336836079842046866159576090738604853912324571612736630226550320418074564823282326619091078087180341868983952325771191177291668561482034832550657146618430722661231182265289210781982923502200371712333352086850635628098111578136024098360428191798002973235706727173070378139804563606146456056711471005019274601847731931132195106546294316270874071306860922578043815970218639527662217389867739332334490031005983343495320415125066956637570414363331638740792513 true .nil (.node 110892243699826584587941884798781795743736422658112162526730116098188750810083468798928123795066776186890572700511040464949668648192675216883213605963644257761411697808365496328456697277161571516330452911299856186338872225485313957377024214380075947913612275566171184312706897540364046945371656677080453388973046261524230911545077466020265904766192176402441997865269210033790984705572921283272266944098938161063970000656209288711930167132513588334488319658569430123584028602956182055006237720395961132650988119441987854958495775879450791847254106745028582871893991642950865375401651303490420990787731359947282275382300703734183034986073789761543106556475029160273247542946797606750481552501595247194679072268959350603762382024 true .nil (.node 184847205418830544621357834208879758094908733616040273817893544497138420674398232819899864360982407355999779030243420007372899149884539379186323995327547035092134378091926936093405879347122142709170744608348312258360449049353205403426359096312351067668436125935006300093695875489462010379863401469297528210109861742636681951884312364163306389837551189634246234337145784867269234830751963536101876738301913645573245298973950407905888400783483828926426334469958471544351393473299680884632452735694132910507410499494242800448404767060561009659123598909118072050972509120862984306427022585130853105873094575364375059758203317970876861411628935920039322301143732107772951321673621696661355615130656109677245845517344463424757801133947744643755342756143202471255826195256411707153455335365338320295231391129632843035019154274779991711272007655423144247395499720233079980264741824831292427216228110627434289980423696585125830048026687784425910421215962639230111971677733154954681789580882851942918554255397822326946287395503437878090409891932371321064991978048041649740452346294955574783533467452277168624543643097519623476 true .nil .nil)))) (.node 1042391902171201580503346595854730262472817503853261170983645505002332426090462012392866841 false (.node 33557506 true .nil (.node 16745106196933008329492583717685295497071559933418806014569817440717858428259564234792214511886133916009312149721094115243966003961116317706323553092147467097342283411673624854897594395461777752247351 false (.node 100694241830116111659896932390978235061453422011303020817725766957444503643125238315144114264770085774637647633793038378293186493135961865834846413282231687419989659347963214272944834653569915725494541640773403720697040041155885459183387776506980401815293464469973073683338017641828331579400080477742047867063766103 true .nil (.node 6138090498 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil)) .nil)) (.node 6443348001046723396738736404138615107543230577732617977153656567419154510410749356222652106359683529196625367943025297592974922823789003661316419567123077698218486040027338728402896543271803531794723685990660216164423696211920279981192819607751171297394751924172692551712555963234678077370561178396022642611063894 true .nil (.node 846589467281555827097767314762457605406964352117252640886257664311038229809372064181965862565542715199730580082485423778270327296428073412449368213289621114734094918644930965420527645254849369800685060326205710804272939710526563448813010713217084772719029458004781567686720052040128198295393856629990660041514696246776610698252932620825041131956171352214618949125996307365582913988537611648556141 false (.node 110929217250330412664987408855247397482739012022163552873572356300544218380949385591249602399714373339249180701266514462268995316537724538802388818823019563 false (.node 13656272071128236133229697523341313549757458318345874722256634949674416706958690835067175327313863729834199440099505357670771978583619758762610703955060461949856555729376771356603226132794195479632536888912494384416056458959962336588205122 true .nil (.node 33252860257283 true .nil .nil)) (.node 5550703618 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233809443741423622095681339261244508254683274651074613293008131981662666477409169240493086 true .nil .nil)) .nil) .nil)) (.node 1525641773131705693156883459398447251127227309108386397411924378018924635533846699954896605004288753416693450140354955848161917563052892827215614032649142629259199688594372355031228174602848322002548047497072378605734945582184596069668109635377084554581974000898799476810861166832599481130805454645456254553489771063624879094727961666134201370512089956750110071786924738141014517322301047719337505611363467344158440457284056258407266801163751424732342083664387859080647345059970561157 true .nil .nil))))))) (.node 46396807945019041737925691814558511933975354381 false (.node 53543354562384315525535070892030902547076122007370463766967747602 false (.node 33557506 true .nil (.node 206212958211 false (.node 574824432303576965034289059474924919413643168123686498796428616375831251918948556668829307308740235615675000011769868727991563263985613041270975927913959700512595451289720969066988594 true .nil (.node 13406696126814123799712812797608066412295306587896503383994636130081752877176869433125551784197441946860813150687526242306718412651688153630204134929270385206951234440225662403266321672041567407302269519017017 true .nil .nil)) .nil)) (.node 3488474207235 true (.node 1025 false (.node 33557506 true .nil (.node 29204475782435784830091337308024512639662552957924395407805356136613358368432547892248335879194 true .nil .nil)) .nil) .nil)) .nil)) .nil)
def atlas32Trie_5 : WordTrie := (.node 79262014798973390169418237960 false (.node 336733461430275473198561535725345788149348338239124541640273006684801657119304739493893123285111248531171766712351 false (.node 6258793286010049932902068173485354306363663685768473336408697524011233383845365363375654045722 false (.node 574824432303576965034289059474924919413643168123686498796428616375831251918948556668829307308740235615675000011769868727991563263985613041270975927913959700512595451289720969066988594 true .nil (.node 13406696126814123799712812797608066412295306587896503383994636130081752877176869433125551784197441946860813150687526242306718412651688153630204134929270385206951234440225662403266321672041567407302269519017017 true .nil .nil)) (.node 11265 true (.node 766434888325602046875484800045469858115157998581185551 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 11153095522976976403536033235144427639534604 true (.node 4836884158379996202677255 true (.node 19705814087964809139804473400938423065111745850178118090522891001729226700455553947561339170182085179574269595618336 true .nil .nil) (.node 164042292507524189131731447579657 false (.node 274104037190896762316653909781322314251038008333 false (.node 295437833966552492109885688525979278314073299396370164625201719151238300914926412902220732762115316648989 true .nil (.node 9947640834 true .nil .nil)) (.node 19056809630868293225092474526368907832331 true (.node 4836884158379996202677255 true (.node 19705814087964809139875394856680257351911467503761616367429878204976229556384798318572262099816910535320066611743776 true .nil .nil) (.node 17346591210272994960486990151344192415132763894033020710865475259461658603937966044668161249250331 true .nil .nil)) .nil)) .nil)) (.node 9120560121100329356493479976258999346433906410362509112786656399311709033535147299114316220017854196039670539492213656609 true .nil .nil)) .nil) (.node 99831411677044293291586550274813184649949803100901493734228926823984628883158254358840859569203082094280969246 true .nil .nil)) (.node 164478047507606182644082248066057 false (.node 189950042801147323308833182497494936780537105220622 false (.node 33557506 true .nil (.node 33280836646154858620514846938748670681963959888285667306139990967249202620075049904806138003727969866916082285586596524897328958500 true .nil .nil)) (.node 23079373681667 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 61307213065549790349061243784632907876507110958510027791 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971004621649516596372645260214608513535639250160658 true (.node 4836884158379996202677255 true (.node 12858643671374503870493911666562598239077238150878158607492113 true (.node 4836884158379996202677255 true (.node 766434888325602046875484800045469858115157998581185551 true (.node 4836884158379996202677255 true (.node 45683079262113693170268687055618988791887426573 true (.node 4836884158379996202677255 true (.node 187117892657617687224984787179733384579220099826702 false (.node 316020438976939836397534384852614613244437329069777856049926439954 false (.node 1044881038256212101518786738105554919709099240129021976232560556924078485110409811072977945 true .nil (.node 27925548442627 true .nil .nil)) (.node 368612307235798563907685706930297569548255715661085781740134337554 true .nil .nil)) .nil) (.node 164042292507524189131731447579657 false (.node 274104037190896762316653909781322314251037125645 false (.node 295437833966552492109885688525979278314073299396370164625201719151238300914926412902220732762115316648989 true .nil (.node 5651393538 true (.node 17213426691 true .nil .nil) .nil)) (.node 19056809630868293225092474526368906949643 true (.node 4836884158379996202677255 true (.node 19705814087964809139875394856680257351911467503761616367429878204976229556384798318572262099816910535320066611743776 true .nil .nil) (.node 17346591210272994960486990151344192415132763894033020710865475259461658603937966044668161249250331 true .nil (.node 94955430171978756 true .nil .nil))) .nil)) .nil)) .nil) (.node 164478047507606182644082247582729 false (.node 3186832897284093690974129010727892013273415610300901624848 true .nil (.node 12871510604803 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194375265490923994876549692618435654367750855330571195780117 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) (.node 2760148344291741669630953385891060956171 false (.node 53479073902063085938139763302753356750330248882652584415074454546 true .nil (.node 8850263227395 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 91077429329889854603936704226999934347197078271005750648066822196606887841476119575 true .nil (.node 11265 true (.node 45683079262113693170268687055618988791887426573 true (.node 1025 false (.node 1180879921479503852550 true (.node 1202659637477589880566946976640288329690954891307493995797205985375983666581645731446159224049718807960226846 true .nil .nil) (.node 325468452829001490387804815284886971398170061820270098707562311577160287193911929216302256753690 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) (.node 46396807945019041737925691814558511933975477261 false (.node 898308424857707136584055399930915130707246267360007862638591566283803668 true .nil (.node 6100670223363 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346899918987667322828702066329533318685646654668948055025352872403151096857 true .nil (.node 11265 true (.node 766434888325602046875484800045469858115157998581185551 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 11153095522976976403536033235144427639534604 true (.node 4836884158379996202677255 true .nil .nil) (.node 9120560121100329356493479976258999346433906410362509112786656399311709033535147299114316220017854196039670539492213656609 true .nil .nil)) .nil) (.node 99831411677044293291586550274813184649949803100901493734228926823984628883158254358840859569203082094280969246 true .nil .nil)) (.node 1032445437443007691816355994536363684814033703133852983127582288181579049167635524725247001 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 48250190738805577040822454168215310698219551166497069127902135364300289261952789278575640 true .nil (.node 1130535603878975583618957053389475850079512908509516381457120273973052610354438762131997767875158706462227366425631 true .nil .nil))) .nil) (.node 437915710375570360112515950547223034370629945975869112360750933015678524017685 true .nil (.node 9730378162881558338041023403953863592389978591993418170934057858777735835673038853566690499661223965724 true .nil (.node 164422927491734003267860006807583892037750468347703607167439255938977674618584466763361833360774429020639986718 false (.node 9367722718933415612898018357642221060253145573513606912378981035405912826048678832376071273328670371094224803698604160955653773684806795980178472 false (.node 33557506 true .nil (.node 2006916294118171313045363915372133403313749622067255307708726663826033673476830207553843908245154523956253 false (.node 816251026106666037108780341465477483811093932302145268375820103938908281090693675497459212388716999227433463709959390531706691788110999288292317883120854485911461434653251928616137272192476203994060502728955882962930241487567797312 true (.node 17213426691 true .nil .nil) (.node 3494874114 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 215732242341683068328340742345673641761742415594933093384468132154387 true .nil .nil) .nil)) .nil) .nil)) .nil)) (.node 19056809630868293225092474526369191441419 true (.node 1025 false (.node 1180879921479503852550 true (.node 19705814087964809140017237745784380287070511913936938187540267701670203815524876163963815112202661212361708827315232 true .nil .nil) (.node 208796889789556515992824264473603115150480715675241670272526381245179959806405767347884054232376805786642945152265728554716264541251011751743856533876091271936972199152690173450748889308503220244955093894599805341608482137365743583420024160218555762754083457851830810635362337183405617911967634067881008032770889390446991672528818269284663595233489854262764511365621204733721619170726437291751004717117735451482004612196435109727631110607164441814880027769698237712244588491248350395745895605225400881042316150936341226983701243576895109440730486220687665458153854012557321034685120397470873483521651627073408716093122819440455429264117499299662265662390043208192073986241867925930913862668961505652643380947613845542199142818686249294720036375187932020574473594893534073004052287580773055724858947550173833482891621891980151524689629653037972190537687446182799182310034936080721288958451926487112454360918138933994082440986333061522731893736962298710059347152680047720451607288798220098139097802202596878416063703986061202306599748597822850199390954884560238865051423917391907793845165747285458677526570465145087043126988945734798705438612858435685335855892284309346822253990390165519764693842201151233510394370743090712743233064083541043693630245962797654925905289221269449018776810800046405276310225808239536389409111365873369957306987823762804 true .nil (.node 155285124382565953775054010971760580129380066447381594351600265535602647943417172355318897158283378337433973873464315804595924950542211696987207685547958444926033062495736453335190313171694239649858399312415732378590680932408311225031484885152815119785843435596811502875243035708223270628459204998748970108700726963799264093615424128669646707757175788302423024237906731730836504881861518857347778892305365048009801591314983355975416713549373120566091532307286103628515905717494497892556275800562293974252507051867726870892709773284247915700598733080199271867790658696437686728302897492562704000605769660988176741450988770290495308151788689099802854819622363022040474030135397129490029376861191699036300094258905124027935057645221001679339858982444851943168702303084023873007456177948480337559263169538333229627178471187347925428825187145716152881055397444739157124080663824453955696682192489370504845670834562552102098342095058267412379982823208023535842035260100933325899183737252046763027688266561688513894740345872012504105333604983803347882274478016542296607402367176084157624876918329665957627768729618466683298600754483612232097600595273652718630402404606033539060484850488234372024940414172825440461417060682814428271789943942125653780332274944634633835782778115286875125916037712800464377438475606967065760450070200402344093000633186007449471386311981233653721980945964348215268974475985565040648150665214036957370967870282109134796532060527222362660960384773034609694013821961091049966655237557499989391194563317205955970949033427890855496043374640493693782700035542541072816767968982140349965028952400889894861362130449826961526179571685896980891266590731911590568480195524194284015957340193331385682690573677422136570940434444731984724878407070748707389606232776970879402773998 true .nil .nil))) (.node 1042391902171201580503346595854730262472817503853261170983645505002332426090462012392866841 false (.node 33557506 true .nil (.node 2006916294118171313045363915372133403313749622067255307708726663826033673476830207553843908245154406677533 false (.node 11839406171129948310222067043978307253139243984882150126443128291482714909501356205486206310277396992667014974788890477361133720903985453475489549782429789534611365357504989478878831496688989913924050060217576865027591229 true .nil (.node 4250104834 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) .nil)) .nil)) (.node 543350336297078322425631675159795799733828337475840027709520568031939588056562205862710626296477004783423512795754491048640533440471889684983337428482005108888180991574124996588303206718175803029020622302238743564651580 true .nil (.node 70659712400485075407895441371262151849421198861299758413178122740986165208316293452579529632492034410819536802686254564147240351785016845226862463549642053655335959514185780558771514517363325863312721669879717109554286536929397383838321285429380604890578696469683899925001010565279634114466377921958995 false (.node 110929217250330412664987408855247397482739012022163552873572356300544218380949385591249602399714373339249180701266514462268995316537724538802388818822489131 false (.node 813977245755686529471260161598999115810242791077248735562362369875575107750814606849382837254635317911756005293101391653464554463840708658850831029120711204401049359403656205928517945575368134953530841404944323564532784161565443136 false (.node 33557506 true .nil (.node 319720211447957622988713164296146077722827705357 false (.node 641892078937259033408494034750810758759724443324848684354198995147625376439252530212117660311031506391193221920122276761225458696722553212891452506733006569474946741124038253850536990228367949615490963506410327265202270345371103684275106995334492777832515817856416884942360680008414690320643794724233046650235881592406522463428206454683265599395810007219767092891155958887 true .nil (.node 9830165506 true .nil .nil)) .nil)) (.node 22804420252675 true (.node 17213426691 true .nil .nil) .nil)) (.node 3755011074 true .nil .nil)) .nil)))))) .nil) .nil)) .nil)
def atlas32Trie_6 : WordTrie := (.node 79262014798973390169418237960 false (.node 61307213065549790349061243784632907876507110958510027791 false (.node 51981145377012278986187174487452711359928695166999519859282869476536025900087988601105019184975060111120135758931500433177995888189177352255700484563725579948180709886067265381361469227764491436573414670077514044094585129475580317994274260408972551507617086830525838655982589929614050776878423868335267469483574359 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525232015773297922658468370564279602716259615918578230850611916703949697656554523 false (.node 33557506 true .nil (.node 19056809630868293225092480438717968577547 true .nil .nil)) (.node 11265 true (.node 215732242341683068328340742345673641761742415594933093384468132154387 true .nil .nil) .nil)) .nil)) (.node 779344629651992365228308824582722771459589337921070095 false (.node 899387243973559836415249362184006602744911795283849235477953043813630996 false (.node 33557506 true .nil (.node 206212958211 false (.node 48250190738805577040822454168215310698219551166497069127902135364300289261952789278575640 true .nil (.node 1130535603878975583618957053389475850079512908509516381457120273973052610354438762131997767875158706462227366425631 true .nil .nil)) .nil)) (.node 4519585223683 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346900997806783175528533260291786410157684320196871896398192233880680924185 false (.node 33557506 true .nil (.node 206212958211 false (.node 48250190738805577040822454168215310698219551166497069127902135364300289261952789278575640 true .nil (.node 1130535603878975583618957053389475850079512908509516381457120273973052610354438762131997767875158706462227366425631 true .nil .nil)) .nil)) (.node 11265 true (.node 12858643671374503870493911666562598239077238150878158607492113 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 187117892657617696311286470315266305788437489384462 true (.node 4836884158379996202677255 true (.node 45683079262113693170268687055618988791887426573 true (.node 4836884158379996202677255 true .nil .nil) .nil) (.node 1032445437443007691816355994549219189168105625338188679866311589001756673117897867407658009 true .nil .nil)) (.node 2976133879737150295675566978653446441989192579732034874667657372030864528721265467774006423796832356994715874615037309050067839065525285 true .nil .nil)) .nil) (.node 30414143663798278190274783413443742896565475071528075145586342463975259163617718325233504362617758288450193133860443266223138 true .nil (.node 604632405523505247356794483074384331753400911342632255083747135734524817670067319413414674060177114308895801069221622401782285739747453287468807440143402578677550794104452477941566131005181097900152607732541547564091 true .nil .nil))) (.node 2760148344291741669630953385891062184971 false (.node 3187601202849333640226111608907780453582420878568445707280 false (.node 33557506 true .nil (.node 9367722720296510002164934080592348215352318079741328412258945072142580207184051849204879436065314843507744229032569898435778722010283013732043816 true .nil .nil)) (.node 33905888273411 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 3209122709849660743290223330312 false (.node 66919930954808779862464333442705643127696396 false (.node 1025 false (.node 14225125865004633276520567148955826675396366571807338037388365923169725609786418747031308682464371621038063297517230519048282620549110676262725421669456658253520479033213022889020467686706689373548773713060945453809567015534689536090619186470373202778270788391410940964232978568339837209186868268966109159255228336987510689775586252542242141036628183938633430358277252456414964863564294440021033147543261324525573929566533902466503536466990456432781746312318 false (.node 15718929601979597566018447018420369819522318015643703454228215670792630203780418848406361809858206791670138722128916647656366837019888693254530486389235473682018416593766143232186301871414615729324047299582033393418532001008500635823119393838458142662534215 false (.node 6921256953352866453220191687685744998886934439777686834305272002331833406355807308407661146034790737361352041205756626086627182579377262146901414274697235347076615836471265864216576636729058685311571290320507819772398694513816960623861547641352723314059915071718027873258388459420067318043173004170001493150872013014764094554 false (.node 33557506 true .nil (.node 1037720416986078872551991265044932421336928207768807089154238638802620504999313834307481236838343581191943636108054852140493985128749636379063892150618480478669312679698329031221171208920737858829526069445305898926688957535752408811669943788583963622296938509611563346276403664114376525422789402239173144515753896691894685703469589727241581089174233692963862377063131436665453365797348083408327483701347306303810676213283599447043413409292816461687091920107833576634239477479550836542799058929952713254137403396098870019262148436913381869197085279182024580407221705816143939578878556318873976307099224531770799903698880455777833900602122233576415238284656044756708403949420093422113958499434428343960678349071891085049990344 true .nil .nil)) (.node 1524737 true (.node 17213426691 true .nil .nil) .nil)) (.node 4182977538 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525184970819927601008116671099523629080063899756082330202093117338702091745496091 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 698929485762211017615923293210388130518625809749457487323648195428174212971628872328700051015165636187175366577879141430476097911242310246934067499592415654236950710790403218577128526653669953638642716308337053944055605907138788083777063877531680120517396967982122697062528719203919589245322599445412474520530159663067483063159685896361686410082242429030102912212954242960458637377212165893459674619262218863801434648331579132912333662710866825144863607961035062805860306258673482400451561183654898581204748678370590376594632433149928878229739483392108998985919478616581834549915753273860534351479118579121502944147761017923020959895751304795565672988093075557804613533997842102173011180330346599995619618887554931513561537607541962 false (.node 7968702142535714766119517703901662692940137549014567464546905405472376282565894818766296175148320138023766248127511247401100971421383832716863846845414358844668860512349197206794070598866630276471157323213868629606750477899515669133861054497120571919728633318785063129577845295377752348127882377679390733063855426966282530308145255266505163871 false (.node 3534897240512282309183165668763216678304404084599099322209624074090953586654126151381086511506494040160298275064544796715154924691656866664512671776523122037674393303886087638020530020010449560205438540875600428441806897777886443613991329160827613058101301387860543246070119263506817409085482170718524003027516248376904860537473293559305042630322749665278303276996421724698721537667167998330080801634492992195698 true .nil (.node 2184193 true .nil .nil)) (.node 6070963202 true (.node 17213426691 true .nil .nil) .nil)) (.node 122068084719464924792311370041061338407580949610420541720932613196748644639183090472802640074108115072723768317271922244190437921322023496757950021204316583989111520602846541198181633615371196065126469887742814385859667867597941046371058967858539050906042183798116725238999901919491183100668449100495298524060350006598077128432868338868969070845458676520748968344133615150280008409252139560414388569592560151798181829747748067453880502054478664247862907386146896979946196775253746897782602411238100219128205842991111833624177771552436675852035004761069744847493273081797794937345916606272474959149280711999856800404183718727150517791636914310443354824146892884908439163267826269551418137155448905957483335588395167440451619873692897114754066498521915582212049793479724466108751661451107054316495946498126210934889455761445535254150467046923807204430724676021015907770543216098820313108555125624923734127391067154765242119145287938174502816254384885262965568463568256961572632019010135095999762 true .nil .nil))) (.node 2411923049403436590086 false (.node 62279763117802864403652354365918333513086988933624146952185663993601708716773065751 false (.node 110929217250330412664987408855247397482739012022163552873572356300544218380949385591249602399714373339249180701266514462268995316537724538802388818822120491 false (.node 813977245755686529471260161598999115810242791077248735562362369875575107750814606849382837254635317911756005293101391653464554463840708658850831029120711204401049359403656205928517945575368134953530841404944323564532784161565443136 false (.node 33557506 true .nil (.node 319720211447957622988713164296146077722827047949 false (.node 38259749349192323291808011218953773901446130473902743122231900402762018229916842592484811562957257413339210863120691583229628723664435935788837224646389875976738139457943335405024110688469883776634392947340627149653570076547330837504572093208699987997562636009241156872651617527509611268081891222252431312217466926122100500072729972284034824335325360728488391214181 false (.node 33557506 true .nil (.node 33670468160340089643965688206804002488209893179340708824575772323968753363194251387455670878913136437076123415583 true .nil .nil)) (.node 6557637634 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 15071171595267 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 22526217161299963791998518503773756246123171467217427732420042747106116169566143497034009187402030298880295138486035083499268655110345342869832456465653847665785618797362728030192060466611402177963657175800973836098113628046791594352778883021672042618424391 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 2546682882 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525232015773297922658468370564279602716259615918578230850611916703949697656554523 false (.node 33557506 true .nil (.node 19056809630868293225092480438717967606795 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068328340742345673641761742415594933093384468132154387 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666158214927833297418899614200615815925081104 true .nil (.node 1144646908634038598423803875365425629688811126877558611977358910873186344175442671881326984548699522147989867309199521271988461642253492430581417380905 true .nil .nil)) .nil) (.node 10886817910101494446257792231263256253153971560253440293015498421497978195818030118412441567240127800129994481246085244849798926220017011750 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 7269178246147 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525300777052570829285951304933917099203229824823280493019043089008221258251523099 false (.node 253944286895722655160247317249569373808463926312811237827754320835810904162581939751960 true .nil (.node 26894462600195 true .nil .nil)) (.node 11265 true (.node 1018766710508675825335394799039621374238768314699451234280241502126928688838122722234991641 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258065409786599211307665303969948234989882706639450443006789204033324436577924733678361971266236083517911482223546182945319046686824375344983886267850080122821808156509765926254883468660009168030017075806441475681462797632889160606001663048 true .nil .nil)) (.node 632806381909770754167486994588856914709102220072616596482693911072781476846128195376878059986609255726914458471706059924895412852917873840026024165351809516076951081888461672105026355622683712583777091772090864920566716699266123128900673 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 19056809630868293225092474526369191035915 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 67703388249882910177363975 false (.node 841143958745828624107494244593903741911725779431172559679280857605963463461246946615998403781756783844149863002595657022024786622056945685712370803019461830518116634260279197595175732908179511516141130922426983094190516000547849971758670897919749410493519184830798572106827 false (.node 523477240831630611598262069402453801657084633240918871448327146627944254359858354340838295320228131611231983855998058710826247153112056995568407852748108229156584000212750785585 false (.node 12136637767866736538769316130042614644343199719901004411564737768148014241978755198369971926713903503761825539316149477310333258980766935201638850796834351626755622005517931389199901827896499394210286273976808750804756991711124268279405754619593076281279965237025804700668173714727117142962694085896473246860637043535139042840921029052701418642846975586594838820053096768460934679396073051056562446415531516446476591225286813464073418158981308034024678002156441357714743959637057409008909797456243548845745372960746564977034881017726652114125898232744386157562113190787026079 true .nil (.node 6289124354 true (.node 17213426691 true .nil .nil) .nil)) (.node 17339694674947 true (.node 17213426691 true .nil .nil) .nil)) (.node 82979077363968845857040649597978586637555196351440984202229207465483686124739419672085332372698533099413812595769962129319039273276401392311904854268589148141451567913250549705334881923449311682386979372939399508272450529391785916066880072409324658578500798981856000816819784187296414314856240368789157160510116472314830003741977939077494054001877211459279644113043965312627153818454563883778432439236140561616819046332705865035907045843715948327145953903690879 false (.node 4421391632131009256540409416869714370199800009439694601778600633578154391164601393868181666257989893613676973085913292367859514065128885983744816152447132295791673765295116351982067719965105579117597195477007696158923976059577474370756682243701693627899800051862678821963 true .nil (.node 25072884614147 true .nil .nil)) .nil)) .nil)) (.node 852133777462404183482518013204104275294434296717427130157689133431421867451859627974994233851106517647263991436544682415248463946032467308012810742687102341127311837733845869010739464429145041411198841097110474921273093892913183388965975349307015904753862517618562458243013242471898047150068367581126204914116684574735332697071907788478968114717868448751447675795206608385306969664235305498781697136886597344738912927714260367143230326588259605406844 false (.node 936921215175366256595757425929329980583329082467776742829574088501490962730671098733327496639383244017966909535462656477473189653151553467186122321440903763891364132986434890758174769366658671458008724426163449124591882365573250658709919328737133637 false (.node 6922826634835033670225833797133144455891228380363341244577511207235709943853223642682731869527811932113623941232963936944667899274497453209474282052262219982430887615904482768654281949965020987233145538985328201543116051024338179435953275699272076058988421092382704285387328557748203973527137971045770343517367574811211992154 true .nil (.node 31328144307203 true .nil .nil)) (.node 5231840258 true (.node 1025 false (.node 33557506 true .nil (.node 489969798368694168223965683845167113440118069191179109388452679735585554150862299919405653744909552668 true .nil .nil)) .nil) .nil)) (.node 41806595583026899998978880222151481118324545443016890430793569859558901542655961493381527452031622896303986984741007313754737054911851536895412425647996549956291354747218502924257209160637360693470318759009739916711525114200413780241791825187237204932920360131768819861640355803111973331809168247566117518420346941604476331909216734644601242737417350894250607756684605728510023072135871392664348658303628806508417294193063350914677220264045154493405334689561329198888799872960006262429124873605006154075839888330954149204224763194707834368763280848546060981764141598807803002741947616162756364230743839128519761941585599673735155873167692050968687106748211847203836860988318131637263285843523205659242592923242601977317092552 false (.node 182381956524460407504361503497430027240104459013365850630600595955644522802232420469436537942154204045643846356812511957016953053845559288563693254519850714589359269702301319738249197272000432136422739241096534869991792939945062994163667421023450311898777649935686463862044843660260131170500833789827823749463528322339121921880323132484039227725204627082759299816770797083453509904624654871409619946701110092378999883886224373577284378982099163938505953753488772912778328030261720043785692685876794680591230362171992126086044432360204730171457262922598201418673655078307740058559349301512651216108810701662090270166752763218063656211130596131898421458922150207637272226063352422408001353796493698361538336852911206579069416048663729316826317 true .nil (.node 7480646658 true .nil .nil)) .nil))) .nil)) (.node 461788656874315969476308646799531614955679756353203620111913810991454155061187521210602693428704840257757792700447 false (.node 253602798574564664295225022075352586909832356258152942231505954966837930601207376422698735910260479407176515294453140574553304080424003520726829052330713532160521063805139632478333782211107564991196215 false (.node 523477240831630611598262069402453801657084633240918871448327146627944254359858354340838295320228131611231983855998058710826247153112056995568407852748108229156584000212750527537 false (.node 936921215175366256595757425929329980583329082467776742829574088501490962730671098733327496639383244017966909535462656477473189653151553467186122321440903763891364132986434890758174769366658671458008724426163449124591882365573250658709919328737111109 false (.node 6922826634835033670225833797133144455891228380363341244577511207235709943853223642682731869527811932113623941232963936944667899274497453209474282052262219982430887615904482768654281949965020987233145538985328201543116051024338179435953275699272076058988421092382704285387328557748203973527137971045770343517367574811211992154 true .nil (.node 31053190872067 true .nil .nil)) (.node 5114377218 true (.node 1025 false (.node 33557506 true .nil (.node 489969798368694168223965683845167113440118069191179109388452679735585554150862299919405653744909552668 true .nil .nil)) .nil) .nil)) (.node 14211901232131 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 22817481294811689467243870882384992303085549976847505907791444848544421763950227947128198728147012932585170404254365210145210176155092123451755738807135543453779435697225436647174895133648346728859593452517233347079699312418053210994570378534660496231520336055043043606671767087218055975894771985813436388386504124929143340917752696201605319785390247082816497502809580513545684934688965739 false (.node 263535477646053389104629124216420314919936657514553940402185954664835595557963931195031503811954849577765284364575939915648669842787318586334277162101693886267642603236145755766753418443507288641786408154786091813977001670573799274608891144019466258758294585111625 false (.node 182381956524460407504361503497430027240104459013365850630600595955644522802232420469436537942154204045643846356812511957016953053845559288563693254519850714589359269702301319738249197272000432136422739241096534869991792939945062994163667421023450311898777649935686463862044843660260131170500833789827823749463528322339121921880323123833626880962105032076439424844373441387971730027396899255967894050333085878468245835684958471143115456531507744916978566190036504652083285276368884950249336655341684529116687094775264123972577090829756078858751892391994472210624920462152452525423445613099516401694142835425078566759025319942875267825328903250320555399945067714572292249595018685129141219642004230493021804165229294136210187199881914867518669 true .nil (.node 7363183618 true .nil .nil)) (.node 20329822647299 true .nil .nil)) .nil)) .nil))) .nil)
def atlas32Trie_7 : WordTrie := (.node 68748838915 false (.node 5546693561474412014893752331776995628301753630156006281993968584989274426827007182374938809430868247981617890915673039203370797092 false (.node 107752508890123796238535887237730740357577115102760686234036538926703657352862884393237123083024697613707698799171310628504989029437681928244006338331732085458308273173950813676197090378325184400268893175450245004015876438845283301384455190745805136189705385475781281534968785744191633625658956944144650314167481309086610970489884792878224100995743561936607024246994857426033577517406086390547794402214458428529 true .nil (.node 534994154596670769078605597363546280745162899769951833352266252297565730107726634942954987532486113615051388730617037281304317751887358020639168432600924558356369092825188401913251002468875572692520330940878270425166822224692149939770595762132027901654122927351281728224734316102086410908954814392859260848264553368160866481584897038880798450753385906851494138270804365355933227546424891099989451422017110726382364720788116931446576687937831724146538300721116481706268561590784449739715709479398911830743576647016374997386176130674598562718599986476533443246047948360344734 true .nil (.node 4297006108744183204753837284361670341657973809499927218024139705454370288081285650092606447882422249394088263456118296718143024708975614840293579754721449354385878842301443600178261167792637408114294027801288471108890594222382355944397376203078483217202342883422037065724435702931452061026494058309351513328899038851852993532616672752403255653626564079603174876865834450685769296794775903506895722825930074114886832803115575056633343432940201811596622697935372682249951346900175741514017351319690942771574462021682950722704 true (.node 4836884158379996202677255 true .nil .nil) .nil))) (.node 167682064716051488260102 false (.node 2732333396995 false (.node 2411923049403436485638 false (.node 1044881038256212101518786738105554919709099240129021976232560556924078485110381662156844057 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525232015773297922658468370564279602716259615918578230850611916703949697656554523 false (.node 33557506 true .nil (.node 19056809630868293225092480438717966945291 true (.node 4836884158379996202677255 true .nil (.node 106217866221179908 true .nil .nil)) .nil)) (.node 11265 true (.node 215732242341683068328340742345673641761742415594933093384468132154387 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666158214927833297418899614200615815925081104 true (.node 4836884158379996202677255 true (.node 766434888325602046875484800045469858115157998581185551 true .nil .nil) .nil) (.node 1144646908634038598423803875365425629688811126877558611977358910873186344175442671881326984548699522147989867309199521271988461642253492430581417380905 true .nil (.node 574824432303576965034289059474924919413643168123686498796428616375831251918948556668829307308740235615675000011769868727991563263985613041270975927913959700512595451289720969066988594 true .nil (.node 13406696126814123799712812797608066412295306587896503383994636130081752877176869433125551784197441946860813150687526242306718412651688153630204134929270385206951234440225662403266321672041567407302269519017017 true .nil .nil)))) .nil) (.node 10886817910101494446257792231263256253153971560253440293015498421497978195818030118412441567240127800129994481246085244849798926220017011750 true .nil (.node 4861409175665975498458508519542163349950188706832164115743510404110212501230594011952371364758418617177413312422189534675644049897335703531391799416955380987015622669124655 true .nil (.node 111553101126454320990886027862895112465316620217607095269527135373561122825316356227939245123416579137761973702732444732961255804638897817195704046068304005989863543662167946238169266831911660041270 true .nil .nil)))) (.node 81976063932743315565836123844898614937466972797448754122440634562869661399764566489682364040779341459116773018978749473 true .nil .nil)) .nil) .nil)) .nil)) .nil) (.node 4828931965955 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525300777052570829285951304933917099203229824823280493019043089008221258251060251 false (.node 15136259013159433314815003707979284155873294252920820583567280819166356573258774 false (.node 33557506 true .nil (.node 5364015047028057799728206319439930713566087592456872975 true .nil .nil)) (.node 17511543710723 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233809443741423622095681339261244508254683274651074613293008131981662666477409169240493086 true .nil .nil)) .nil) .nil)) (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 3660340030467 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143502422538946417674 true (.node 4836884158379996202677255 true .nil (.node 49061639044178948 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 11265 true (.node 3619386427930762640894994033638042797635176052695594657288599803337178788885 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971004621649516596372645260214608513535639250160658 true (.node 4836884158379996202677255 true (.node 12858643671374503870493911666562598239077238150878158607492113 true (.node 4836884158379996202677255 true (.node 766434888325602046875484800045469858115157998581185551 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) .nil) (.node 81976063932743315565836123844898614937466292518924484889792521083332735358305928528522453402465609645810726529342114849 true .nil .nil)) (.node 48250190738805577040822454168215310698219551166497069127902135364300289261952789278575640 true .nil (.node 1130535603878975583618957053389475850079512908509516381457120273973052610354438762131997767875158706462227366425631 true .nil .nil))) .nil) (.node 437915710375570360112515950547223034370629945975869112360750933015678524017685 true .nil (.node 9730378162881558338041023403953863592389978591993418170934057858777735835673038853566690499661223965724 true .nil .nil))) (.node 779344629651992365228308824582722771459589337922116623 false (.node 899387243973559836415249362184006602744911795283849235477953043813630996 false (.node 33557506 true .nil (.node 206212958211 false (.node 48250190738805577040822454168215310698219551166497069127902135364300289261952789278575640 true .nil (.node 1130535603878975583618957053389475850079512908509516381457120273973052610354438762131997767875158706462227366425631 true .nil .nil)) .nil)) (.node 26035200633859 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 778549408711742668002034695 false (.node 33557506 true .nil (.node 206212958211 false (.node 6181083251864275937394650430472 true .nil (.node 141018966217930863347515540299421594986031935972318393359 true .nil (.node 1242406536085898072093179114274708959097276885575182706371949145573956000115003551259995159464186647953080491313714909799175107556388 true .nil (.node 28644971030861263078017888709756060030580575886211660946275425360737836714872526347652231617317765536687637011118738560821687095974535538138228114492034659371 true .nil (.node 14947800204288939513366293125894691835711692743039862129504365579414412567756521208966144891153820465676646801462733162973087542603943676672768177800538068280208012711108013729663951532954802057179751536519710094084647793347646 true .nil (.node 55571585132637037303890452891264764021062731097863450107581209384389102965016911215325827091516701347577328441868876961619806427293880202577548480700510165210360603580576622478313407533366088038392081172775783482 true .nil (.node 344632620310683321768192894730119161637013510982835932343350692518221172915201201854687212286478459712876302324687213354452863665798391941374881241581683877791960039209906641615975187330404495644874164892050562925796911409737020921771169346876291953733 true .nil (.node 1307061930894775738106463965838320105998155639038257156998216536320847694001889349938269036810946599012378174425603086260240216374211328561333306956059435592446464503570754936899346781359228589139722126293738135523084569868809431469274177 true .nil (.node 10633007035503726789260432509036769422556180926281692601153829902020097308113692263447302393016439721321448183236962515336405444971220095457554627967044546749999271532753547615977200913834844093804849141256594776885710560776491289390833330986586821166035309087647680945832733543312475038090440887023400728601437270 true .nil (.node 5459740815205862244211285644302580898049896524405368138838352208848920101249883207246976436895313516799289530864580558032262579127777640316006312772417470392278212332719128503554498568783276980213759937958952340316775659621592026781452304982361405273866286479465798820259067789435459662452370742930602288282607266228209387282865056004450914347310805451250137894429617388125999293453509921751412524142 true .nil (.node 250634450151836901536385789269204266727336616287930847554199157206522624727991834944750462068781280944991087470473784452886122710526116461769969550737906703407310481040788624279228193884525454349458330867197202645221468220739911885478329777442154544070810562020677240489287249241248362643847211159645457090586048816104015686718075669853277 true .nil .nil))))))))))) (.node 67703388249882910177363975 false (.node 13232107711282180 true .nil (.node 285891034850496343271432887208792219989003 true .nil (.node 383632870055866928080851996504728437624945120421090554947882370425036573318165 false (.node 15136259013159433314815003707979284155873294252920820583567280819166356573258774 false (.node 33557506 true .nil (.node 78056692248036529049978799876988788506422284 false (.node 8782490740516286402996147962971958360422066822163675944764817377640692391354285340180781701659256533318067019260592326572213486957146052418962221321651205351937507593713358740405814323 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525184970819927601008116671099523629080063899756082330202093117338702091745496091 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) (.node 11702952223747 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 6340566450856086820078947904781585432266178654275044810956138549988816850006721216868924925029413456622064657905426427900321355483455609448055863288089951043306748236154268632688565871565498175971520598315880237928414476707092925597542813607626966493821712343492527656011 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) (.node 6719304954883 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525232015773297922658468370564279602716259615918578230850611916703949697656554523 false (.node 33557506 true .nil (.node 19056809630868293225092480438717967180811 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068328340742345673641761742415594933093384468132154387 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666158214927833297418899614200615815925081104 true (.node 4836884158379996202677255 true .nil .nil) (.node 1144646908634038598423803875365425629688811126877558611977358910873186344175442671881326984548699522147989867309199521271988461642253492430581417380905 true .nil (.node 574824432303576965034289059474924919413643168123686498796428616375831251918948556668829307308740235615675000011769868727991563263985613041270975927913959700512595451289720969066988594 true .nil .nil))) .nil) (.node 10886817910101494446257792231263256253153971560253440293015498421497978195818030118412441567240127800129994481246085244849798926220017011750 true .nil (.node 4861409175665975498458508519542163349950188706832164115743510404110212501230594011952371364758418617177413312422189534675644049897335703531391799416955380987015622669124655 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 2364510060195292779760070383037051736973335497115541042916513436293671400508861689276566668089008518102286195033814048 true .nil (.node 51833441337474010176493390849300234424333412832431515330411338078812632788722279545624695440164323215288830918338389040477398718485029023921191 true .nil .nil))))) .nil))) .nil)) .nil)) .nil)
def atlas32Trie_8 : WordTrie := (.node 5446844184800154066472113258503562331147 false (.node 5576547761488487998625374790206680087922700 false (.node 4136860013357550254480690027884852652621003486727788892657716735764340171308859955085523912793548699349597845585206382772131729211872684949920245873884526675628254602673199 false (.node 899387243973559836415249362184006602744911795283849235477953043813630996 false (.node 33557506 true .nil (.node 102554495813888827539790067620187905515914125444329561900291659923100712402824135082956035929099291 true .nil (.node 10926691628395674019219226911307740546545638101098705746223835216433784140862546039215173067072935801455998999501731133942461783859416512527637544 false (.node 4421391632131009256540409416869714370199800009439694601778600633578154391164601393868181666257989893613676973085913292367859514065128885983744816152447132295791673765295116351982067719965105579117597195477007696158923976059577474370756682243701693627899800041620497982539 true (.node 17213426691 true .nil .nil) (.node 16480449489923 true (.node 17213426691 true .nil .nil) .nil)) .nil))) (.node 9571993953283 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346900997806783175528533260291786410157684320196871896398192233880680924185 false (.node 33557506 true .nil (.node 102554495813888827539790067620187905515914125444329561900291659923100712402824135082956035929099291 true .nil (.node 2667649323338787602348444070143491344371493677026051207574178519637154331265270029105266862078353467152343505737727327622671333950052861293607 true (.node 4836884158379996202677255 true .nil .nil) .nil))) (.node 11265 true (.node 12858643671374503870493911666562598239077238150878158607492113 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 26303930950692170399500165310283347235467154480718664971779370012532538721415341591645927288643616042111905935143369678215301915127499496032914653889380212661239183008671356379505696093146314861472066954995059770 true .nil (.node 597819618023326158598870483023477193252792499503897377502161832712860443336299868062270240003442940056183392902948175994630454904156949577302673434452348749437707225801861945595915218521638049402721498992395384125203462878410491027272769 true .nil (.node 2838138360612898915448620937787658739384225935656612633537078528967150060791791737906803888570464775785248102909190681192568933898399724941416997531539755881015739480834973490450874357392517423335860544631114883315454786025875080086545597493610720499178558535 false (.node 53543354562384315525535070892030902547076122007370463766967747602 false (.node 33557506 true .nil (.node 91169029936557414230271333295524062802687700243146897944803803815279391072009215819306047982688091110644745021130008872184155131204472455893012376369073655884000799568867309311507131950400949175321613145336395900994170981692678868248439874 false (.node 133600968242687405954761660831498532634113399295207938314155442499726598928031026879156513056213921798828647471227019026035162388120139519591456101038226622097413731088647887628038135690826878826284321141335445859677186266149602624971745663896837539293543149252810377143233146617536367170008563618821323940699571494086985318056645987906372437841237089 true .nil (.node 24213639429123 true .nil .nil)) .nil)) (.node 13627609461763 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346899918987667322828702066329533318685646654668948055025352872403151096857 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 18640530168038650559724272794732567099094839272777594224640192897814351572139564956929731183048354312114825990868009796825937825851202229469293423051493380047490473559017515421153371702466356497134378961382883198919120251818642181475506744287907765384848852059469626889749656026667937321803308999762 true .nil (.node 428554798353582211650177756387895356748747317968146613150053803107923253642088641963264577462435395281773273672242706780054613871667311217853815996087535430672285641380335161632513653353434660586146020229371576477953952763570882507763560280492993373387707555929814949392664034028957842652448284749763997333588044273124652121 true .nil (.node 121072539147813334072115227093530180412974044864548804752925473068652468524446830795743382053717440695120573526220287002973932816661915902798833174850373480765173596490866819851643226914721951701777826850142188417386511815891473237736137369076242503174409981853486689711943485389002480629613943276782999722873163534054942624797479968615517 false (.node 53479073902063085938139763302753356750330248882652584415074454546 true .nil (.node 19745530876931 true (.node 17213426691 true .nil .nil) .nil)) (.node 792462308404959369746161995536703213881642255125018542690108681472649772554828716283160707549734484266171524514726180810919561342311739779881850760670148253359520563830547701780952020570156921367446725924926025128074247070912324339978439309819392231301012850440412578276407861899830304580194851122574141817713363450196560791231770844319112704681135959518206985943118920431041640 true .nil (.node 18234586223557119242524490400379800133101559089852619945946028249478475467635269806307852663347315161440818070435945780178221764901240459010101876848024317963320790750921756005960075003393618595727305810883287466706578570623037810685672565475459964904690450670835992658799335442499933327223184179691673342783254848424554118263340544359990734014569890219842331192094048886724506165507626826238116377932911 true .nil (.node 306711992865675086923681244362095879538573196039936924613191698622320121909782831736345752198780683498924062401808805748101050814037353548300966632869711659028406668729030270024313774501590209790073825818939638501335489173380251566834692750372982997458746414326943478017260409285431816664371429843959870328016060645781100416437472200192416890591325947938230835852341883988639544122828387841153472067558358496369 false (.node 3186832897284093690974129010727892013273415610300901624848 true .nil (.node 28956642673667 true .nil .nil)) (.node 1995298623639515602380964543434759440193453890932698258712767799814410683298693320778335186206757426653590278928919477832271109541581448397581254250742699873183966758337390057335054251647029338765649052165464044883469868659656289168431774929801025768697078458364276617024179435254195073992332226440159478399132575828250123569504732639096271479402197547282648919588175643607870903194432583388635711901615943796759782339894169418009979571501278760662140 true .nil (.node 380382287118883162146673266777241497477772332408814883961235586431596888029544244812102835046466179707677795993213124084070984490996529741004247932990779705798357784076405677291866084146559839847608303564471853506579567190560320212032 true .nil (.node 46959276525138212260927237869886339376264752570028972832837851746979950907144097381080552475961253243362816977248950233692754449615544066384941565774686888353084598999476358280639735639737709013141987753682049694018053782157204433608598325486014955134043916697201338287333315663612610491948882690013335962405709802429413778467844577051734757302228921374946531105041999440487000771061093856014447875067933344304075112400094173178360495639805028260218055938176968318738120062083 true .nil (.node 9129437463151237708164451086624415989163480475051096597273158218426235310266707909166733634980782472936336370985973858867444028676761004794773102897028610516535080491673599191983884386703534589089787697290402841965389104769797377781119016611244466986008196167 true .nil (.node 38640436590799779467399740319136081575627953942953261304105555763062780334808567973034247588632814058910245480130520656448180273229538403111698775746326075153514050572371651783453085929871625758291409913963238268961292691995578421513904487678868131475737698413728472811851249770398181364732692476549098087846362049813647428031022278431143592132563804111801597141111706020024172257001441278965879962829605350346344072758388 true .nil (.node 915709072057392230666642564640423688632536553903111933268489569611667021999176078656778484848308391464471913330907754437198510600049433373576276325537744900845227773287440217379580543674280767179973028031555959396375444589511523285603534717054852451793965608118087246624782776684868993274054441962190619793231481005783010771516396382475607807932785199062109633407612278246662955393028762147813926917087913578610833806166543710946720916400603411579 true .nil .nil)))))))))))))))) (.node 13232107711282180 true .nil (.node 285891034850496343271432887208792219989003 true .nil (.node 11371942790112427896212004614364973854621582324078902534190591611282451581399595185643509238191670324984883778836689532037892403559414484308579792899591373867 false (.node 33557506 true .nil (.node 78056692248036529049978799876988788506321932 false (.node 8782490740516286402996147962971958360422066822163675944764817377640692391354285340180781701659256533318067019260592326572213486957146052418962221321651205351937507593713356368937712691 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346900997806783175528533260291786410157684320196871896398192233880680924185 false (.node 33557506 true .nil (.node 2667649323338787602348444070143491344371493677026051207574178519637154331265270029105266862078353467152343505737727327622671333950052861824039 true .nil .nil)) (.node 11265 true (.node 12858643671374503870493911666562598239077238150878158607492113 true .nil .nil) .nil)) .nil)) .nil) (.node 9881307118595 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 6340566450856086820078947904781585432266178654275044810956138549988816850006721216868924925029413456622064657905426427900321355483455609448055863288089951043306748236154268632688565871554206413035458548091160865595002773062233935845552252640350806862214331185737253260363 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) (.node 2364510060195292779760070383037051736973335497115541042916513436293671400508861689276566668089008518102286195033814048 true .nil (.node 51833441337474010176493390849300234424333412832431515330411338078812632788722279545624695440164323215288830918338389040477398718485029023921191 true .nil (.node 4136860013357550254480690027884852652621003486727788892657716735764340171308859955085523912793548699349597845585206382772131729211872684949920245873884526675628254602591279 false (.node 1025 false (.node 685903413414074431479784703382858666879422488261057928947931373952760135538868870981199596428784013424305770091410605862605317129565274472274543475555602101250220051769734552143655908920645728041533285716297881335758318534325247874341518186932925638459929948927297714931467681068192028441394994237918384724111440436288546306916800294020153676236320670355409444832913128050347112 true .nil (.node 15892198474810234949044189553367022013751550937735914305953521370081526896051079671586301874617524340134791369148053971943483466039568214196409151234872984737775445407969077826737202056076224398290598137175876657234289287899487841811164294271182421981636373429374222680286168650379823673415591378998755173331531755126703729573098846870092698994416863200313404145777486492230708222886885062202744744457327 true .nil .nil)) (.node 899387243973559836415249362184006602744911795283849235477953043813630996 false (.node 33557506 true .nil (.node 206212958211 false (.node 48250190738805577040822454168215310698219551166497069127902135364300289261952789278575640 true .nil (.node 1130535603878975583618957053389475850079512908509516381457120273973052610354438762131997767875158706462227366425631 true .nil .nil)) (.node 10926691628395674019219226911307740546545638101098705746223835216433784140862546039215173067072935801455998999501731133942461783859416512527498280 false (.node 4421391632131009256540409416869714370199800009439694601778600633578154391164601393868181666257989893613676973085913292367859514065128885983744816152447132295791673765295116351982067719965105579117597195477007696158923976059577474370756682243701693627899800037908605731915 true (.node 1025 false (.node 33557506 true .nil (.node 29204475782435784830091337308024512639662552957924395407805356136613358368432547892248335879194 true .nil .nil)) .nil) (.node 13936922627075 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil))) .nil)) (.node 26303930950692170399500165310283347235467154480718664971779370012532538721415341591645927288643616042111905935143369678215301915127499496032914653889380212661239183008671356379505696093146314861472066954995059770 true .nil (.node 597819618023326158598870483023477193252792499503897377502161832712860443336299868062270240003442940056183392902948175994630454904156949577302673434452348749437707225801861945595915218521638049402721498992395384125203462878410491027272769 true .nil (.node 2838138360612898915448620937787658739384225935656612633537078528967150060791791737906803888570464775785248102909190681192568933898399724941416997531539755881015739480834973490450874357392517423335860544631114883315454786025875080086545597493610720499178443847 false (.node 1025 false (.node 33649430827360063238367745527282762942844474118777192481938115712590483069780758539054258351420506564477537398712372083525463198045099457395247994554183110540126876449196229032388061483631771734319225072189004723995995757875833344513685866090396141091548138886112445179214124764682186358693248505285979813540353102764279914927151936145497816585959000015258687505860680264067732328189462855454727692109778571467954149939831805110750384938151074160934821488345111711174764836546950207664087828594307014061107017451397736929887822337178973102888551088186611313198242704106893585913113050645704144315705819436451532923589896860107358777618817104515374007476 true .nil (.node 775834646974433128215998796208331029584646504099745440037719274660788302949352283050762731779332832057002294148086743004345916666951572717548151099716697321294079736948047084878487056225177715235669228378293218835800011882070341741151586996394636380694565359312765467703978814120061628250933555939499188775353615016249048353019919877135440127131645144711303965666437184494373838521346877740115281927397661731088506285596318411744213442000501787931188830513539337501788486083341448598564532943858530759549750024048265961686727675094556259303603802743815348296619431491972508219800361894233238463922950669998969452012193483650163158557972754610449998425007717941197232565307585723 true .nil .nil)) (.node 53543354562384315525535070892030902547076122007370463766967747602 false (.node 33557506 true .nil (.node 91169029936557414230271333295524062802687700243146897944803803815279391072009215819306047982688091110644745021130008872184155131204472455893012376369073655884000799568867309311507131950400949175321613145336395900994170981692678868248220738 false (.node 133600968242687405954761660831498532634113399295207938314155442499726598928031026879156513056213921798828647471227019026035162388120139519591456101038226622097413731088647887628038135690826878826284321141335445859677186266149602624971745663896837539293543149252810377143233146617536367170008563618821323940699571494086985318056645987906367248027128929 true .nil (.node 20054844042243 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil)) (.node 18640530168038650559724272794732567099094839272777594224640192897814351572139564956929731183048354312114825990868009796825937825851202229469293423051493380047490473559017515421153371702466356497134378961382883198919120251818642181475506744287907765384848852059469626889749656026667937321803308999762 true .nil (.node 428554798353582211650177756387895356748747317968146613150053803107923253642088641963264577462435395281773273672242706780054613871667311217853815996087535430672285641380335161632513653353434660586146020229371576477953952763570882507763560280492993373387707555929814949392664034028957842652448284749763997333588044273124652121 true .nil (.node 121072539147813334072115227093530180412974044864548804752925473068652468524446830795743382053717440695120573526220287002973932816661915902798833174850373480765173596490866819851643226914721951701777826850142188417386511815891473237736137369076242503174409981853486689711943485389002480629613943276782999722873163534054942624797479968457821 false (.node 1025 false (.node 356211162507133919817734195845805884458382636665449652228187374295211333035074307413289083125841614342386371505311563881193105750789880558483143874147201534408783039085457449392355655250724929000216532468268092210446479911843933080504166518911433679658802304496920509053975652042240612272265590283954607688836513694972132403548552173949387080250637079021935729767968798449876619156709113646776600140963925583792388661366280856118398511278330258567678333027799391181760071694838796400574204709002340214828515297419405529484787781369803004027658041478027200860070893101742375274240527047894136332060929861988064530922096243512971996324410708423404568373810239347467716045509294835248750562042973917844553508394807482768257106086448964418080459598541527373228619761043784940368894943520232038893802444473208512305613413307794629560387226689223866611275868038227475678785681296141111356983818394341115376821498 true .nil (.node 8365487007173259433038846908566423732814134976959887946118847287709744722849313877239249070590806223036557446495134600722064530523722520583352035344418227605920374947841493920238697136632717930324862093270049970674934229292775673529405113492896962073682535673716743192521088378987734823016965976190821060028129710377389175894288166701898306390735210097344129894323250303742668462766396577963726595212189218915718077378217100889467999284303750919174056432352642948315513459771685065966726137241048466020894418628950330316902426021581474869011914604011047843911446575022274871574099636858180658751750246180782203535886477023186331591793687993464551187556136030962296294689408130526488156733699209934355644118174445995017567805687994019053027708251236699465419617990538729001474666183899753921513661361516649434816285821029635751383154499905900622186243823438793264261742203612214299362554475797067605366194642374946528783459082581249 true .nil .nil)) (.node 3187601202849333640226111608907780453582420878568445707280 false (.node 33557506 true .nil (.node 3115773856351551811195733666395052967683552899241863775042392636143078306055406398139954779017454564681289618441303408602097118043378644431337162286023890908413262130678774249476427604375180727047476820800262732119797089606075264336441982950778345721196219654367771531195747587812854872118353487171027239856564400677573104203963606424669 true .nil .nil)) .nil)) (.node 792462308404959369746161995536703213881642255125018542690108681472649772554828716283160707549734484266171524514726180810919561342311739779881850760670148253359520563830547701780952020570156921367446725924926025128074247070912324339978439309819392231301012850440412578276407861899830304580194851122574141817713363450196560791231770844319112704681135959518206985943118920431041640 true .nil (.node 18234586223557119242524490400379800133101559089852619945946028249478475467635269806307852663347315161440818070435945780178221764901240459010101876848024317963320790750921756005960075003393618595727305810883287466706578570623037810685672565475459964904690450670835992658799335442499933327223184179691673342783254848424554118263340544359990734014569890219842331192094048886724506165507626826238116377932911 true .nil (.node 306711992865675086923681244362095879538573196039936924613191698622320121909782831736345752198780683498924062401808805748101050814037353548300966632869711659028406668729030270024313774501590209790073825818939638501335489173380251566834692750372982997458746414326943478017260409285431816664371429843959870328016060645781100416437472200192416890591325947938230835852341883988639544122828387841153472067558358242417 false (.node 1025 false (.node 809000055414177865811626792083151713696211144246131432097791416957582110412952807633220019114203738418378030382597900817156171457321571995171761380472966563149174288226949780413679137557826462586158990067746097037992671184686264232648982057583705721518417063538668289481494015100944835067698150098234296105751816036321366308898767847217852222618917932737039434846546625505510721687806599757442886593800876945686833830060598217344090590186336521635525884873745938333601484041505174766145888108162427745889074055103974852816361620685973997643099162112475632812326132371159339846675373400324835258730113610571381936675416646894517872990345949573512122802495010042313428129259602429378088520254602860798152575731338742609001545511237827758757383900652589120325542302921167751324323247796346456457486208110203580280539639278933649661532706063716660350983964820294298884576622657810146373855183457080935599388821145287694611751617103813551107071745274417626025737157230865777086516914447397730677251186902411072621147170505906115301872663133878129795945041796506899349269057294246169364957440221734245517061639026110959957538043545981203021114 true .nil (.node 18936348202746659835335058187993348957835593859178904368750129202632669527403129572799568971318309949650358531855625677004664033860680578313832796764106119043602048105416172577512964004164591055601636318667493993367060362220108127019338071512504734092130112263822358940192895390209363193927902601785023982132794964095839548666514308288598011536273930435730005856103243130262412738516702264551272684546066008553470539766731755392391450162198307498538975813691633629514929879183832159823184674325915228150698057385677934502742543732647436213981881054457917087469943392908178279957246750408546804374744932769534100117510021736519821011870946218034943676084997450792217587656651478992152731399259379690184979622096030535719488239578830145382138793981212337408959143462547196866619110261478902286759977406435770687802861724201511391156927242957012169235125239701583505660174546317175502724769197349917016222859917525312670026478351949590023992352795162623086412842529139893643391031730804200745346349373168886202727819053835490804607030193552855438994688404997510858871323959871852240943674754408122986942861919709940793464237528737477689375940594344768947379253556545 true .nil .nil)) (.node 3186832897284093690974129010727892013273415610300901624848 true .nil .nil)) (.node 1995298623639515602380964543434759440193453890932698258712767799814410683298693320778335186206757426653590278928919477832271109541581448397581254250742699873183966758337390057335054251647029338765649052165464044883469868659656289168431774929801025768697078458364276617024179435254195073992332226440159478399132575828250123569504732639096271479402197547282648919588175643607870903194432583388635711901615943796759782339894169418009979571501278760662140 true .nil (.node 380382287118883162146673266777241497477772332408814883961235586431596888029544244812102835046466179707677795993213124084070984490996529741004247932990779705798357784076405677291866084146559839847608303564471853506579567190560320212032 true .nil (.node 46959276525138212260927237869886339376264752570028972832837851746979950907144097381080552475961253243362816977248950233692754449615544066384941565774686888353084598999476358280639735639737709013141987753682049694018053782157204433608598325486014955134043916697201338287333315663612610491948882690013335962405709802429413778467844577051734757302228921374946531105041999440487000771061093856014447875067933344304075112400094173178360495639805028260218055938176968318738120062083 true .nil (.node 9129437463151237708164451086624415989163480475051096597273158218426235310266707909166733634980782472936336370985973858867444028676761004794773102897028610516535080491673599191983884386703534589089787697290402841965389104769797377781119016611244466986008196167 true .nil (.node 38640436590799779467399740319136081575627953942953261304105555763062780334808567973034247588632814058910245480130520656448180273229538403111698775746326075153514050572371651783453085929871625758291409913963238268961292691995578421513904487678868131475737698413728472811851249770398181364732692476549098087846362049813647428031022278431143592132563804111801597141111706020024172257001441278965879962829605350346344072758388 true .nil (.node 915709072057392230666642564640423688632536553903111933268489569611667021999176078656778484848308391464471913330907754437198510600049433373576276325537744900845227773287440217379580543674280767179973028031555959396375444589511523285603534717054852451793965608118087246624782776684868993274054441962190619793231481005783010771516396382475607807932785199062109633407612278246662955393028762147813926917087913578610833806166543710946720916400603411579 true .nil .nil)))))))))))))))))))))) (.node 25175042 false (.node 19811877512724464394605431816 true .nil (.node 15361 true (.node 4836884158379996202677255 true .nil (.node 1478207631045636 true .nil .nil)) .nil)) .nil))
def atlas32Trie_9 : WordTrie := (.node 6145 false (.node 43539044435175868221883399 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) (.node 19457 false (.node 19811877512724464394605431816 true .nil (.node 23553 true (.node 4836884158379996202677255 true .nil (.node 2041329433502724 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 25601 false (.node 19811877512724464394605431816 true .nil (.node 31745 true (.node 4836884158379996202677255 true .nil (.node 2745223084053508 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 33793 false (.node 19811877512724464394605431816 true .nil (.node 41985 true (.node 4836884158379996202677255 true .nil (.node 3589854222959620 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 44033 false (.node 19811877512724464394605431816 true .nil (.node 54273 true (.node 4836884158379996202677255 true .nil (.node 4434485361865732 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 56321 false (.node 19811877512724464394605431816 true .nil (.node 66561 true (.node 4836884158379996202677255 true .nil (.node 5279116500769796 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 68609 false (.node 19811877512724464394605431816 true .nil (.node 78849 true (.node 4836884158379996202677255 true .nil (.node 6123747631289348 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) .nil))))))) (.node 66919930954808779862464333442705643127661580 false (.node 2411923049403436530694 false (.node 62279763117802864403652354365918333513086988933624146952185663993601708716772973591 false (.node 110929217250330412664987408855247397482739012022163552873572356300544218380949385591249602399714373339249180701266514462268995316537724538802388818821983275 false (.node 813977245755686529471260161598999115810242791077248735562362369875575107750814606849382837254635317911756005293101391653464554463840708658850831029120711204401049359403656205928517945575368134953530841404944323564532784161565443136 false (.node 33557506 true .nil (.node 319720211447957622988713164296146077722826771469 false (.node 38259749349192323291808011218953773901446130473902743122231900402762018229916842592484811562957257413339210863120691583229628723664435935788837224646389875976738139457943335405024110688469883776634392947340627149653570076547330837504572093208699987997562636009241156872651617527509611268081891222252431312217466926122100500072729972284034824335325360728488391214181 false (.node 33557506 true .nil (.node 33670468160340089643965688206804002488209893179340708824575772323968753363194251387455670878913136437074302524447 true .nil .nil)) (.node 5298967554 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 12046667092995 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 22526217161299963791998518503773756246123171467217427732420042747106116169566143497034009187402030298880295138486035083499268655110345342869832456465653847665785618797362728030192060466611402177963657175800973836098113628046791594352778883021672042618424391 true .nil (.node 11265 true (.node 19705814087964809140017237745784380287070511913936938187540267701670203815524876163963815112202661212361708827315232 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 2018063362 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525232015773297922658468370564279602716259615918578230850611916703949697656554523 false (.node 33557506 true .nil (.node 19056809630868293225092480438717967227915 true (.node 4836884158379996202677255 true (.node 19705814087964809139954660000594421139698795560432104541893344916107720014401614665342578118081811939756358194170912 true .nil .nil) (.node 900895658332350222383624483513531741999868212877476851064676061916326932 true .nil .nil)) .nil)) (.node 11265 true (.node 215732242341683068328340742345673641761742415594933093384468132154387 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666158214927833297418899614200615815925081104 true (.node 4836884158379996202677255 true .nil .nil) (.node 1144646908634038598423803875365425629688811126877558611977358910873186344175442671881326984548699522147989867309199521271988461642253492430581417380905 true .nil (.node 574824432303576965034289059474924919413643168123686498796428616375831251918948556668829307308740235615675000011769868727991563263985613041270975927913959700512595451289720969066988594 true .nil .nil))) .nil) (.node 10886817910101494446257792231263256253153971560253440293015498421497978195818030118412441567240127800129994481246085244849798926220017011750 true .nil (.node 4861409175665975498458508519542163349950188706832164115743510404110212501230594011952371364758418617177413312422189534675644049897335703531391799416955380987015622669124655 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 5756972141571 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525300777052570829285951304933917099203229824823280493019043089008221258251246619 false (.node 253944286895722655160247317249569373808463926312811237827754320835810904162581939751960 true .nil (.node 21738949508099 true (.node 17213426691 true .nil .nil) .nil)) (.node 11265 true (.node 1018766710508675825335394799039621374238768314699451234280241502126928688838122722234991641 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258065409786599211307665303969948234989882706639450443006789204033324436577924733678361971266236083517911482223546182945319046686824375344983886267850080122821808156509765926254883468660009168030017075806441475681462797632889160606001663048 true .nil .nil)) (.node 632806381909770754167486994588856914709102220072616596482693911072781476846128195376878059986609255726914458471706059924895412852917873840026024165351809516076951081888461672105026355622683712583777091772090864920566716699266123128900673 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 4244640187395 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143502422538946542602 true (.node 4836884158379996202677255 true (.node 19705814087964809139954660000594421139698795560432104541893344916107720014401614665342578118081811939756358194170912 true .nil .nil) (.node 900895658332350222383624483513531741999868212877476851064676061914844180 true (.node 4836884158379996202677255 true (.node 19705814087964809140017237745784380287070511913936938187540267701670203815524876163963815112202661212361708827315232 true .nil .nil) (.node 17488434099377117895646034561519514235243153390726994970005553104853211616323716721709803464821787 true .nil (.node 107907231603403780 true .nil .nil))) (.node 60183028400913412 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640894994033638042797635176052695594657288599803337178788885 true (.node 4836884158379996202677255 true (.node 2049 false (.node 52669004477949971004621649516596372645260214608513535639250160658 true (.node 4836884158379996202677255 true (.node 12858643671374503870493911666562598239077238150878158607492113 true (.node 4836884158379996202677255 true (.node 766434888325602046875484800045469858115157998581185551 true .nil .nil) .nil) .nil) (.node 81976063932743315565836123844898614937467023456487795448276132375175602700724252295300655258526108721809776480972966945 true .nil .nil)) (.node 48250190738805577040822454168215310698219551166497069127902135364300289261952789278575640 true .nil .nil)) .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil))
def atlas32Trie_10 : WordTrie := (.node 2287041679427103421117680263096245376037174490233691908192059992106543803304690719903429621065336182273867834001675473103488165364727898354727 false (.node 1025 false (.node 46529037983333236866186759306775821092347956772725533634536343003149225841354925741366185285960466499655526077484439877450344101943718950 true .nil (.node 437915710375570360112515950547223034370629945975869112360750933015678524017685 true .nil (.node 9730378162881558338041023403953863592389978591993418170934057858777735835673038853566690499661223965724 true .nil (.node 895203567087313444432424040429840933326192738629005334908170105168482944424074652547511722260533671320538534124664564316153382334509760554423737005097 true (.node 4836884158379996202677255 true (.node 19705814087964809140017237745784380287070511913936938187540267701670203815524876163963815112202661212361708827315232 true .nil .nil) (.node 17488434099377117895646034561519514235243153390726994970005553104853211616323716721709803464821787 true .nil .nil)) (.node 543350336297078322425631675159795799733828337475840027709520568031939588056562205862710626296477004783423512795754491048640533440471889684983337428482005108888180991574124996588303206718175803029020622302238743564651580 true .nil .nil))))) (.node 779344629651992365228308824582722771459589337922399247 false (.node 899387243973559836415249362184006602744911795283849235477953043813630996 false (.node 33557506 true .nil (.node 206212958211 false (.node 48250190738805577040822454168215310698219551166497069127902135364300289261952789278575640 true .nil (.node 1130535603878975583618957053389475850079512908509516381457120273973052610354438762131997767875158706462227366425631 true .nil .nil)) .nil)) (.node 31912410915843 true .nil .nil)) .nil)) (.node 67703388249882910177363975 false (.node 1580883620867 false (.node 19811877512724464394605431816 true .nil (.node 123905 true (.node 4836884158379996202677255 true .nil (.node 9502272186911748 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 269786271641067962645937871834088155309809122923405625201414690647595467357888317617331457820412722250117502011267144081798636156465798149434470160862633230563311898315057937943837437491418231320037463877425618969340101007143162268952185661331117707951213450146184374787529053227730099960211817050995221671574439475518472158501722143528994792804629479916422994104065863368127446789124484945102359552691179387478819869580028982233480917374789519258748 true (.node 4836884158379996202677255 true (.node 19705814087964809139954660000594421139698795560432104541893344916107720014401614665342578118081811939756358194170912 true .nil .nil) (.node 165468399539063024134868233618441 false (.node 157164307483653203355362439958128793447617233374456293989188234436532412932336045507818535318844331819752475778602864242549492805115297381697228560665642 true .nil (.node 19056809630868293225092474526369193526283 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 97207883013688324 true .nil .nil))) (.node 155123411891434855649679655297050935913023701693246586291876868542875356523686373272738184739299249209941590257061388183626304205159677308202673486613317885285913328332688378967976461441811601947073282453296970259703723800235820074146095873971127290878696957908628741107839245662117106146062981220572211486468335407017040949595654598020917772200690586486516705739591376536609896 true (.node 4836884158379996202677255 true (.node 19705814087964809139954660000594421139698795560432104541893344916107720014401614665342578118081811939756358194170912 true .nil .nil) (.node 165468399539063024134868233618441 false (.node 274104037190896762316653909781322314251046087693 false (.node 295507825989745548491465608597247042197764600818212396929395129946425533033009526652393900700459943857181 true .nil (.node 8420449282 true .nil .nil)) (.node 19056809630868293225092474526369192735755 true (.node 4836884158379996202677255 true (.node 19705814087964809140017237745784380287070511913936938187540267701670203815524876163963815112202661212361708827315232 true .nil .nil) (.node 17488434099377117895646034561519514235243153390726994970005553104853211616323716721709803464821787 true .nil .nil)) .nil)) (.node 65391965190618116 true (.node 17213426691 true .nil .nil) .nil))) (.node 5641861537919935118309373419723494697970597432722749414828580543039573618301704597684325282614386466458851064318069664472480127789074300926540160759457654258376738994332396400066466067772787039907894377465698157492177772062854968582921733741412837022311049740551638635012761067748993344033008415826 true (.node 4836884158379996202677255 true (.node 187117892657617687226410894211272219582356885865486 false (.node 21716759204376324727792010207639320703625413130418468357447346091049806992405 true .nil (.node 368612307235798563907685706930303086363667908915441095392484133906 true .nil .nil)) .nil) (.node 165468399539063024134868233618441 false (.node 274104037190896762316653909781322314251045536781 false (.node 295507825989745548491465608597247042197764600818212396929395129946425533033009526652393900700459943857181 true .nil (.node 5735304194 true (.node 17213426691 true .nil .nil) .nil)) (.node 19056809630868293225092474526369192184843 true (.node 4836884158379996202677255 true (.node 19705814087964809140017237745784380287070511913936938187540267701670203815524876163963815112202661212361708827315232 true .nil .nil) (.node 17488434099377117895646034561519514235243153390726994970005553104853211616323716721709803464821787 true .nil (.node 96363217498262532 true .nil .nil))) .nil)) (.node 45823336379421700 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil))) (.node 12166673216836521094367175074062811636919722816720865784890876652023367741187610632334432920945448936010162408297537378096812170651678314820614423890604779413237930731156647391904619264823179892963691987149904954 true (.node 4836884158379996202677255 true (.node 187117892657617687226410894211272219582356885865486 false (.node 316020438976939836397534384852614613244447000476334773083323810834 false (.node 62279763117802864403652354365918333513086988933624146952185663993601708716774179863 false (.node 2889365709583078493502684615161302623431729009086525929468068735721333615875225489228475188826305545649322807349690936607592603825058370833533277293010627968768493824432539337718836367931569486211226295559090218849252718709694770922363900239543209587143605331521336780203577549562759844398973174381174742883323775741536077957547476421351031203209059602704341786723692700775039121633071964621933 true .nil (.node 8051237890 true .nil .nil)) (.node 22666905781251 true (.node 17213426691 true .nil .nil) .nil)) (.node 368612307235798563907685706930303086363667908915441095392484133906 true .nil .nil)) .nil) (.node 165468399539063024134868233618441 false (.node 274104037190896762316653909781322314251045172237 false (.node 295507825989745548491465608597247042197764600818212396929395129946425533033009526652393900700459943857181 true .nil (.node 3838927874 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143502422538948297738 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640894994033638042797635176052695594657288599803337178788885 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092474526369191820299 true (.node 4836884158379996202677255 true (.node 19705814087964809140017237745784380287070511913936938187540267701670203815524876163963815112202661212361708827315232 true .nil .nil) (.node 17488434099377117895646034561519514235243153390726994970005553104853211616323716721709803464821787 true .nil (.node 64547299675192324 true (.node 17213426691 true .nil .nil) .nil))) .nil)) (.node 31886269416735748 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139954660000594421139698795560432104541893344916107720014401614665342578118081811939756358194170912 true .nil .nil) .nil)) .nil) .nil))) (.node 1714324003004590121207336805385947064066099765269523131989845642260208762485917958947734161754026018097974810436189216 true (.node 4836884158379996202677255 true (.node 187117892657617687226410894211272219582356885865486 false (.node 316020438976939836397534384852614613244447000476334773083323464722 false (.node 62279763117802864403652354365918333513086988933624146952185663993601708716773649431 false (.node 110929217250330412664987408855247397482739012022163552873572356300544218380949385591249602399714373339249180701266514462268995316537724538802388818822997035 false (.node 13656272071128236133229697523341313549757458318345874722256634949674416706958690835067175327313863729834199440099505357670771978583619758762610703955060461949856555729376771356603226132794195479632536888912494384416056458959962336588205122 true .nil (.node 32874768882691 true .nil .nil)) (.node 5500349442 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233809443741423622095681339261244508254683274651074613293008131981662666477409169240493086 true .nil .nil)) .nil) .nil)) (.node 15311748498435 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 368612307235798563907685706930303086363667908915441095392484133906 true .nil .nil)) .nil) (.node 15114521053304039468578102822794915342213803918118738606156578189453460784038934 false (.node 295507825989745548491465608597247042197764600818212396929395129946425533033009526652393900700459943857181 true .nil (.node 2672546818 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143502422538947507210 true (.node 4836884158379996202677255 true (.node 19705814087964809139954660000594421139698795560432104541893344916107720014401614665342578118081811939756358194170912 true .nil .nil) (.node 900895658332350222383624483513531741999868212877476851064676061916535828 true .nil .nil)) (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil)))))) .nil))
def atlas32Trie_11 : WordTrie := (.node 67703388249882910177363975 false (.node 1714324003004590121207336805385947064066099765269523131989845642260208762485917958947734161754026018097974810436189216 false (.node 165468399539063024134868233618441 false (.node 2287041679427103421117680263096245376038366764747466118481753481755571693335569827078460016136054939839695188052605309138001894710277782549543 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971004621649516596372645260214608513535639250160658 true .nil (.node 48250190738805577040822454168215310698219551166497069127902135364300289261952789278575640 true .nil .nil)) .nil) (.node 437915710375570360112515950547223034370629945975869112360750933015678524017685 true .nil .nil)) .nil) (.node 19056809630868293225092474526369191578635 true (.node 4836884158379996202677255 true (.node 19705814087964809140017237745784380287070511913936938187540267701670203815524876163963815112202661212361708827315232 true .nil .nil) (.node 17488434099377117895646034561519514235243153390726994970005553104853211616323716721709803464821787 true .nil (.node 44978670863995908 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140017237745784380287070511913936938187540267701670203815524876163963815112202661212361708827315232 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 22313267519575044 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139954660000594421139698795560432104541893344916107720014401614665342578118081811939756358194170912 true .nil .nil) .nil)) .nil) .nil)) (.node 12387648429835268 true (.node 4836884158379996202677255 true (.node 187117892657617687226410894211272219582356885865486 false (.node 316020438976939836397534384852614613244447000476334773083323227154 false (.node 62279763117802864403652354365918333513086988933624146952185663993601708716773303319 false (.node 110929217250330412664987408855247397482739012022163552873572356300544218380949385591249602399714373339249180701266514462268995316537724538802388818822466603 false (.node 813977245755686529471260161598999115810242791077248735562362369875575107750814606849382837254635317911756005293101391653464554463840708658850831029120711204401049359403656205928517945575368134953530841404944323564532784161565443136 false (.node 33557506 true .nil (.node 319720211447957622988713164296146077722827670541 false (.node 641892078937259033408494034750810758759724443324848684354198995147625376439252530212117660311031506391193221920122276761225458696722553212891452506733006569474946741124038253850536990228367949615490963506410327265202270345371103684275106995334492777832515817856416884942360680008414690320643794724233046650235881592406522463428206454683265599395810007219767092891155958887 true .nil (.node 9637178370 true .nil .nil)) .nil)) (.node 22426328878083 true (.node 17213426691 true .nil .nil) .nil)) (.node 3704656898 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525232015773297922658468370564279602716259615918578230850611916703949697656554523 false (.node 33557506 true .nil (.node 19056809630868293225092480438717968528395 true .nil .nil)) (.node 11265 true (.node 215732242341683068328340742345673641761742415594933093384468132154387 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 10568686490627 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208481945219657970256698365618415883493891204325184494842139547868746334437363666881148749787682828335423528284396954106524568211402223499072005353231794289362973698821171 true .nil (.node 11265 true (.node 1018766710508675825335394799039621374238768314699451234280241502126928688838122722234991641 false (.node 4836884158379996219444231 true .nil (.node 632806381909770754167486994588856914709102220072616596482693911072781476846128195376878059986609255726914458471706059924895412852917873840026024165351809516076951081888461672105026355622683712583777091772090864920566716699266123128900673 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685706930303086363667908915441095392484133906 true .nil .nil)) .nil) (.node 165468399539063024134868233618441 false (.node 274104037190896762316653909781322314251044760589 false (.node 295507825989745548491465608597247042197764600818212396929395129946425533033009526652393900700459943857181 true .nil (.node 1841832962 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143502422538946956298 true (.node 4836884158379996202677255 true (.node 19705814087964809139954660000594421139698795560432104541893344916107720014401614665342578118081811939756358194170912 true .nil .nil) (.node 900895658332350222383624483513531741999868212877476851064676061915579412 true (.node 4836884158379996202677255 true (.node 19705814087964809140017237745784380287070511913936938187540267701670203815524876163963815112202661212361708827315232 true .nil .nil) (.node 17488434099377117895646034561519514235243153390726994970005553104853211616323716721709803464821787 true .nil .nil)) (.node 95377814502865924 true .nil .nil))) (.node 11265 true (.node 3619386427930762640894994033638042797635176052695594657288599803337178788885 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971004621649516596372645260214608513535639250160658 true (.node 4836884158379996202677255 true (.node 12858643671374503870493911666562598239077238150878158607492113 true .nil .nil) .nil) (.node 48250190738805577040822454168215310698219551166497069127902135364300289261952789278575640 true .nil (.node 1130535603878975583618957053389475850079512908509516381457120273973052610354438762131997767875158706462227366425631 true .nil (.node 243783638419363407999898203681620116086534191916368306783793696404699193757526157066067575297368416525951093142889735860550764965365910689837333384226659195512675392515758476059640765485102892851864314341017100749883 true .nil .nil)))) .nil) (.node 437915710375570360112515950547223034370629945975869112360750933015678524017685 true .nil (.node 9730378162881558338041023403953863592389978591993418170934057858777735835673038853566690499661223965724 true .nil (.node 895203567087313444432424040429840933326192738629005334908170105168482944424074652547511722260533671320538534124664564316153382334509760554423737005097 true (.node 4836884158379996202677255 true .nil .nil) (.node 543350336297078322425631675159795799733828337475840027709520568031939588056562205862710626296477004783423512795754491048640533440471889684983337428482005108888180991574124996588303206718175803029020622302238743564651580 true .nil (.node 8478552839490455965766701683552034638151496204260998985215117700423331186358143728742254763506878459961116895922176390180025687156257150825132668109689077393984114480227498288748394136742724206650912520146969263667131143422993912792065510466 true .nil .nil)))))) (.node 23101937383241380202147741558662673211049346642386646893023258988757238751745594355967857803016300017658671722053566304015524126788645 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092474526369191408651 true (.node 4836884158379996202677255 true (.node 19705814087964809140017237745784380287070511913936938187540267701670203815524876163963815112202661212361708827315232 true .nil .nil) (.node 17488434099377117895646034561519514235243153390726994970005553104853211616323716721709803464821787 true .nil (.node 31041603901309956 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140017237745784380287070511913936938187540267701670203815524876163963815112202661212361708827315232 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 16681980708371460 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 187117892657617687226410894211272219582356885865486 false (.node 21716759204376324727792010207639320703625413130418468357447349610552511786005 true .nil (.node 368612307235798563907685706930303086363667908915441095392484133906 true .nil .nil)) .nil) .nil)) .nil) .nil))) (.node 383632870055866928080851996504728437624945120421090554947882370425036573266965 false (.node 337549855511431100612422905571246359088617086120684576390954805387900710709297992872444524346402132993924910836058318916642 false (.node 523477240831630611598262069402453801657084633240918871448327146627944254359858354340838295320228131611231983855998058710826247153112056995568407852748108229156584000212750210097 false (.node 42013000320594631385748115109922844606630076672584330926816041989773604728440675489333572311692487432323995109604727425330319602249220239830860900026692905371203844518690098234236436103458401976054555083833 false (.node 1122730136333913138449014414464296199172280171031566 false (.node 6921256953352866453220191687685744998886934439777686834305272002331833406355807308407661146034790737361352041205756626086627182579377262146901414274697235347076615836471265864216576636729058685311571290320507819772398694513816960623861547641352723314059915071718027873258388459420067318043173004170001493150872013014764094554 false (.node 33557506 true .nil (.node 1037720416986078872551991265044932421336928207768807089154238638802620504999313834307481236838343581191943636108054852140493985128749636379063891675762754574723605652349010551796321255458384685403942355440524246000857524055583033282732902183058882757552696569712066440882520923820780154657596992642522759578440954530905793968595111538464856806127569196604951989758090526068644899418418511118772647954329942248365340735998506166408094453280019506147182158655346508276658532205975685482041770280323980217432062858846089835805881209312590991983253913648002277504227903687164282543584449503809078020664158207789234792363175914630377476302135106876565201314357840464025914554841202601990435930293175389470935326125484542831627464 true .nil .nil)) (.node 1510401 true (.node 17213426691 true .nil .nil) .nil)) (.node 78056692248036529049978775660008208841503756 false (.node 412632622410955051793207752533742454999162458203038051401228380634528991213633039157553426595199819333173271491108175334016555504470911813346998813883198498632364727014570401230709668991864978506156536280234348865933182896634231772181586962894921067892814939760130899273593935832274196954198954763756414861522172380248 false (.node 33557506 true .nil (.node 3686723520197002104310937174051802931760335751820914712887992830312883913987725159371255887344686574607321589198444840961933213665523241712234365492672957340761801450927939264343245189616913147528390627993944811658006147008905207066683287926704974797403624995430200127901078056123802186554899242194232125985795720399558165656361659298838645864270582236513057442575757020601697017778534600739113911490702625311597479383159390167656900071294630447420499524110791532759234292132591615220210492888790579160657028022260855364667793531425102616997633896379154804127433903042496094170094755561692677610636326250124206993804541782987599369144280536806623088179463634697696911007686947621665004367517942933477037968580 true .nil .nil)) (.node 25382214562819 true .nil .nil)) .nil)) (.node 3436139522 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346900997806783175528533260291786410157684320196871896398192233880680924185 false (.node 33557506 true .nil (.node 2667649323338787602348444070143491344371493677026051207574178519637154331265270029105266862078353467152343505737727327622671333950052861799463 true .nil .nil)) (.node 11265 true (.node 12858643671374503870493911666562598239077238150878158607492113 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 9778194338819 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 6340566450856086820078947904781585432266178654275044810956138549988816850006721216868924925029413456622064657905426427900321355483455609448055863288089951043306748236154268632688565871553963579423930331957295932856649833198903634990670735200194330310996968150086602198091 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 5585089549315 true .nil .nil)) .nil))) .nil)
def atlas32Trie_12 : WordTrie := (.node 67703388249882910177363975 false (.node 107983053164417263143173709417946477295063217340636573345752400883252573096232971531731338265 false (.node 33557506 true .nil (.node 14337 false (.node 139575754321584322176906013588495221080225041822929252144984801021253660489836131372486902029761327296079242384754347752409419411015007270 true (.node 4836884158379996202677255 true (.node 19705814087964809139954660000594421139698795560432104541893344916107720014401614665342578118081811939756358194170912 true .nil .nil) (.node 900895658332350222383624483513531741999868212877476851064676061916236820 true .nil (.node 104106357084984324 true .nil .nil))) (.node 11265 true (.node 215732242341683068328340742345673641761742415594933093384468132154387 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666158214927833297418899614200615815925081104 true (.node 4836884158379996202677255 true (.node 766434888325602046875484800045469858115157998581185551 true .nil .nil) .nil) (.node 574824432303576965034289059474924919413643168123686498796428616375831251918948556668829307308740235615675000011769868727991563263985613041270975927913959700512595451289720969066988594 true .nil (.node 13406696126814123799712812797608066412295306587896503383994636130081752877176869433125551784197441946860813150687526242306718412651688153630204134929270385206951234440225662403266321672041567407302269519017017 true .nil .nil))) .nil) (.node 4861409175665975498458508519542163349950188706832164115743510404110212501230594011952371364758418617177413312422189534675644049897335703531391799416955380987015622669124655 true .nil (.node 111553101126454320990886027862895112465316620217607095269527135373561122825316356227939245123416579137761973702732444732961255804638897817195704046068304005989863543662167946238169266831911660041270 true .nil .nil))) (.node 81976063932743315565836123844898614937466914901404135464342922777377157055810639854690031220497321730324769062413929505 true .nil .nil)) .nil) .nil)) .nil)) (.node 4136860013357550254480690027884852652621003486727788892657716735764340171308859955085523912793548699349597845585206382772131729211872684949920245873884526675628254602589231 false (.node 2807660825047156039766892052818818174268879739199844842703547728874787157980012363214371838216096852758790072000054678509008074746573640537296792430731450483537946872363407589213952328802371533634311078745415365583932 false (.node 263535477646053389104629124216420314919936657514553940402185954664835595557963931195031503811954849577765284364575939915648669842787318586334277162101693886267642603236145755766753418443507288641786408154786091813977001670573799274608891144019466258758294584618057 false (.node 21298465871805527984442708109037134950753779493777685670778623190174863581347980833160493020866034349613286458209246936471130229553367958469859254626235733633084996283620827491400337799562241368937744642204547907119169509880217637972882135209548019245727704654507242867600046281048013831930961 false (.node 1122730136333913138449014414464296199172281161436174 false (.node 3534897240512282309183165668763216678304404084599099322209624074090953586654126151381086511506494040160298275064544796715154924691656866664512671776523122037674393303886087638020530020010449560205438540875600428441806897777886443613991329160827613058101301387860543246070119263506817409085482170718524003027516248376904860537473293559305042630322749665278303276996421724698721537667167998330080801634492992195698 true .nil (.node 2169857 true .nil .nil)) (.node 29972592967414005477402950790407952059808534173506365774566864872906116916955102394785448095620177375281600153525168952346309346591785843625673641303297400403838942850731903589893587827166964232826959964542914457481855840351207893521364928229972559716048092136400714498371084104036906884334775552595224845733200151362005599139562961339916418698324712580278663593285393225802904291736440976093985978104928659845808806455937899486229907456003313503356 true .nil .nil)) (.node 4929772546 true (.node 1025 false (.node 33557506 true .nil (.node 29204475782435784830091337308024512639662552957924395407805356136613358368432547892248335879194 true .nil .nil)) .nil) .nil)) (.node 13833809847299 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 7922248215555 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1164578131874164266567283754117763024708875789573013766166148698228628227850913445792751805983835911560095150247506826908977316786929061259672324490500206919816171008091191411067751513761427241282852869524234503355172331007172631616 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 12858643671374503870493911666562598239077238150878158607492113 true (.node 4836884158379996202677255 true (.node 766434888325602046875484800045469858115157998581185551 true .nil .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 2838138360612898915448620937787658739384225935656612633537078528967150060791791737906803888570464775785248102909190681192568933898399724941416997531539755881015739480834973490450874357392517423335860544631114883315454786025875080086545597493610720499178441799 false (.node 1394640082057742225058579256323989751801485726067515399131138363018339438980482018823408921241679225369936635293914841281918824569110210312401134428032156126745935798098287061788569794461580841875840870685689448450986448636596496198888837046502691033508499208881176909309547287785035798252321527993121876 false (.node 133600968242687405954761660831498532634113399295207938314155442499726598928031026879156513056213921798828647471227019026035162388120139519591456101038226622097413731088647887628038135690826878826284321141335445859677186266149602624971745663896837539293543149252810377143233146617536367170008563618821323940699571494086985318056645987906367110546222177 true .nil (.node 19951731262467 true (.node 17213426691 true .nil .nil) .nil)) (.node 11324852454403 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 579171765595722680032700970191689272336265417015243213072603041559270378387989874833737288061095193153458630780900656015700651741401594113466548725646613256377443118104724580779526530928506201344348864522845531146215600440937343974073534467564015583459244876584537531355588042093857374240372219090748060676484502080600 true .nil (.node 11265 true (.node 766434888325602046875484800045469858115157998581185551 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 841143958745828624107494244593903741911725779431172559679280857605963463461246946615998403781756783844149863002595657022024786622056945685712370803019461830518116634260279197595175732908179511516141130922426983094190516000547849971758670897919749410493519184830798571951179 false (.node 523477240831630611598262069402453801657084633240918871448327146627944254359858354340838295320228131611231983855998058710826247153112056995568407852748108229156584000212750545969 false (.node 64384735649708431630411558987449834780763414592076609348518771387566613314684595603072457973179215018680888205840042588800478564433464087570556872250308500201547434368066122679035092465314266027311297739088774091850911425715459645945112977083587513988739075144 true .nil (.node 5181498370 true (.node 17213426691 true .nil .nil) .nil)) (.node 14486854652931 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 121072539147813334072115227093530180412974044864548804752925473068652468524446830795743382053717440695120573526220287002973932816661915902798833174850373480765173596490866819851643226914721951701777826850142188417386511815891473237736137369076242503174409981853486689711943485389002480629613943276782999722873163534054942624797479968455773 false (.node 2837521383441237858523259819344572009752870444338366172022330965891725357383395377363379273410890722340281509411621824313854715926914072625832581701410802890197703840572221248747187216934779752290273948966297180659017935878080970997450419901264405693563717784144888709313801401245357689650043814866047678749498965049787063593766939045662691442150056943944602113896395340845189121620579424056429 true .nil (.node 16102349720579 true (.node 17213426691 true .nil .nil) .nil)) (.node 82979077363968845857040649597978586637555196351440984202229207465483686124739419672085332372698533099413812595769962129319039273276401392311904854268589148141451567913250549705334881923449311682386979372939399508272450529391785916066880072409324658578500798981856000816819784187296414314856240368789157160510116472314830003741977939077494054001877211459279644113043965312627153818454563883778432439236140561616819046332705865035907045843715948327145953903455359 false (.node 4421391632131009256540409416869714370199800009439694601778600633578154391164601393868181666257989893613676973085913292367859514065128885983744816152447132295791673765295116351982067719965105579117597195477007696158923976059577474370756682243701693627899800046363559949387 true .nil (.node 20604776068099 true (.node 17213426691 true .nil .nil) .nil)) (.node 21077087658384957108786691079420578954152439159899612817863612732184850867924005196318014403876530027270491187251712510926573237592393779397475328853802403271630556434871854328775628581226378416674337717087138636180774053181284068028924217616964060416789871339063809435594054102344070108981489593225056419123676368582119466615854782859769527236604080762734401089352842827875726040638350924770531287152202419437461630344308 true .nil (.node 2000443006641533841930335817878814041346313945699501217278733613294642111884076846069841795961795877504489329939750603397209392629567649612675140125051298293127324752873610512674016717137747830368776014221391393138257750970491773621279508868913893267706208309125358363478786415439969167718890042008180683575330221096179429326259748716088496394207046763461434986150885854284407427183907274774761182391953259977768032494536136845388194420544109593348060582363700473162011765769813024995484559767245911589317617247269734117103233002301550076251817171482818633197186103461947321564861088507310953048396469684019349790850905911295002056185931580810418 true .nil (.node 789235375980882405849800155466010428799768378132435510953384351206739786634482750894891016744042189838894982843308381637155853631675327383612140828152054658583820914471305637766954297563851011428599840049168389408876840127745409056735759971285580947576402088987742412007974534545912809278913846460855158354026299911550659568211391975780039350848509329224128244590330070567717140713904452528184121269662293650379014148564468864017775366689333154796744747172705451955824552968355579013 false (.node 4598702638423708215087163041645757231809544033940685839 true .nil (.node 19056809630868293225092474526368907899915 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 13593424795303023205867397984224850341274149963326969521546985898677813668258024113418667921711398774175005342547605121603970263167584280479442801814923008378750782976126170738073478563974613601853601855699785039294586717628633907480976046987754823954429297184416341589782179631648803386965893552921762258584198112685674574198432163923671750453904592859406662963567009635057747035693810254154752777439359690474641364807767909494177381238997443658626034913940198211722397470795756704009763662871085509567647151070517548032394172080105500091015071601406718581750933233270239090852069923075082050724 true .nil .nil)))))))))) (.node 1580883610627 false (.node 19811877512724464394605431816 true .nil (.node 109569 true (.node 4836884158379996202677255 true .nil (.node 8376166079683588 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 269786271641067962645937871834088155309809122923405625201414690647595467357888317617331457820412722250117502011267144081798636156465798149434470160862633230563311898315057937943837437491418231320037463877425618969340101007143162268952185661331117707951213450146184374787529053227730099960211817050995221671574439475518472158501722143528994792804629479916422994104065863368127446789124484945102359552691179387478819869580028982233480917374789519051900 true (.node 4836884158379996202677255 true (.node 19705814087964809139954660000594421139698795560432104541893344916107720014401614665342578118081811939756358194170912 true .nil .nil) (.node 165468399539063024134868233618441 false (.node 274104037190896762316653909781322314251046448141 false (.node 295507825989745548491465608597247042197764600818212396929395129946425533033009526652393900700459943857181 true .nil (.node 10182583298 true .nil .nil)) (.node 19056809630868293225092474526369193096203 true (.node 4836884158379996202677255 true (.node 19705814087964809140017237745784380287070511913936938187540267701670203815524876163963815112202661212361708827315232 true .nil .nil) (.node 17488434099377117895646034561519514235243153390726994970005553104853211616323716721709803464821787 true .nil .nil)) .nil)) (.node 79610747690122244 true (.node 17213426691 true .nil .nil) .nil))) (.node 155123411891434855649679655297050935913023701693246586291876868542875356523686373272738184739299249209941590257061388183626304205159677308202673486613317885285913328332688378967976461441811601947073282453296970259703723800235820074146095873971127290878696957908628741107839245662117106146062981220572211486468335407017040949595654598020917772200690586486516705739591376536482920 true (.node 4836884158379996202677255 true (.node 19705814087964809139954660000594421139698795560432104541893344916107720014401614665342578118081811939756358194170912 true .nil .nil) (.node 165468399539063024134868233618441 false (.node 274104037190896762316653909781322314251045792781 false (.node 295507825989745548491465608597247042197764600818212396929395129946425533033009526652393900700459943857181 true .nil (.node 6943624194 true (.node 17213426691 true .nil .nil) .nil)) (.node 19056809630868293225092474526369192440843 true (.node 4836884158379996202677255 true (.node 19705814087964809140017237745784380287070511913936938187540267701670203815524876163963815112202661212361708827315232 true .nil .nil) (.node 17488434099377117895646034561519514235243153390726994970005553104853211616323716721709803464821787 true .nil (.node 116635464897516548 true .nil .nil))) .nil)) (.node 54551707204811780 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil))) (.node 5641861537919935118309373419723494697970597432722749414828580543039573618301704597684325282614386466458851064318069664472480127789074300926540160759457654258376738994332396400066466067772787039907894377465698157492177772062854968582921733741412837022311049740551638635012761067748993344033008327762 true (.node 4836884158379996202677255 true (.node 40141452240143265471078210973530413330237923349006086714314237249643927765614266315472650343493020047927471157840930625723136729068630237687500536021651448516151066610701664050357983719933919521212207989817 true .nil .nil) .nil) .nil)))))
def atlas32Trie_13 : WordTrie := (.node 5641861537919935118309373419723494697970597432722749414828580543039573618301704597684325282614386466458851064318069664472480127789074300926540160759457654258376738994332396400066466067772787039907894377465698157492177772062854968582921733741412837022311049740551638635012761067748993344033008327762 false (.node 1809693213965381325129650509451963872927251326110363402901793414041342837781 false (.node 21716759204376324727792010207639320703625413130418468357447327085680421778453 true .nil (.node 368612307235798563907685706930303086363667908915441095392484133906 true .nil .nil)) (.node 165468399539063024134868233618441 false (.node 274104037190896762316653909781322314251045329933 false (.node 295507825989745548491465608597247042197764600818212396929395129946425533033009526652393900700459943857181 true .nil (.node 4686433282 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143502422538948824074 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092474526369191977995 true (.node 4836884158379996202677255 true (.node 19705814087964809140017237745784380287070511913936938187540267701670203815524876163963815112202661212361708827315232 true .nil .nil) (.node 17488434099377117895646034561519514235243153390726994970005553104853211616323716721709803464821787 true .nil (.node 78766082174696452 true (.node 17213426691 true .nil .nil) .nil))) .nil)) (.node 37939906081614852 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil))) (.node 686825737076946895913505799 false (.node 19811877512724464394605431816 true .nil (.node 160769 true (.node 4836884158379996202677255 true .nil (.node 12036234390248452 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 12166673216836521094367175074062811636919722816720865784890876652023367741187610632334432920945448936010162408297537378096812170651678314820614423890604779413237930731156647391904619264823179892963691987149847610 true (.node 4836884158379996202677255 true (.node 187117892657617687226410894211272219582356885865486 false (.node 316020438976939836397534384852614613244447000476334773083323626514 false (.node 62279763117802864403652354365918333513086988933624146952185663993601708716773903383 false (.node 2889365709583078493502684615161302623431729009086525929468068735721333615875225489228475188826305545649322807349690936607592603825058370833533277293000065833906812135262396852482333895580892189028677897033022546475418483724991641721073951633362667590606804353141338527337289687742634770111677618394282708090309046135585878896941960416466717788038379017145097409184694555883676406947868382858349 true .nil (.node 6633157634 true (.node 17213426691 true .nil .nil) .nil)) (.node 18405165415427 true (.node 17213426691 true .nil .nil) .nil)) (.node 368612307235798563907685706930303086363667908915441095392484133906 true .nil .nil)) .nil) (.node 165468399539063024134868233618441 false (.node 274104037190896762316653909781322314251045045261 false (.node 295507825989745548491465608597247042197764600818212396929395129946425533033009526652393900700459943857181 true .nil (.node 3192798210 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143502422538947867658 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640894994033638042797635176052695594657288599803337178788885 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092474526369191693323 true (.node 4836884158379996202677255 true (.node 19705814087964809140017237745784380287070511913936938187540267701670203815524876163963815112202661212361708827315232 true .nil .nil) (.node 17488434099377117895646034561519514235243153390726994970005553104853211616323716721709803464821787 true .nil (.node 53707041689385988 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil))) .nil)) (.node 26255291943883780 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139954660000594421139698795560432104541893344916107720014401614665342578118081811939756358194170912 true .nil .nil) .nil)) .nil) .nil))) (.node 1714324003004590121207336805385947064066099765269523131989845642260208762485917958947734161754026018097974810436156448 true (.node 4836884158379996202677255 true (.node 187117892657617687226410894211272219582356885865486 false (.node 316020438976939836397534384852614613244447000476334773083323343890 false (.node 62279763117802864403652354365918333513086988933624146952185663993601708716773465111 false (.node 110929217250330412664987408855247397482739012022163552873572356300544218380949385591249602399714373339249180701266514462268995316537724538802388818822720555 false (.node 813977245755686529471260161598999115810242791077248735562362369875575107750814606849382837254635317911756005293101391653464554463840708658850831029120711204401049359403656205928517945575368134953530841404944323564532784161565443136 false (.node 33557506 true .nil (.node 378307309121522316082849670062289370907438396733215817295708646805498537037112124049628448519738346943189312320649284742644825844552490055502358505603527891791725818980524496808062971906956014053212877129898152606105903839963943734219818989796292691878941126243123442375877355014518545514891895222810874426686047418054501574793181305081938317789450909103597640520293979010232502076003966331182939416774264264969383054452 true .nil .nil)) (.node 27066311638019 true .nil .nil)) (.node 4459885570 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 430100999613400620627354978744026280792418082124960779164874288343025391878579858716172130718708628720669 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 12596573938691 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208481945219657970256698365618415883493891204325184494842139547868746334437363868547710406901805368911546680812834898201895541139091036476976491436980470859696885855161395 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685706930303086363667908915441095392484133906 true .nil .nil)) .nil) (.node 165468399539063024134868233618441 false (.node 274104037190896762316653909781322314251044842509 false (.node 295507825989745548491465608597247042197764600818212396929395129946425533033009526652393900700459943857181 true .nil (.node 2202657794 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143502422538947212298 true (.node 4836884158379996202677255 true (.node 19705814087964809139954660000594421139698795560432104541893344916107720014401614665342578118081811939756358194170912 true .nil .nil) (.node 900895658332350222383624483513531741999868212877476851064676061916009492 true (.node 4836884158379996202677255 true .nil .nil) (.node 115650061902119940 true .nil .nil))) (.node 11265 true (.node 3619386427930762640894994033638042797635176052695594657288599803337178788885 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971004621649516596372645260214608513535639250160658 true (.node 4836884158379996202677255 true .nil .nil) (.node 48250190738805577040822454168215310698219551166497069127902135364300289261952789278575640 true .nil (.node 1130535603878975583618957053389475850079512908509516381457120273973052610354438762131997767875158706462227366425631 true .nil (.node 243783638419363407999898203681620116086534191916368306783793696404699193757526157066067575297368416525951093142889735860550764965365910689837333384226659195512675392515758476059640765485102892851864314341017100749883 true .nil .nil)))) .nil) (.node 437915710375570360112515950547223034370629945975869112360750933015678524017685 true .nil (.node 9730378162881558338041023403953863592389978591993418170934057858777735835673038853566690499661223965724 true .nil (.node 895203567087313444432424040429840933326192738629005334908170105168482944424074652547511722260533671320538534124664564316153382334509760554423737005097 true .nil .nil)))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092474526369191490571 true (.node 4836884158379996202677255 true (.node 19705814087964809140017237745784380287070511913936938187540267701670203815524876163963815112202661212361708827315232 true .nil .nil) (.node 17488434099377117895646034561519514235243153390726994970005553104853211616323716721709803464821787 true .nil (.node 37095240566189060 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140017237745784380287070511913936938187540267701670203815524876163963815112202661212361708827315232 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 18934605390740484 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139954660000594421139698795560432104541893344916107720014401614665342578118081811939756358194170912 true .nil .nil) .nil)) .nil) .nil))) .nil))))
def atlas32Trie_14 : WordTrie := (.node 12387648429812740 true (.node 4836884158379996202677255 true (.node 187117892657617687226410894211272219582356885865486 false (.node 316020438976939836397534384852614613244447000476334773083323147282 false (.node 62279763117802864403652354365918333513086988933624146952185663993601708716773182487 false (.node 110929217250330412664987408855247397482739012022163552873572356300544218380949385591249602399714373339249180701266514462268995316537724538802388818822282283 false (.node 813977245755686529471260161598999115810242791077248735562362369875575107750814606849382837254635317911756005293101391653464554463840708658850831029120711204401049359403656205928517945575368134953530841404944323564532784161565443136 false (.node 33557506 true .nil (.node 319720211447957622988713164296146077722827324429 false (.node 641892078937259033408494034750810758759724443324848684354198995147625376439252530212117660311031506391193221920122276761225458696722553212891452506733006569474946741124038253850536990228367949615490963506410327265202270345371103684275106995334492777832515817856416884942360680008414690320643794724233046650235881592406522463428206454683265599395810007219767092891155958887 true .nil (.node 7975717890 true .nil .nil)) .nil)) (.node 18164588512259 true (.node 1025 false (.node 33557506 true .nil (.node 430533571248138029951258065409786599211307665303969948234989882706639450443006789204033324436577924733678361971266236083517911482223546182945319046686824375344983886267850080122821808156509765926254883468660009168030017075806441475681462797632889160606001663048 true .nil .nil)) .nil) .nil)) (.node 3041772546 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525232015773297922658468370564279602716259615918578230850611916703949697656554523 false (.node 33557506 true .nil (.node 19056809630868293225092480438717968012299 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068328340742345673641761742415594933093384468132154387 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 8609686313987 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525300777052570829285951304933917099203229824823280493019043089008221258251799579 false (.node 253944286895722655160247317249569373808463926312811237827754320835810904162581939751960 true .nil (.node 32702919844867 true .nil .nil)) (.node 11265 true (.node 1018766710508675825335394799039621374238768314699451234280241502126928688838122722234991641 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258065409786599211307665303969948234989882706639450443006789204033324436577924733678361971266236083517911482223546182945319046686824375344983886267850080122821808156509765926254883468660009168030017075806441475681462797632889160606001663048 true .nil .nil)) (.node 632806381909770754167486994588856914709102220072616596482693911072781476846128195376878059986609255726914458471706059924895412852917873840026024165351809516076951081888461672105026355622683712583777091772090864920566716699266123128900673 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685706930303086363667908915441095392484133906 true .nil .nil)) .nil) (.node 165468399539063024134868233618441 false (.node 274104037190896762316653909781322314251044703245 false (.node 295507825989745548491465608597247042197764600818212396929395129946425533033009526652393900700459943857181 true .nil (.node 1506200578 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143502422538946749450 true (.node 4836884158379996202677255 true (.node 19705814087964809139954660000594421139698795560432104541893344916107720014401614665342578118081811939756358194170912 true .nil .nil) (.node 900895658332350222383624483513531741999868212877476851064676061915218964 true (.node 4836884158379996202677255 true (.node 19705814087964809140017237745784380287070511913936938187540267701670203815524876163963815112202661212361708827315232 true .nil .nil) (.node 17488434099377117895646034561519514235243153390726994970005553104853211616323716721709803464821787 true .nil .nil)) (.node 77780679179299844 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640894994033638042797635176052695594657288599803337178788885 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971004621649516596372645260214608513535639250160658 true (.node 4836884158379996202677255 true (.node 12858643671374503870493911666562598239077238150878158607492113 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) (.node 48250190738805577040822454168215310698219551166497069127902135364300289261952789278575640 true .nil (.node 1130535603878975583618957053389475850079512908509516381457120273973052610354438762131997767875158706462227366425631 true .nil (.node 243783638419363407999898203681620116086534191916368306783793696404699193757526157066067575297368416525951093142889735860550764965365910689837333384226659195512675392515758476059640765485102892851864314341017100749883 true .nil .nil)))) .nil) (.node 437915710375570360112515950547223034370629945975869112360750933015678524017685 true .nil (.node 9730378162881558338041023403953863592389978591993418170934057858777735835673038853566690499661223965724 true .nil (.node 895203567087313444432424040429840933326192738629005334908170105168482944424074652547511722260533671320538534124664564316153382334509760554423737005097 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 4810989767569533877717695712573384530642278704214853566120999547342929776270858256681984760203391958394832161823 true .nil (.node 384630871305633608879825704893234803903946065024133986983780725785800058666204743765445636321995182233970191245550195013260313135093528389296654407773342743007149251474842430063542191807132122963381492624410344927354201359086578974775232220237458337477304840188546280260186407105915873181251466598660002809686023356571196436876908702585416815626892244617707570616963247901799 true .nil .nil)) .nil) (.node 3108353862313478002112427979269779054389407982751350722770564037795252122315877433752901663643251546895991825457500848067295736821660393156174601667587452192900482333013218700804533521895411491455654556995240456601022313207725035068865671582557804300306270551199830853458243453657883573400939363767722725043406241898840796499457304520593464537301739030336742886500 true .nil .nil)) (.node 17488434099377117895646034561519514235243153390726994970005553104853211616323716721709803464821787 true .nil .nil)) (.node 543350336297078322425631675159795799733828337475840027709520568031939588056562205862710626296477004783423512795754491048640533440471889684983337428482005108888180991574124996588303206718175803029020622302238743564651580 true .nil (.node 8478552839490455965766701683552034638151496204260998985215117700423331186358143728742254763506878459961116895922176390180025687156257150825132668109689077393984114480227498288748394136742724206650912520146969263667131143422993912792065510466 true .nil .nil)))))) (.node 1376982771351419699320062491814057422342857518337601311708571174247820960461024344750822604187430164340165656990686341800920099 false (.node 33557506 true .nil (.node 102554495813888827539790067620187905515914125444329561900291659923100712402824135082956035929099291 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092474526369191351307 true (.node 4836884158379996202677255 true (.node 19705814087964809140017237745784380287070511913936938187540267701670203815524876163963815112202661212361708827315232 true .nil .nil) (.node 17488434099377117895646034561519514235243153390726994970005553104853211616323716721709803464821787 true .nil (.node 25410626428457988 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140017237745784380287070511913936938187540267701670203815524876163963815112202661212361708827315232 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 14570368425843716 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 187117892657617687226410894211272219582356885865486 false (.node 316020438976939836397534384852614613244447000476334773083324097554 false (.node 1044881038256212101518786738105554919709099240129021976232560556924078485110410051658271769 true .nil (.node 28131765609475 true .nil .nil)) (.node 368612307235798563907685706930303086363667908915441095392484133906 true .nil .nil)) .nil) .nil)) .nil) .nil))) (.node 253602798574564664295225022075352586909832356258152942231505954966837930498315336992434121980592765542491768487241608480528860861206987833856116457981325177161470837284334976520456812940271891650053175 false (.node 523477240831630611598262069402453801657084633240918871448327146627944254359858354340838295320228131611231983855998058710826247153112056995568407852748108229156584000212750095409 false (.node 42013000320594631385748115109922844606630076672584330926816041989773604728440675489333572311692487432323995109604727425330319602249220239830860900026692905371203844518690098234236436103458401976054555083833 false (.node 1122730136333913138449014414464296199172280170789902 false (.node 6921256953352866453220191687685744998886934439777686834305272002331833406355807308407661146034790737361352041205756626086627182579377262146901414274697235347076615836471265864216576636729058685311571290320507819772398694513816960623861547641352723314059915071718027873258388459420067318043173004170001493150872013014764094554 false (.node 33557506 true .nil (.node 44755728909908680782721953428716505278650933662100298736532829046512779840972988576625348882730745042763771901959090724628323466688170035313230212137 false (.node 12745244783795117130153509621608961285329462875201165561027870420270080132706561179047668379155629933299706076540576061656546776764599438730729109297748881879766482097247797564842847028591306130486154823082580820008698010739617382093749193276643562913223363299477073899286202148676436092477018861539135776786089100396370690211574373458614219400903530900915304132653113135568524759080033974738013614936291182446361703862852111590399463175894463942109056180287942399443592617683749061632716999082485763062935387948599275356513973175900061005091450723881686314566287526731975839 true .nil (.node 9032991746 true .nil .nil)) .nil)) (.node 1233921 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143502422538948480010 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 78056692248036529049978775660008208841262092 false (.node 412632622410955051793207752533742454999162458203038051401228380634528991213633039157553426595199819333173271491108175334016555504470911813346998813883198498632364727014570401230709668991864978506156536280234348865933182896634231772181586962894921067892814939760130899273593935832274196954198954763756414861522172380248 false (.node 33557506 true .nil (.node 44755728909908680782721953428716505278650933662100298736532829046512779840972988576625348882730745042763771901959090724628323466688170035313901302825 false (.node 46084642373115644358715920498944233836525020353019396914287496318407658612504958343592349094015909667280579724211087718236970604351032014682728878878299414616643597253076104255085808982157424104802745275981765747796007178956318334941560752045190088353527703830074592382347266750058312180206303662748050795941867796665387020839815451713232829888678088507924632650421075731193993144629284717668492505699066260434211460647612716859039325647941672581097648333856515548450530849084951039816191101164951131150351003136352347986849775447772674506255124632172662623387 true .nil (.node 9041384450 true .nil .nil)) .nil)) (.node 20742265371651 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 2823603202 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346900997806783175528533260291786410157684320196871896398192233880680924185 false (.node 33557506 true .nil (.node 2667649323338787602348444070143491344371493677026051207574178519637154331265270029105266862078353467152343505737727327622671333950052861326375 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 12858643671374503870493911666562598239077238150878158607492113 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 7991018032131 true .nil .nil)) .nil))
def atlas32Trie_15 : WordTrie := (.node 383632870055866928080851996504728437624945120421090554947882370425036573230101 false (.node 95011837718765366888866902884338847596195528753489888197395388783334401415026562990446367974494891964730576648312356663160283854828209190 false (.node 33557506 true .nil (.node 14337 false (.node 213899221110820790035562993050568860403569375115989351877840075007855517832736200520117125585888886547464675060904029106808255467021056086014161666461296638293682826333672815977730451579534389 false (.node 15089214059789111664463304243223310519677578090424919935048481453918750662200342 true .nil (.node 30812563614723 true .nil .nil)) (.node 11265 true (.node 187117892657617687226410894211272219582356885865486 false (.node 14543559004800516605960812334779873881588892155195022783852295642471019943688408002164705296109653547995563438100154533205580343326988950726251919601633925923386613182514154015675207426003811121496670054684790421866484021032031541928010103636394769691393729393837993814358224255155079395563115906098535564310334373347726629917043428968690401580044201768796715535673608735034472 true .nil (.node 19056809630868293225092474526369191035915 false (.node 4836884158379996219444231 true .nil (.node 445954529001093882945982702127790630305415587910793457156667750357939077677372542139999591081823948267637449574825955780194019678152061949729853254158587664942330039054359204991340902218038064313472973274200359349131811554748013080173968318498970256082499283987223659712659290060827892497175490769098143091520927096220159065 true .nil .nil)) .nil)) .nil) .nil)) .nil)) (.node 4725819182083 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 139575754321584322176906013588495221080225041822929252144984801021253660489836131372486902029761327296079242384754347752409419411014765606 true (.node 4836884158379996202677255 true (.node 19705814087964809139954660000594421139698795560432104541893344916107720014401614665342578118081811939756358194170912 true .nil .nil) (.node 165468399539063024134868233618441 false (.node 157164307483653203355362439958128793447617076022103248142361965841332428046755211337087758461412994431257383120598181563783780737282405602194125421022250 true .nil (.node 19056809630868293225092474526369193251851 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 85101125197487108 true .nil .nil))) (.node 11265 true (.node 215732242341683068328340742345673641761742415594933093384468132154387 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666158214927833297418899614200615815925081104 true (.node 4836884158379996202677255 true (.node 766434888325602046875484800045469858115157998581185551 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) (.node 574824432303576965034289059474924919413643168123686498796428616375831251918948556668829307308740235615675000011769868727991563263985613041270975927913959700512595451289720969066988594 true .nil (.node 13406696126814123799712812797608066412295306587896503383994636130081752877176869433125551784197441946860813150687526242306718412651688153630204134929270385206951234440225662403266321672041567407302269519017017 true .nil .nil))) .nil) (.node 4861409175665975498458508519542163349950188706832164115743510404110212501230594011952371364758418617177413312422189534675644049897335703531391799416955380987015622669124655 true .nil (.node 111553101126454320990886027862895112465316620217607095269527135373561122825316356227939245123416579137761973702732444732961255804638897817195704046068304005989863543662167946238169266831911660041270 true .nil (.node 10243034112066337636150006836423651794012386068711877755011910474675344864109580994576993001065333810009625212980692193639718690061770128246390443760256506530843947964376101699789362779648580249109185588115578647697522598965503215510243464760387 true .nil .nil)))) (.node 81976063932743315565836123844898614937466223767371500233301488338060386449860640649469058178380711217870221830921391137 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 4136860013357550254480690027884852652621003486727788892657716735764340171308859955085523912793548699349597845585206382772131729211872684949920245873884526675628254602527791 false (.node 2807660825047156039766892052818818174268879739199844842703547728874787157980012363214371838216096852758790072000054678509008074746573640537296792430731450483537946872363407589213952328802371533634311078745415365467196 false (.node 263535477646053389104629124216420314919936657514553940402185954664835595557963931195031503811954849577765284364575939915648669842787318586334277162101693886267642603236145755766753418443507288641786408154786091813977001670573799274608891144019466258758294584460361 false (.node 21298465871805527984442708109037134950753779493777685670778623190174863581347980833160493020866034349613286458209246936471130229553367958469859254626235733633084996283620827491400337799562241368937744642204547907119169509880217637972882135209548019245727704654507242867600046281048013831930961 false (.node 1122730136333913138449014414464296199172281161106446 false (.node 3534897240512282309183165668763216678304404084599099322209624074090953586654126151381086511506494040160298275064544796715154924691656866664512671776523122037674393303886087638020530020010449560205438540875600428441806897777886443613991329160827613058101301387860543246070119263506817409085482170718524003027516248376904860537473293559305042630322749665278303276996421724698721537667167998330080801634492992195698 true .nil (.node 1782785 true (.node 17213426691 true .nil .nil) .nil)) (.node 78056692248036529049978775660008209831578636 false (.node 210742824052997006198248661772505313108850188957158787313264020816350406056828117404878536218971077013913628128190772274156873337216641808475666327921336353908862942423591650251232870938441510310031322469240530122756116557871817699118576140875896939812937124507671845738254839338944995859824363147413224838997274052884766809867845699100729453092923921334947949253668212684663338449012543384084528893004912 true .nil (.node 29953377168387 true .nil .nil)) .nil)) (.node 3989984258 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346899918987667322828702066329533318685646654668948055025352872403151096857 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 11393622270979 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 187951983690921276983090758205907267812353116198871710321917013306481712129579968356211976772186541473025813553085516487827868026900737062600187437551282369479103357302060435249145486801881544747241285208474291024812627135258448950027661819936619265224609452976438566665671322002593731488172436354850642215744834537341779522905530058580249356730895457 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 6513096172547 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1164578131874164266567283754117763024708875789573013766166148698228628227850913445792751805983835911560095150247506826908977316786929061259672324490500206919816171008091191411067751513761427241282852869524234503355172331007172301888 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 12858643671374503870493911666562598239077238150878158607492113 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 187117892657617696311286470315266305788437489384462 true (.node 4836884158379996202677255 true .nil .nil) (.node 407653871504787198089105346692510833252697355684925652532115199637151585410765875759989159826671897761083629155268409344754248770941629140850403570264719487676272883970679071348263056663661165553176292444738906061607975342778178732704901196630840856532682904892510430282 true .nil .nil)) .nil) (.node 3438695697413641359911608496059303082528057075857093777457816233187618667268005355709537471366129282816084137232549070959789662434166098853450817720158720709786057616739742685790951238462784724706543911854586094572336682268431682062395144131158670764245640263 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 2838138360612898915448620937787658739384225935656612633537078528967150060791791737906803888570464775785248102909190681192568933898399724941416997531539755881015739480834973490450874357392517423335860544631114883315454786025875080086545597493610720499178349639 false (.node 1394640082057742225058579256323989751801485726067515399131138363018339438980482018823408921241679225369936635293914841281918824569110210312401134428032156126745935798098287061788569794461580841875840870685689448450986448636596496198888837046502691033508499208881176909309547287785035798252321527992962132 false (.node 7963238253753626701519588281601579942352378326368805069575038105233108933450640850016862932217950928141394106818855942847440385110386581396547323527230419045532568162003033615829833489109687735216875144322839132528137342104292072354063133233597131925436446026135109492733070052715323398709807611633618112844203203564106542948284506076953580639 false (.node 648389262843596588691796899606595471534184737196052650616174537225731444991897946396147869462596753485884919609538815761286553638012142821341434120776868326440313837640568576530480714171496803081409670923429721698256279644375279535512233287883365496743014265596368815977652729156344273559228986595114731699206849082622975425422152314675631186969564315994643106455185523815 false (.node 1122730136333913138449014414464296199172282654938126 false (.node 6492945005346172095820261235585288787205626753849391538749139228887293621896424184102940765333833380439745451923778657713033963911751916459200116750186054368891367806455726916746194305416138588134163505661132095840310904027096533304780115071708666712406568811784771005975601149292157252598249770481795676834154284032115654379619544693687831770185335370713804871762628170479941122792801368058773825085372398273563020096972207902102317861590999729260004794190613162008999800795276774534 true .nil (.node 2565121 true .nil .nil)) (.node 52956987908272679933042930036376756128800515024978827706448263492546060385280949525984090160388613597982602419425464652315584983992008542819210437576602877914052207347027418417023604131535940428079441449880367294926576377406947423232971971299093407757961887907566573802163409992607519507444661200646076585409270684511774568445817722228505515097446303543333124693031351842356987028140327710200639918747799812532672904195858760984014921152331913535184640585125868464702595583882128317251939049286238372534056594140769029264 true .nil .nil)) (.node 5877969922 true (.node 17213426691 true .nil .nil) .nil)) (.node 16171119537155 true (.node 17213426691 true .nil .nil) .nil)) (.node 9365785170947 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 579171765595722680032700970191689272336265417015243213072603041559270378387989874833737288061095193153458630780900656015700651741401594113466548725646613256377443118104724580779526530928506201344348864522845531146215600440937343974073534467564015583459244876584537531355588042093857374240372219090748060676484501627992 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 766434888325602046875484800045469858115157998581185551 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 841143958745828624107494244593903741911725779431172559679280857605963463461246946615998403781756783844149863002595657022024786622056945685712370803019461830518116634260279197595175732908179511516141130922426983094190516000547849971758670897919749410493519184830798571834443 false (.node 523477240831630611598262069402453801657084633240918871448327146627944254359858354340838295320228131611231983855998058710826247153112056995568407852748108229156584000212750375985 false (.node 936921215175366256595757425929329980583329082467776742829574088501490962730671098733327496639383244017966909535462656477473189653151553467186122321440903763891364132986434890758174769366658671458008724426163449124591882365573250658709919328736853061 false (.node 434623656948183953252493505931386974427920180639990647198833416317065342986996771095357579560376491416389068246267770739341852648526306025925787575580912594418369060024070562774228874494784329736851162504793343441896569427808595124326938320466937190736507189339525870786257161044330618576470466885508828221900589527527314132095380623325064880454311836385241468532628312508782216908102315059935250492137864954737596340267724240941948392872655442168881121353099248252128950280993185660449430353862654990769854411254513633983449158438508381726305653118115527401970469598620647828630426706419941760674409492510771051438384569373161687865742747545537399207408029052365162102326594437374296601615589275103672760926182510839672705913247063486118343848461762271157589028580250960380916157636045487901537221181668731335842661816174289015615285019678565614266381523768270655880410256480010596182514318239009298259586580908520046117906867379757157379643583638569108841048913755674190868875752023281147854971432105896326686815325784116508 true .nil (.node 25657151210499 true .nil .nil)) (.node 4199760898 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 11874818042883 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 121072539147813334072115227093530180412974044864548804752925473068652468524446830795743382053717440695120573526220287002973932816661915902798833174850373480765173596490866819851643226914721951701777826850142188417386511815891473237736137369076242503174409981853486689711943485389002480629613943276782999722873163534054942624797479968324701 false (.node 41291370630515126082511557896862679768715613235521103663229310272315711443420083049035445923959061071804630183201833632685225397681847573051819660779595184288303481888902333575929329045681221065610209901443117715229424879043377164597774679732747691648018630572840465310055899335498655122501714720653365347963684544808159459990084564861356796495238914852155752507626244053902178770026 false (.node 242429325280449918280722228574419651992810003933400364201392839361341771164413756376101679403143420469105671444579706861869657600576222637038888370305423818742999147164715455480649060273690787989792884542947151238854633574976206135335014014009513240390661019281933360147082209037496519108018521135674560463631067440268258774694154228581724844619660229639276959028512682494191311219443276850223311463242031075271339825079413 true .nil (.node 23904309476355 true .nil .nil)) (.node 13421400679427 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 82979077363968845857040649597978586637555196351440984202229207465483686124739419672085332372698533099413812595769962129319039273276401392311904854268589148141451567913250549705334881923449311682386979372939399508272450529391785916066880072409324658578500798981856000816819784187296414314856240368789157160510116472314830003741977939077494054001877211459279644113043965312627153818454563883778432439236140561616819046332705865035907045843715948327145953903295615 false (.node 4421391632131009256540409416869714370199800009439694601778600633578154391164601393868181666257989893613676973085913292367859514065128885983744816152447132295791673765295116351982067719965105579117597195477007696158923976059577474370756682243701693627899800041895451403339 true (.node 17213426691 true .nil .nil) (.node 16652315309059 true (.node 17213426691 true .nil .nil) .nil)) (.node 306711992865675086923681244362095879538573196039936924613191698622320121909782831736345752198780683498924062401808805748101050814037353548300966632869711659028406668729030270024313774501590209790073825818939638501335489173380251566834692750372982997458746414326943478017260409285431816664371429843959870328016060645781100416437472200192416890591325947938230835852341883988639544122828387841153472067558358029425 false (.node 5012257934861299059471567862180089966987805519332065332636703423204863055009140957032992358890552697505012786762439508424874106666140709004880037550986335140687883083211514814260898641588625896182850980406342042448415294658087175225726673955634997250553196034381583776797142980022336792658738431882695022372828804221505239697660062946261221522005576374942379647078874976252154283107392920958687770319053299677620930318636338634742665672386368634840111542811329723521 true .nil (.node 19539322094595 true (.node 17213426691 true .nil .nil) .nil)) (.node 29110277051826907582731449188996543545309598931628006063383270714179410597485211416931150538756568530581561643917675295920480750349345174802512921815669663092228071078332294021296790992168066883005318438829146807813343926252735744074445521530489979598586917696598660600703244787873251592375018546709626150191328213203515469304107663863229338228223012461406105811342216537514576734740800381038005906040100089416490409269116016299641260710546478997975072450407612969313220903420195463629855072464065038210794114962769295628869920653255395536715763904544563166523382874757914710278580438277436086331675610330703054072377649009213230435503 false (.node 133600968242687405954761660831498532634113399295207938314155442499726598928031026879156513056213921798828647471227019026035162388120139519591456101038226622097413731088647887628038135690826878826284321141335445859677186266149602624971745663896837539293543149252810377143233146617536367170008563618821323940699571494086985318056645987906372712794657889 true .nil (.node 24385505248259 true .nil .nil)) (.node 789235375980882405849800155466010428799768378132435510953384351206739786634482750894891016744042189838894982843308381637155853631675327383612140828152054658583820914471305637766954297563851011428599840049168389408876840127745409056735759971285580947576402088987742412007974534545912809278913846460855158354026299911550659568211391975780039350848509329224128244590330070567717140713904452528184121269662293650379014148564468864017775366689333154796744747172705451955824552968355579013 false (.node 4598702638423708215087163041645757231809537984839431183 true .nil (.node 19056809630868293225092474526368907539467 true (.node 4836884158379996202677255 true (.node 194548402498834978734394548705171396597079319567019504857099275785143168112153664672055962969818571098568742312911015866237448455874418904717586014976953345815137525780858569053895983316747693861635486695114071716644292281934123234137626881758806777011981991895196341005161412369775430435037571417820575009994512094631308537826102343781811178486429583316197541782324382446871375175462724869053663427662272053105160011716103530887457299369342048967781206138218602273597280877059499691541182913485562892977842983347783512383140231054293031608535456224099019603483763913034606136927393 true .nil .nil) .nil) .nil)) (.node 13593424795303023205867397984224850341274149963326969521546985898677813668258024113418667921711398774175005342547605121603970263167584280479442801814923008378750782976126170738073478563974613601853601855699785039294586717628633907480976046987754823954429297184416341589782179631648803386965893552921762258584198112685674574198432163923671750453904592859406662963567009635057747035693810254154752777439359690474641364807767909494177381238997443658626034913940198211722397470795756704009763662871085509567647151070517548032394172080105500091015071601406718581750933233270239090852069923075081528484 true (.node 4836884158379996202677255 true .nil .nil) .nil))))))))))

def atlas32Trie : Fin 16 → WordTrie
  | ⟨0, _⟩ => atlas32Trie_0
  | ⟨1, _⟩ => atlas32Trie_1
  | ⟨2, _⟩ => atlas32Trie_2
  | ⟨3, _⟩ => atlas32Trie_3
  | ⟨4, _⟩ => atlas32Trie_4
  | ⟨5, _⟩ => atlas32Trie_5
  | ⟨6, _⟩ => atlas32Trie_6
  | ⟨7, _⟩ => atlas32Trie_7
  | ⟨8, _⟩ => atlas32Trie_8
  | ⟨9, _⟩ => atlas32Trie_9
  | ⟨10, _⟩ => atlas32Trie_10
  | ⟨11, _⟩ => atlas32Trie_11
  | ⟨12, _⟩ => atlas32Trie_12
  | ⟨13, _⟩ => atlas32Trie_13
  | ⟨14, _⟩ => atlas32Trie_14
  | ⟨15, _⟩ => atlas32Trie_15
  | ⟨_ + 16, h⟩ => False.elim (by omega)

def W_Atlas32 (w : Word) : Prop := ∃ (c : Fin 16) (ns : List Nat), TrieMem ns (atlas32Trie c) ∧ w = decWord ns
def B_Atlas32 (w : Word) : Prop := ∃ (c : Fin 16) (ns : List Nat), TrieMem ns (atlas32Trie c) ∧ w = invWord (decWord ns)

theorem Atlas32_inv_iff (w : Word) : B_Atlas32 w ↔ W_Atlas32 (invWord w) := by
  constructor
  · rintro ⟨c, ns, hm, rfl⟩; rw [invWord_invWord]; exact ⟨c, ns, hm, rfl⟩
  · rintro ⟨c, ns, hm, hw⟩; exact ⟨c, ns, hm, by rw [← hw, invWord_invWord]⟩

def atlas32ObsU : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 56, .neg 40, .neg 46, .pos 1, .pos 40, .neg 45, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 65, .neg 40, .neg 46, .neg 51, .neg 58, .pos 1, .pos 51, .pos 46, .pos 40, .neg 57, .neg 69, .pos 1, .pos 57, .neg 40, .neg 46, .neg 51, .pos 1, .pos 46, .pos 40, .neg 56, .neg 64, .neg 85, .neg 91, .neg 101, .neg 113, .neg 1, .pos 7, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 56, .neg 40, .neg 46, .pos 1, .pos 40, .neg 45, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas32ObsV : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 40, .neg 45, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨1, _⟩ => [.pos 841, .pos 693, .pos 569, .pos 467, .pos 63, .pos 45, .neg 40, .neg 1, .pos 46, .pos 40, .neg 56, .neg 1, .pos 64, .pos 56, .neg 40, .neg 46, .neg 1, .pos 51, .pos 46, .pos 40, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 69, .pos 57, .neg 40, .neg 46, .neg 51, .neg 1, .pos 58, .pos 51, .pos 46, .pos 40, .neg 65, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 74, .pos 65, .neg 40, .neg 46, .neg 51, .neg 58, .neg 1, .pos 66, .pos 58, .pos 51, .pos 46, .pos 40, .neg 70, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 87, .pos 70, .neg 40, .neg 46, .neg 51, .neg 58, .neg 66, .neg 1, .pos 71, .pos 66, .pos 58, .pos 51, .pos 46, .pos 40, .neg 80, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 88, .pos 80, .neg 81, .neg 390]
  | ⟨2, _⟩ => [.pos 99, .pos 90, .pos 84, .pos 78, .pos 63, .pos 45, .neg 40, .neg 1, .pos 46, .pos 40, .neg 56, .neg 1, .pos 64, .pos 56, .neg 40, .neg 46, .neg 1, .pos 51, .pos 46, .pos 40, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas32ObsM1 : Word := [.pos 1]
def atlas32ObsM2 : Word := [.pos 45]
def atlas32ObsM3 : Word := [.neg 40]
def atlas32ObsPre : Word := [.pos 3, .neg 5]
def atlas32ObsTail : Word := [.neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
def atlas32ObsP1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 7, .neg 2]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 57, .neg 40, .neg 46, .neg 51, .pos 1, .pos 46, .pos 40, .neg 56, .neg 64, .pos 1, .pos 56, .neg 40, .neg 46, .pos 1, .pos 40, .neg 45, .neg 63, .neg 78, .neg 84, .neg 90, .neg 99, .neg 1, .pos 7, .neg 2]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 40, .neg 45, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas32ObsQ1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 46, .pos 40, .neg 55, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨1, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 63, .pos 45, .neg 40, .neg 1, .pos 46, .pos 40, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 63, .pos 45, .neg 40, .neg 1, .pos 46, .pos 40, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 113, .pos 101, .pos 91, .pos 85, .pos 64, .pos 56, .neg 40, .neg 46, .neg 1, .pos 51, .pos 46, .pos 40, .neg 57, .neg 1, .pos 69, .pos 57, .neg 40, .neg 46, .neg 51, .neg 1, .pos 58, .pos 51, .pos 46, .pos 40, .neg 65, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas32ObsP2 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 63]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 57, .neg 40, .neg 46, .neg 51, .pos 1, .pos 46, .pos 40, .neg 56, .neg 64, .pos 1, .pos 56, .neg 40, .neg 46, .pos 1, .pos 40, .neg 45, .neg 63, .neg 78, .pos 1, .pos 63]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 40, .neg 45, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 63]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas32ObsQ2 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 40, .neg 1, .pos 46, .pos 40, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 64, .pos 56, .neg 40, .neg 46, .neg 1, .pos 51, .pos 46, .pos 40, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 69, .pos 57, .neg 40, .neg 46, .neg 51, .neg 1, .pos 58, .pos 51, .pos 46, .pos 40, .neg 65, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 74, .pos 65, .neg 40, .neg 46, .neg 51, .neg 58, .neg 1, .pos 66, .pos 58, .pos 51, .pos 46, .pos 40, .neg 70, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 87, .pos 70, .neg 40, .neg 46, .neg 51, .neg 58, .neg 66, .neg 1, .pos 71, .pos 66, .pos 58, .pos 51, .pos 46, .pos 40, .neg 80, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 88, .pos 80, .neg 81, .neg 466]
  | ⟨1, _⟩ => [.neg 40, .neg 1, .pos 46, .pos 40, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.neg 40, .neg 1, .pos 46, .pos 40, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 113, .pos 101, .pos 91, .pos 85, .pos 64, .pos 56, .neg 40, .neg 46, .neg 1, .pos 51, .pos 46, .pos 40, .neg 57, .neg 1, .pos 69, .pos 57, .neg 40, .neg 46, .neg 51, .neg 1, .pos 58, .pos 51, .pos 46, .pos 40, .neg 65, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas32ObsP3 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 63, .pos 45]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 57, .neg 40, .neg 46, .neg 51, .pos 1, .pos 46, .pos 40, .neg 56, .neg 64, .pos 1, .pos 56, .neg 40, .neg 46, .pos 1, .pos 40, .neg 45, .neg 63, .neg 78, .pos 1, .pos 63, .pos 45]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 40, .neg 45, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 63, .pos 45]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas32ObsQ3 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 1, .pos 46, .pos 40, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 64, .pos 56, .neg 40, .neg 46, .neg 1, .pos 51, .pos 46, .pos 40, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 69, .pos 57, .neg 40, .neg 46, .neg 51, .neg 1, .pos 58, .pos 51, .pos 46, .pos 40, .neg 65, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 74, .pos 65, .neg 40, .neg 46, .neg 51, .neg 58, .neg 1, .pos 66, .pos 58, .pos 51, .pos 46, .pos 40, .neg 70, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 87, .pos 70, .neg 40, .neg 46, .neg 51, .neg 58, .neg 66, .neg 1, .pos 71, .pos 66, .pos 58, .pos 51, .pos 46, .pos 40, .neg 80, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 88, .pos 80, .neg 81, .neg 466]
  | ⟨1, _⟩ => [.neg 1, .pos 46, .pos 40, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.neg 1, .pos 46, .pos 40, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 113, .pos 101, .pos 91, .pos 85, .pos 64, .pos 56, .neg 40, .neg 46, .neg 1, .pos 51, .pos 46, .pos 40, .neg 57, .neg 1, .pos 69, .pos 57, .neg 40, .neg 46, .neg 51, .neg 1, .pos 58, .pos 51, .pos 46, .pos 40, .neg 65, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private theorem atlas32Trie_0_ok : checkTrieNfa4 m4_3 atlas32Signed atlas32Trie_0 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas32Trie_1_ok : checkTrieNfa4 m4_3 atlas32Signed atlas32Trie_1 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas32Trie_2_ok : checkTrieNfa4 m4_3 atlas32Signed atlas32Trie_2 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas32Trie_3_ok : checkTrieNfa4 m4_3 atlas32Signed atlas32Trie_3 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas32Trie_4_ok : checkTrieNfa4 m4_3 atlas32Signed atlas32Trie_4 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas32Trie_5_ok : checkTrieNfa4 m4_3 atlas32Signed atlas32Trie_5 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas32Trie_6_ok : checkTrieNfa4 m4_3 atlas32Signed atlas32Trie_6 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas32Trie_7_ok : checkTrieNfa4 m4_3 atlas32Signed atlas32Trie_7 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas32Trie_8_ok : checkTrieNfa4 m4_3 atlas32Signed atlas32Trie_8 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas32Trie_9_ok : checkTrieNfa4 m4_3 atlas32Signed atlas32Trie_9 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas32Trie_10_ok : checkTrieNfa4 m4_3 atlas32Signed atlas32Trie_10 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas32Trie_11_ok : checkTrieNfa4 m4_3 atlas32Signed atlas32Trie_11 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas32Trie_12_ok : checkTrieNfa4 m4_3 atlas32Signed atlas32Trie_12 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas32Trie_13_ok : checkTrieNfa4 m4_3 atlas32Signed atlas32Trie_13 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas32Trie_14_ok : checkTrieNfa4 m4_3 atlas32Signed atlas32Trie_14 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas32Trie_15_ok : checkTrieNfa4 m4_3 atlas32Signed atlas32Trie_15 true [0] m4_1 false [] = true := Eq.refl true

private theorem atlas32Trie_all_ok : ∀ c : Fin 16, checkTrieNfa4 m4_3 atlas32Signed (atlas32Trie c) true [0] m4_1 false [] = true
  | ⟨n, hn⟩ => by
    match n, hn with
    | 0, _ => exact atlas32Trie_0_ok
    | 1, _ => exact atlas32Trie_1_ok
    | 2, _ => exact atlas32Trie_2_ok
    | 3, _ => exact atlas32Trie_3_ok
    | 4, _ => exact atlas32Trie_4_ok
    | 5, _ => exact atlas32Trie_5_ok
    | 6, _ => exact atlas32Trie_6_ok
    | 7, _ => exact atlas32Trie_7_ok
    | 8, _ => exact atlas32Trie_8_ok
    | 9, _ => exact atlas32Trie_9_ok
    | 10, _ => exact atlas32Trie_10_ok
    | 11, _ => exact atlas32Trie_11_ok
    | 12, _ => exact atlas32Trie_12_ok
    | 13, _ => exact atlas32Trie_13_ok
    | 14, _ => exact atlas32Trie_14_ok
    | 15, _ => exact atlas32Trie_15_ok
    | _ + 16, h => exact False.elim (by omega)

private theorem atlas32_obs_diag : ∀ i : Fin 3, W_Atlas32 (atlas32ObsU i ++ atlas32ObsV i)
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas32_obs_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas32 (atlas32ObsU i ++ atlas32ObsV j) :=
  fin3_lt_cases
    ⟨⟨15, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))), by rfl⟩
    ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
    ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))), by rfl⟩

private theorem atlas32_obs_ann : ∀ i : Fin 3, B_Atlas32 (atlas32ObsU i ++ ((List.replicate (4 + 1) atlas32ObsM1 ++ [atlas32ObsM2, atlas32ObsM3]).flatten ++ atlas32ObsTail))
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas32_obs_pre : W_Atlas32 (atlas32ObsPre ++ atlas32ObsTail) :=
  ⟨⟨8, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩

private theorem atlas32_obs_p1_diag : ∀ i : Fin 3, W_Atlas32 ((atlas32ObsP1 i ++ atlas32ObsM1) ++ atlas32ObsQ1 i)
  | ⟨0, _⟩ => ⟨⟨10, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas32_obs_p1_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas32 ((atlas32ObsP1 i ++ atlas32ObsM1) ++ atlas32ObsQ1 j) :=
  fin3_lt_cases
    ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))), by rfl⟩

private theorem atlas32_obs_p2_diag : ∀ i : Fin 3, W_Atlas32 ((atlas32ObsP2 i ++ atlas32ObsM2) ++ atlas32ObsQ2 i)
  | ⟨0, _⟩ => ⟨⟨12, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas32_obs_p2_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas32 ((atlas32ObsP2 i ++ atlas32ObsM2) ++ atlas32ObsQ2 j) :=
  fin3_lt_cases
    ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))), by rfl⟩

private theorem atlas32_obs_p3_diag : ∀ i : Fin 3, W_Atlas32 ((atlas32ObsP3 i ++ atlas32ObsM3) ++ atlas32ObsQ3 i)
  | ⟨0, _⟩ => ⟨⟨12, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas32_obs_p3_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas32 ((atlas32ObsP3 i ++ atlas32ObsM3) ++ atlas32ObsQ3 j) :=
  fin3_lt_cases
    ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))), by rfl⟩
end

/-- Concrete `EmThreeFactorObsSchema 4` (`1^5`, coupled-left active `e4`) instantiation on `Cpl_XL7_zc6e4(7075)`! -/
def atlas32ObsE4Schema : EmThreeFactorObsSchema 4 W_Atlas32 B_Atlas32 where
  u := atlas32ObsU; v := atlas32ObsV; hdiag := atlas32_obs_diag; hupper := atlas32_obs_upper
  m1 := atlas32ObsM1; m2 := atlas32ObsM2; m3 := atlas32ObsM3; pre := atlas32ObsPre; tail := atlas32ObsTail
  hann := atlas32_obs_ann; hpre := atlas32_obs_pre
  p1 := atlas32ObsP1; q1 := atlas32ObsQ1; hdiag1 := atlas32_obs_p1_diag; hupper1 := atlas32_obs_p1_upper
  p2 := atlas32ObsP2; q2 := atlas32ObsQ2; hdiag2 := atlas32_obs_p2_diag; hupper2 := atlas32_obs_p2_upper
  p3 := atlas32ObsP3; q3 := atlas32ObsQ3; hdiag3 := atlas32_obs_p3_diag; hupper3 := atlas32_obs_p3_upper

theorem atlas32NFA4_certifies : NFAPromiseCertifies atlas32NFA4 W_Atlas32 B_Atlas32 := by
  constructor
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_3 atlas32Signed rfl (atlas32Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact (evalNfa4Nat_iff m4_3 atlas32Nfa4OpNat ns hpd.1).mp hc.2.1
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_3 atlas32Signed rfl (atlas32Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    intro hacc
    rw [← decWord_invWordNat hpd.1] at hacc
    have ht := (evalNfa4Nat_iff m4_3 (signedOpAt atlas32Signed) (invWordNat ns) (invWordNat_ge_one hpd.1)).mpr hacc
    rw [hc.2.2] at ht; cases ht

/-- Concrete `ActiveEmSideBSchema 4` instantiation for `Cpl_XL7_zc6e4(7075)`! -/
def atlas32SideBSchema : ActiveEmSideBSchema 4 W_Atlas32 B_Atlas32 where
  obs := atlas32ObsE4Schema
  A4 := atlas32NFA4Dec
  hA4 := atlas32NFA4_certifies

/-- `[机证]` 32ND ATLAS FAMILY `Cpl_XL7_zc6e4(7075)` (`40`c / `48` AST, `3,024` UNFILTERED WORDS):
    Direct instantiation of `theorem_general_em_3factor_obs_forces_rK_ge_4_every_field` at `m = 4` (`1^5`)
    proves `4 <= r_K` over EVERY `[FieldK K]` (char 0 AND every finite characteristic), 100% constructively! -/
theorem theorem_Atlas32_CplXL7Zc6E4_rK_ge_4_every_field (K : Type) [FieldK K] :
    utCplXL7Zc6E4.isClosed 0 = true ∧
    utCplXL7Zc6E4.astSize = 48 ∧
    (∀ w, B_Atlas32 w ↔ W_Atlas32 (invWord w)) ∧
    (∀ w, W_Atlas32 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas32 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas32 B_Atlas32) := by
  refine ⟨utCplXL7Zc6E4_isClosed, utCplXL7Zc6E4_astSize, Atlas32_inv_iff, ?_, ?_,
    theorem_general_em_3factor_obs_forces_rK_ge_4_every_field K 4 W_Atlas32 B_Atlas32 atlas32ObsE4Schema⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_3 atlas32Signed rfl (atlas32Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_3 atlas32Signed rfl (atlas32Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩

/-- `[机证]` 32ND ATLAS FAMILY CROWN JEWEL (`Cpl_XL7_zc6e4(7075)`, `40`c / `48` AST, `3,024` UNFILTERED WORDS):
    Direct instantiation of `theorem_universal_dormant_vs_active_em_dichotomy` at `m = 4` proves
    EXACT Side-B `4 = r_K = r_+ = r_NFA` over EVERY `[OrderedFieldK K]` (pushing cumulative Atlas
    to `32 / 32` and `50,672 > 50,000` unfiltered words!), 100% constructively! -/
theorem theorem_Atlas32_CplXL7Zc6E4_exact_rK_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utCplXL7Zc6E4.isClosed 0 = true ∧
    utCplXL7Zc6E4.astSize = 48 ∧
    (∀ w, B_Atlas32 w ↔ W_Atlas32 (invWord w)) ∧
    (∀ w, W_Atlas32 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas32 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas32 B_Atlas32) ∧
    SignedPromiseCertifies (decNfaToNonNeg K atlas32NFA4Dec).rep W_Atlas32 B_Atlas32 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_Atlas32 B_Atlas32) ∧
    NonNegPromiseCertifies (decNfaToNonNeg K atlas32NFA4Dec) W_Atlas32 B_Atlas32 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_Atlas32 B_Atlas32) ∧
    NFAPromiseCertifies atlas32NFA4 W_Atlas32 B_Atlas32 := by
  have hbase := theorem_Atlas32_CplXL7Zc6E4_rK_ge_4_every_field K
  have hdich := (theorem_universal_dormant_vs_active_em_dichotomy K).2 4 W_Atlas32 B_Atlas32 atlas32SideBSchema
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1,
    hdich.1, hdich.2.1, hdich.2.2.1, hdich.2.2.2.1, hdich.2.2.2.2.1, hdich.2.2.2.2.2⟩

end Track69E1Atlas32SideB
