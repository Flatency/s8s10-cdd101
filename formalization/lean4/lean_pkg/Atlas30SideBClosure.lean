/-!
# Sprint 68E2 Pillar 2 (30/30 Global Unfiltered Atlas Milestone — `46,042 > 46,000` Unfiltered Words!):
#   `Cpl_L7R2_zc6e4(7421)` (`42`c / `50` AST, `3,262` Unfiltered Words)
#   Coupled-Chain Active-`e4` `1^5` Side-B Closure `omega = 3 < 4 = r_K = r_+ = r_NFA` — Pure-Kernel Constructive Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  100% constructive foundations (strictly `[propext, Quot.sound]` only!).
* **30TH ATLAS FAMILY (`Cpl_L7R2_zc6e4(7421)`) — COMPLETES `30 / 30` & SURPASSES `45,000` / `46,000` UNFILTERED WORDS (`46,042` TOTAL!)**:
  `utCplL7R2Zc6E4 = ((L_7 x)(R_2 x))[x := zc6_e4]` (`42`c / `50` AST, zero Church numerals, `K_4`-free `omega = 3`!)
  instantiates `ActiveEmSideBSchema 4` (`m = 4`, `mid = [1, 1, 1, 1, 1, 52, -47]`,
  `1,631` pos + `1,631` neg = `3,262` unfiltered words, verified via pure-kernel `3.17x`-compressed
  Radix Prefix Trie `WordTrie` + zero-check signed-pair `T2048` NFA4 table with `179` custom letters!) and proves:
  1. `theorem_Atlas30_CplL7R2Zc6E4_rK_ge_4_every_field`: `4 <= r_K` over EVERY `[FieldK K]`;
  2. `theorem_Atlas30_CplL7R2Zc6E4_exact_rK_rplus_rNFA_4`: exact Side-B `4 = r_K = r_+ = r_NFA` over EVERY `[OrderedFieldK K]`!
-/

namespace Track68E2Atlas30SideB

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
-- SECTION 6: 30TH ATLAS FAMILY `Cpl_L7R2_zc6e4(7421)` (`42`c / `50` AST, `3,262` WORDS)
--   COUPLED-CHAIN ACTIVE-`e4` `1^5` OBSTRUCTION SIDE-B CLOSURE (`4 = r_K = r_+ = r_NFA`)
--   COMPLETES `30 / 30` GLOBAL UNFILTERED ATLAS (`46,042 > 46,000` UNFILTERED WORDS!)
-- ============================================================================

def utZc6E4Body : UTerm := (.lam (.lam (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 5)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.app (.var 5) (.app (.var 6) (.var 0))))))) (.app (.var 1) (.var 0)))))))))))
def utDriverL7R2 : UTerm :=
  .lam (.app
    (.app (.app (.app (.app (.app (.app (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0))
    (.app (.var 0) (.var 0)))

/-- `42`-cell / `50`-AST zero-Church closed UTLC term `utCplL7R2Zc6E4` (coupled-chain active-`e4` Side-B family). -/
def utCplL7R2Zc6E4 : UTerm := .app utDriverL7R2 utZc6E4Body

theorem utCplL7R2Zc6E4_isClosed : utCplL7R2Zc6E4.isClosed 0 = true := rfl
theorem utCplL7R2Zc6E4_astSize : utCplL7R2Zc6E4.astSize = 50 := rfl

private def a30_d8 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a30_d64 : T64 Nfa4SignedOp := T64.mk a30_d8 a30_d8 a30_d8 a30_d8 a30_d8 a30_d8 a30_d8 a30_d8
private def a30_d512 : T512 Nfa4SignedOp := T512.mk a30_d64 a30_d64 a30_d64 a30_d64 a30_d64 a30_d64 a30_d64 a30_d64
private def a30_8_0_0_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨(.mat m4_0 m4_13 m4_0 m4_1), .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a30_8_0_0_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_9 m4_2 m4_4 m4_8), .id⟩
private def a30_8_0_0_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_0_0_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_0_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a30_8_0_0_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_0 m4_2 m4_1), (.mat m4_6 m4_1 m4_3 m4_1)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_0_0_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a30_64_0_0 : T64 Nfa4SignedOp := T64.mk a30_8_0_0_0 a30_8_0_0_1 a30_8_0_0_2 a30_8_0_0_3 a30_8_0_0_3 a30_8_0_0_5 a30_8_0_0_6 a30_8_0_0_7
private def a30_8_0_1_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_4 m4_7 m4_2), (.mat m4_4 m4_13 m4_11 m4_11)⟩ ⟨(.mat m4_8 m4_0 m4_7 m4_12), (.mat m4_9 m4_3 m4_1 m4_1)⟩ ⟨(.mat m4_1 m4_3 m4_6 m4_4), (.mat m4_2 m4_11 m4_12 m4_0)⟩
private def a30_8_0_1_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, (.mat m4_1 m4_0 m4_4 m4_8)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_5 m4_1 m4_2 m4_8), (.mat m4_9 m4_7 m4_15 m4_3)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a30_8_0_1_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_5 m4_2 m4_4 m4_1), (.mat m4_9 m4_12 m4_15 m4_8)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_1 m4_2 m4_4 m4_10), .id⟩
private def a30_8_0_1_3 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_4 m4_1 m4_4 m4_0), (.mat m4_11 m4_6 m4_5 m4_9)⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_8 m4_0 m4_1), (.mat m4_7 m4_2 m4_8 m4_0)⟩ ⟨.id, .id⟩
private def a30_8_0_1_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_12 m4_10 m4_12), (.mat m4_12 m4_13 m4_3 m4_3)⟩
private def a30_8_0_1_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a30_8_0_1_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, (.mat m4_0 m4_2 m4_1 m4_8)⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a30_8_0_1_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a30_64_0_1 : T64 Nfa4SignedOp := T64.mk a30_8_0_1_0 a30_8_0_1_1 a30_8_0_1_2 a30_8_0_1_3 a30_8_0_1_4 a30_8_0_1_5 a30_8_0_1_6 a30_8_0_1_7
private def a30_8_0_2_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a30_8_0_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a30_8_0_2_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨(.mat m4_1 m4_0 m4_4 m4_10), .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_0 m4_8 m4_4 m4_1), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a30_8_0_2_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a30_8_0_2_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, (.mat m4_1 m4_0 m4_8 m4_0)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a30_8_0_2_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_10 m4_0 m4_11 m4_14), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_1 m4_0 m4_4 m4_8)⟩
private def a30_8_0_2_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_14 m4_13 m4_15 m4_3), .full⟩
private def a30_8_0_2_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_14 m4_9 m4_11 m4_7), (.mat m4_4 m4_4 m4_11 m4_12)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_0 m4_0 m4_0 m4_3)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_64_0_2 : T64 Nfa4SignedOp := T64.mk a30_8_0_2_0 a30_8_0_2_1 a30_8_0_2_2 a30_8_0_2_3 a30_8_0_2_4 a30_8_0_2_5 a30_8_0_2_6 a30_8_0_2_7
private def a30_8_0_3_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨(.mat m4_10 m4_13 m4_9 m4_7), (.mat m4_12 m4_9 m4_9 m4_2)⟩ ⟨(.mat m4_12 m4_13 m4_11 m4_5), (.mat m4_8 m4_13 m4_11 m4_3)⟩ ⟨(.mat m4_13 m4_9 m4_9 m4_7), (.mat m4_15 m4_13 m4_11 m4_7)⟩ ⟨(.mat m4_8 m4_5 m4_9 m4_6), .id⟩ ⟨.id, .id⟩
private def a30_8_0_3_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, (.mat m4_13 m4_11 m4_1 m4_2)⟩ ⟨(.mat m4_10 m4_0 m4_9 m4_7), .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_0 m4_9 m4_0 m4_14), (.mat m4_14 m4_3 m4_5 m4_9)⟩ ⟨(.mat m4_14 m4_9 m4_2 m4_2), .id⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩
private def a30_8_0_3_2 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_0 m4_4 m4_9), .id⟩ ⟨.id, (.mat m4_0 m4_8 m4_2 m4_0)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a30_8_0_3_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_0_3_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨(.mat m4_0 m4_4 m4_0 m4_4), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_14 m4_5 m4_2 m4_6), (.mat m4_14 m4_13 m4_0 m4_6)⟩ ⟨(.mat m4_8 m4_0 m4_0 m4_0), .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a30_8_0_3_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_6 m4_12 m4_2 m4_7), .id⟩ ⟨(.mat m4_4 m4_13 m4_11 m4_3), .id⟩ ⟨(.mat m4_6 m4_9 m4_1 m4_6), .id⟩
private def a30_8_0_3_6 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_15 m4_1 m4_6 m4_3), (.mat m4_6 m4_9 m4_11 m4_1)⟩ ⟨(.mat m4_8 m4_12 m4_8 m4_7), .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_4 m4_0 m4_11 m4_7), .id⟩ ⟨(.mat m4_13 m4_2 m4_11 m4_2), (.mat m4_14 m4_13 m4_9 m4_1)⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_12 m4_11 m4_7), .id⟩ ⟨.id, .id⟩
private def a30_8_0_3_7 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_4 m4_13 m4_12 m4_7), (.mat m4_8 m4_9 m4_9 m4_9)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a30_64_0_3 : T64 Nfa4SignedOp := T64.mk a30_8_0_3_0 a30_8_0_3_1 a30_8_0_3_2 a30_8_0_3_3 a30_8_0_3_4 a30_8_0_3_5 a30_8_0_3_6 a30_8_0_3_7
private def a30_8_0_4_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, (.mat m4_1 m4_0 m4_4 m4_8)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨(.mat m4_1 m4_0 m4_0 m4_0), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_0_4_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨(.mat m4_2 m4_0 m4_2 m4_0), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_0_4_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_12 m4_0 m4_11 m4_7), (.mat m4_7 m4_0 m4_11 m4_7)⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_6 m4_0 m4_0 m4_1)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_0_4_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_12 m4_13 m4_0 m4_7), .id⟩ ⟨(.mat m4_10 m4_9 m4_3 m4_5), .id⟩ ⟨(.mat m4_10 m4_13 m4_10 m4_2), .id⟩ ⟨(.mat m4_2 m4_0 m4_0 m4_0), (.mat m4_0 m4_0 m4_8 m4_0)⟩ ⟨(.mat m4_8 m4_13 m4_8 m4_7), .id⟩
private def a30_8_0_4_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨(.mat m4_0 m4_9 m4_8 m4_2), (.mat m4_13 m4_15 m4_1 m4_12)⟩ ⟨(.mat m4_0 m4_0 m4_10 m4_4), .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_2 m4_12 m4_3 m4_7), (.mat m4_9 m4_9 m4_4 m4_3)⟩ ⟨(.mat m4_11 m4_8 m4_10 m4_10), (.mat m4_10 m4_5 m4_15 m4_7)⟩ ⟨.zero, .full⟩
private def a30_8_0_4_5 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.id, (.mat m4_0 m4_0 m4_8 m4_0)⟩ ⟨(.mat m4_1 m4_0 m4_4 m4_8), .id⟩ ⟨.full, .id⟩ ⟨(.mat m4_0 m4_1 m4_9 m4_10), .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_0_4_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, (.mat m4_0 m4_2 m4_4 m4_1)⟩ ⟨.id, (.mat m4_1 m4_2 m4_4 m4_0)⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, (.mat m4_1 m4_0 m4_0 m4_8)⟩ ⟨.id, (.mat m4_1 m4_0 m4_4 m4_8)⟩ ⟨.id, (.mat m4_1 m4_0 m4_4 m4_8)⟩
private def a30_8_0_4_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, (.mat m4_1 m4_2 m4_0 m4_8)⟩ ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_13 m4_15 m4_7), .full⟩ ⟨(.mat m4_0 m4_1 m4_4 m4_8), .full⟩
private def a30_64_0_4 : T64 Nfa4SignedOp := T64.mk a30_8_0_4_0 a30_8_0_4_1 a30_8_0_4_2 a30_8_0_4_3 a30_8_0_4_4 a30_8_0_4_5 a30_8_0_4_6 a30_8_0_4_7
private def a30_8_0_5_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨(.mat m4_14 m4_0 m4_1 m4_2), .full⟩ ⟨(.mat m4_0 m4_1 m4_0 m4_8), .full⟩
private def a30_8_0_5_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_4), .id⟩
private def a30_8_0_5_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, (.mat m4_1 m4_0 m4_8 m4_0)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_0_5_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_10 m4_15 m4_8 m4_7), .id⟩ ⟨(.mat m4_12 m4_13 m4_14 m4_5), .id⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_1), (.mat m4_0 m4_0 m4_0 m4_4)⟩ ⟨.id, .id⟩ ⟨(.mat m4_8 m4_5 m4_8 m4_7), .id⟩ ⟨.id, (.mat m4_1 m4_8 m4_12 m4_8)⟩ ⟨(.mat m4_0 m4_0 m4_15 m4_1), .id⟩
private def a30_8_0_5_4 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_14 m4_1 m4_3 m4_1), .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨(.mat m4_12 m4_7 m4_10 m4_7), (.mat m4_10 m4_9 m4_3 m4_1)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_0_5_5 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_5 m4_1 m4_2), .id⟩ ⟨.full, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_0_5_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨(.mat m4_2 m4_0 m4_12 m4_2), .id⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, (.mat m4_1 m4_2 m4_0 m4_8)⟩ ⟨.id, (.mat m4_1 m4_0 m4_4 m4_8)⟩
private def a30_8_0_5_7 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_1 m4_0 m4_4 m4_8)⟩ ⟨.id, (.mat m4_1 m4_0 m4_4 m4_8)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_1), .full⟩ ⟨(.mat m4_1 m4_1 m4_0 m4_5), .full⟩
private def a30_64_0_5 : T64 Nfa4SignedOp := T64.mk a30_8_0_5_0 a30_8_0_5_1 a30_8_0_5_2 a30_8_0_5_3 a30_8_0_5_4 a30_8_0_5_5 a30_8_0_5_6 a30_8_0_5_7
private def a30_8_0_6_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_4), .full⟩ ⟨(.mat m4_2 m4_2 m4_2 m4_14), .full⟩
private def a30_8_0_6_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.id, .full⟩
private def a30_8_0_6_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_1 m4_0 m4_8 m4_0), .id⟩ ⟨(.mat m4_0 m4_0 m4_1 m4_8), (.mat m4_0 m4_0 m4_0 m4_2)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_0_6_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_10 m4_13 m4_11 m4_6), .id⟩ ⟨.id, (.mat m4_0 m4_0 m4_8 m4_0)⟩
private def a30_8_0_6_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_13 m4_8 m4_7), .id⟩ ⟨(.mat m4_1 m4_2 m4_4 m4_10), .id⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_1 m4_0 m4_5 m4_0)⟩ ⟨.id, .id⟩ ⟨.full, .id⟩
private def a30_8_0_6_5 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_11 m4_13 m4_8 m4_7), (.mat m4_1 m4_0 m4_1 m4_2)⟩ ⟨(.mat m4_14 m4_12 m4_10 m4_3), .id⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, .full⟩ ⟨.id, .full⟩ ⟨.full, .id⟩ ⟨.id, (.mat m4_0 m4_0 m4_1 m4_0)⟩
private def a30_8_0_6_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_0_6_7 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_15 m4_3 m4_7), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_64_0_6 : T64 Nfa4SignedOp := T64.mk a30_8_0_6_0 a30_8_0_6_1 a30_8_0_6_2 a30_8_0_6_3 a30_8_0_6_4 a30_8_0_6_5 a30_8_0_6_6 a30_8_0_6_7
private def a30_8_0_7_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨(.mat m4_10 m4_0 m4_0 m4_0), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_0_7_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.full, .full⟩
private def a30_8_0_7_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_8 m4_0), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_0_7_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨(.mat m4_1 m4_8 m4_4 m4_0), .full⟩ ⟨.zero, .full⟩
private def a30_8_0_7_5 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_2 m4_0 m4_8), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_0_7_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_0 m4_0 m4_0 m4_2)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a30_8_0_7_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_12 m4_0 m4_3), .id⟩ ⟨.id, (.mat m4_3 m4_3 m4_7 m4_3)⟩ ⟨.id, (.mat m4_1 m4_6 m4_1 m4_3)⟩ ⟨.id, (.mat m4_5 m4_0 m4_0 m4_4)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩
private def a30_64_0_7 : T64 Nfa4SignedOp := T64.mk a30_8_0_7_0 a30_8_0_7_1 a30_8_0_7_2 a30_8_0_7_3 a30_8_0_0_3 a30_8_0_7_5 a30_8_0_7_6 a30_8_0_7_7
private def a30_512_0 : T512 Nfa4SignedOp := T512.mk a30_64_0_0 a30_64_0_1 a30_64_0_2 a30_64_0_3 a30_64_0_4 a30_64_0_5 a30_64_0_6 a30_64_0_7
private def a30_8_1_0_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, (.mat m4_2 m4_0 m4_3 m4_12)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_4), (.mat m4_2 m4_0 m4_0 m4_0)⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_1_0_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩
private def a30_8_1_0_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_1 m4_8 m4_7), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_1_0_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_0 m4_0 m4_1 m4_0), .full⟩ ⟨(.mat m4_1 m4_3 m4_0 m4_0), .id⟩ ⟨.zero, .full⟩
private def a30_8_1_0_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_1_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩
private def a30_8_1_0_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_0 m4_0 m4_0), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_1_0_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_1 m4_0 m4_2 m4_0), .full⟩ ⟨.zero, .full⟩
private def a30_64_1_0 : T64 Nfa4SignedOp := T64.mk a30_8_1_0_0 a30_8_1_0_1 a30_8_1_0_2 a30_8_1_0_3 a30_8_1_0_4 a30_8_1_0_5 a30_8_1_0_6 a30_8_1_0_7
private def a30_8_1_1_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_1_1_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_1 m4_0), (.mat m4_0 m4_9 m4_0 m4_0)⟩ ⟨.zero, .full⟩
private def a30_8_1_1_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, (.mat m4_9 m4_0 m4_0 m4_0)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_13 m4_8 m4_3), .id⟩ ⟨.id, (.mat m4_0 m4_0 m4_2 m4_0)⟩ ⟨.id, .id⟩
private def a30_8_1_1_5 : T8 Nfa4SignedOp := T8.mk ⟨.full, (.mat m4_2 m4_3 m4_3 m4_3)⟩ ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨(.mat m4_0 m4_5 m4_1 m4_3), (.mat m4_9 m4_0 m4_15 m4_10)⟩ ⟨.id, (.mat m4_0 m4_0 m4_8 m4_0)⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_4), .full⟩
private def a30_8_1_1_6 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_0 m4_0 m4_4), .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_64_1_1 : T64 Nfa4SignedOp := T64.mk a30_8_0_0_3 a30_8_1_1_1 a30_8_1_1_2 a30_8_0_0_3 a30_8_1_1_4 a30_8_1_1_5 a30_8_1_1_6 a30_8_0_0_3
private def a30_8_1_2_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_1_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_13 m4_0 m4_11), .id⟩ ⟨.zero, .full⟩
private def a30_8_1_2_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨(.mat m4_8 m4_12 m4_2 m4_7), (.mat m4_12 m4_9 m4_9 m4_9)⟩
private def a30_8_1_2_3 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_1 m4_8 m4_0 m4_4), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩
private def a30_8_1_2_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩
private def a30_8_1_2_5 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_1_2_6 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_0 m4_0 m4_1), .full⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_8), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_1_2_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_2 m4_4 m4_4), .full⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_10), .full⟩ ⟨.zero, .full⟩
private def a30_64_1_2 : T64 Nfa4SignedOp := T64.mk a30_8_1_2_0 a30_8_1_2_1 a30_8_1_2_2 a30_8_1_2_3 a30_8_1_2_4 a30_8_1_2_5 a30_8_1_2_6 a30_8_1_2_7
private def a30_8_1_3_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_1_3_5 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_1 m4_0 m4_0), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨(.mat m4_0 m4_8 m4_0 m4_0), (.mat m4_0 m4_0 m4_0 m4_9)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_1_3_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_1_3_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_8 m4_13 m4_3), .id⟩ ⟨.zero, .full⟩
private def a30_64_1_3 : T64 Nfa4SignedOp := T64.mk a30_8_0_0_3 a30_8_1_3_1 a30_8_0_0_3 a30_8_0_0_3 a30_8_0_0_3 a30_8_1_3_5 a30_8_1_3_6 a30_8_1_3_7
private def a30_8_1_4_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a30_8_1_4_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_1_4_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_2 m4_0 m4_0 m4_0)⟩
private def a30_8_1_4_4 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_14 m4_0 m4_0 m4_1), (.mat m4_0 m4_0 m4_0 m4_9)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_1_4_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_64_1_4 : T64 Nfa4SignedOp := T64.mk a30_8_0_0_3 a30_8_1_4_1 a30_8_1_4_2 a30_8_1_4_3 a30_8_1_4_4 a30_8_0_0_3 a30_8_1_4_6 a30_8_0_0_3
private def a30_8_1_5_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩
private def a30_64_1_5 : T64 Nfa4SignedOp := T64.mk a30_8_0_0_3 a30_8_0_0_3 a30_8_0_0_3 a30_8_1_5_3 a30_8_0_0_3 a30_8_0_0_3 a30_8_0_0_3 a30_8_0_0_5
private def a30_8_1_6_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, (.mat m4_0 m4_0 m4_8 m4_0)⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_1), (.mat m4_0 m4_1 m4_0 m4_0)⟩ ⟨.full, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩
private def a30_8_1_6_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_1_6_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_1_6_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_1_6_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_4), .id⟩
private def a30_8_1_6_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩
private def a30_8_1_6_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_64_1_6 : T64 Nfa4SignedOp := T64.mk a30_8_1_6_0 a30_8_1_6_1 a30_8_1_6_2 a30_8_1_6_3 a30_8_1_6_4 a30_8_1_6_5 a30_8_0_0_2 a30_8_1_6_7
private def a30_8_1_7_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_1_7_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_1_7_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a30_8_1_7_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a30_8_1_7_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_64_1_7 : T64 Nfa4SignedOp := T64.mk a30_8_1_7_0 a30_8_1_7_1 a30_8_1_7_2 a30_8_0_0_3 a30_8_1_7_4 a30_8_0_0_3 a30_8_0_0_2 a30_8_1_7_7
private def a30_512_1 : T512 Nfa4SignedOp := T512.mk a30_64_1_0 a30_64_1_1 a30_64_1_2 a30_64_1_3 a30_64_1_4 a30_64_1_5 a30_64_1_6 a30_64_1_7
private def a30_8_2_0_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a30_8_2_0_2 : T8 Nfa4SignedOp := T8.mk ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_2_0_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_2_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_2_0_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, (.mat m4_8 m4_0 m4_0 m4_0)⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_4), (.mat m4_0 m4_0 m4_1 m4_0)⟩ ⟨.full, .zero⟩
private def a30_64_2_0 : T64 Nfa4SignedOp := T64.mk a30_8_0_0_3 a30_8_2_0_1 a30_8_2_0_2 a30_8_1_0_4 a30_8_2_0_4 a30_8_2_0_5 a30_8_2_0_4 a30_8_2_0_7
private def a30_8_2_1_0 : T8 Nfa4SignedOp := T8.mk ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_2_1_1 : T8 Nfa4SignedOp := T8.mk ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a30_8_2_1_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a30_8_2_1_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a30_8_2_1_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_2_1_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_64_2_1 : T64 Nfa4SignedOp := T64.mk a30_8_2_1_0 a30_8_2_1_1 a30_8_1_6_2 a30_8_2_1_3 a30_8_2_1_4 a30_8_2_1_5 a30_8_2_1_6 a30_8_1_0_4
private def a30_8_2_2_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a30_8_2_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_2_2_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a30_8_2_2_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a30_8_2_2_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a30_8_2_2_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a30_8_2_2_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_64_2_2 : T64 Nfa4SignedOp := T64.mk a30_8_2_2_0 a30_8_2_2_1 a30_8_2_2_2 a30_8_2_2_3 a30_8_0_1_7 a30_8_2_2_5 a30_8_2_2_6 a30_8_2_2_7
private def a30_8_2_3_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a30_8_2_3_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a30_8_2_3_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a30_8_2_3_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a30_8_2_3_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a30_64_2_3 : T64 Nfa4SignedOp := T64.mk a30_8_2_3_0 a30_8_2_3_1 a30_8_2_0_5 a30_8_1_6_3 a30_8_2_3_4 a30_8_2_3_5 a30_8_0_0_3 a30_8_2_3_7
private def a30_8_2_4_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a30_8_2_4_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_2_4_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_2_4_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a30_8_2_4_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a30_8_2_4_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a30_64_2_4 : T64 Nfa4SignedOp := T64.mk a30_8_2_2_0 a30_8_2_4_1 a30_8_2_4_2 a30_8_2_4_3 a30_8_2_4_4 a30_8_2_3_1 a30_8_2_4_6 a30_8_2_4_7
private def a30_8_2_5_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a30_8_2_5_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a30_8_2_5_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_2_5_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a30_8_2_5_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a30_64_2_5 : T64 Nfa4SignedOp := T64.mk a30_8_2_5_0 a30_8_2_1_4 a30_8_2_5_2 a30_8_0_1_7 a30_d8 a30_8_2_5_5 a30_8_2_5_6 a30_8_2_5_7
private def a30_8_2_6_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a30_8_2_6_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a30_8_2_6_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a30_8_2_6_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a30_8_2_6_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a30_64_2_6 : T64 Nfa4SignedOp := T64.mk a30_8_2_6_0 a30_8_2_6_1 a30_8_2_6_2 a30_8_2_5_2 a30_d8 a30_8_0_2_1 a30_8_2_6_6 a30_8_2_6_7
private def a30_8_2_7_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a30_8_2_7_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a30_8_2_7_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a30_64_2_7 : T64 Nfa4SignedOp := T64.mk a30_8_2_7_0 a30_8_2_7_1 a30_8_2_7_1 a30_8_0_2_1 a30_8_2_7_4 a30_8_2_7_1 a30_8_2_6_0 a30_d8
private def a30_512_2 : T512 Nfa4SignedOp := T512.mk a30_64_2_0 a30_64_2_1 a30_64_2_2 a30_64_2_3 a30_64_2_4 a30_64_2_5 a30_64_2_6 a30_64_2_7
private def a30_8_3_0_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a30_8_3_0_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a30_8_3_0_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a30_8_3_0_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a30_8_3_0_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a30_64_3_0 : T64 Nfa4SignedOp := T64.mk a30_8_3_0_0 a30_8_3_0_1 a30_8_3_0_2 a30_8_0_1_5 a30_8_3_0_4 a30_8_2_6_6 a30_8_3_0_6 a30_8_3_0_4
private def a30_8_3_1_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a30_64_3_1 : T64 Nfa4SignedOp := T64.mk a30_8_3_1_0 a30_d8 a30_d8 a30_d8 a30_d8 a30_d8 a30_d8 a30_d8
private def a30_512_3 : T512 Nfa4SignedOp := T512.mk a30_64_3_0 a30_64_3_1 a30_d64 a30_d64 a30_d64 a30_d64 a30_d64 a30_d64
private def a30_1024_0 : T1024 Nfa4SignedOp := T1024.mk a30_512_0 a30_512_1
private def a30_1024_1 : T1024 Nfa4SignedOp := T1024.mk a30_512_2 a30_512_3
private def a30Tbl : T2048 Nfa4SignedOp := T2048.mk a30_1024_0 a30_1024_1

def atlas30Signed (a : Nat) : Nfa4SignedOp :=
  match Nat.blt a 512 with
  | true => getT512Unchecked a30_512_0 a
  | false => getT2048 a30Tbl ⟨.id, .id⟩ a

def atlas30Nfa4OpNat (k : Nat) : Nfa4Op := signedOpAt atlas30Signed k
def atlas30NFA4Dec : DecidableNFA 4 := nfa4OfOpDec m4_3 (fun l => atlas30Nfa4OpNat (encLetter l))
def atlas30NFA4 : PromiseSafeNFA 4 := atlas30NFA4Dec.toNFA

def atlas30Trie_0 : WordTrie := (.node 16784386 true (.node 2361759842958982514694 false (.node 515568043011 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 4713328376799179982639351810891413805586436644185762279025184885302896406297640083187580945800952504710821055509785499591257897019101484756440887210232339022373187944517514730344677618696023348052856940752343389243 false (.node 1864598965942304991967327067044745828596892773811764944307172510664542588616434805899830657195069845370514139810395655140047914168857172701856280280637212980237357 false (.node 1250033091803949508264859394357290444901515085365289581126940367360285482665006628041887472866442205649678763530652954493365579525663980945784141886003128350694441883368589335728786315513307604100344501386773162487262280381374452575678893280825110122126657940788481533101351745276019791 false (.node 178928430031985122225905309545624854454965964987746602231315563146305506632560702335667728624575863167009201574606358505485883011219841663832721695358805266855442579826982490148728425935439983408051092768402116109180792587583303253290095415204986433846732052642158031123371046729836474128437496469927349594140154458430896656435122371347687612210079632062546959500892496113644611024456811 true .nil (.node 10081905666 true .nil .nil)) (.node 1393665 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503407941944194058 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 3872480258 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 139575754321584322177043954287110974744202387925415171733921455797990875340614080388392432130287930373537094745570520484490174920997583910 true .nil (.node 11265 true (.node 215732242341683068328660523900508437613930504576433663728509492823059 true .nil .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 27061322586071631603569227714792718788519027903269869896083711601644484525562868425761386797130138197624953491192026190835125403534099835697721932312746441002273318764682707431824752447848070061766316230754723332503959316268571298614132934938198087412852115152614709162526990330924008904248764920507294363593363859525446602357920272116912007543595631713 false (.node 1250033091803949508264859394357290444901515085365289581126940367360285482665006628041887472866442205649678763530652954493365579525663980945784141886003128350694441883368589335728786315513307604100344501386773162487262280381374452575678893280825110122126657940788481533101351745275665487 false (.node 178928430031985122225905309545624854454965964987746602231315563146305506632560702335667728624575863167009201574606358505485883011219841663832721695358805266855442579826982490148728425935439983408051092768402116109180792587583303253290095415204986433846732052642158031123371046729836474128437496469927349594140154458430896656435122371347687612210079632062546959500892496113644611024456811 true .nil (.node 8336546818 true .nil .nil)) (.node 1141761 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503407941943665674 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640900359077856322011963240829703088965767394583678120291349 true .nil .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 32783885380752667092448280199252198187033158313221034008002466413229935393262259317323124114477207397106291470740922384918088924728515899020457000 false (.node 657941481365052305992940538939068251261047121250575504064045251501386871769785640886693744099744943921493073127407827702114079071727860267543583183190254425214073632990906384799261266788278135522304429617190135352620454942420842905754064005734734808167863197788257908162621019321253281966239735136391581966061661563013532659268803320112179167257668689766710899011153023962819265388334704011236436104911604413171157302906471053497597932576998172486030979588886766084492110126103811345253604118601373534163052910483654433847475619612286079387260046598456447132247923083293366411979344322550542350677911261937187696766331716492447374821381604475675232657160002194731939767868992696072815577187766408838237631642801936836175202287189029896549950984756960783484628507465337206244590935212194948826651869 true .nil (.node 62383538165464494861497338969708752661540687273254189457710101695156393348895980567 false (.node 1864598965942304991967327067044745828596892773811764944307172510664542588616434805899830657195069845370514139810395655140047914168857172701856280280637212980036653 false (.node 1250033091803949508264859394357290444901515085365289581126940367360285482665006628041887472866442205649678763530652954493365579525663980945784141886003128350694441883368589335728786315513307604100344501386773162487262280381374452575678893280825110122126657940788481533101351745275657295 false (.node 178928430031985122225905309545624854454965964987746602231315563146305506632560702335667728624575863167009201574606358505485883011219841663832721695358805266855442579826982490148728425935439983408051092768402116109180792587583303253290095415204986433846732052642158031123371046729836474128437496469927349594140154458430896656435122371347687612210079632062546959500892496113644611024456811 true .nil (.node 8286192642 true .nil .nil)) (.node 1131521 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503407941943643146 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640900359077856322011963240829703088965767394583678120291349 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 3142470658 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 139575754321584322177043954287110974744202387925415171733921455797990875340614080388392432130287930373537094745570520484490174920997032998 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 215732242341683068328660523900508437613930504576433663728509492823059 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 1615339717635 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 206212958211 false (.node 30395647443471414680231875233143041676713563270971669097167064894830905897883385098979235568605023870913565 true .nil (.node 22389244078068789993091708515913608924914652221191302719377929956779902774005592312699794072988250865035015010533204404485442599640595896774302429075848494067261278133967152906650466364126399541 true .nil (.node 324830724724596383808614527543514386309612902873146832424405423809942231405571061669144017889187607951033522743956619371005090228479781214774233147270443088987787202734930182821311164205600007181404501302672657930541023071926460871526712102565701033975979369657741211025531539017164655695 true .nil (.node 99603061338076456594503302373731900794347361493460126644007374116544917198709364110102766948460474184192959954420929701777392722558906074207098537623880548725474525398716125985133631721227435931499763485653241831207766905800663820068773616442393265141179505399370036793606719892915141488480114830386177564351594956082863453614801088641707380050597126922292249190888817294313612444784659563 true .nil .nil)))) (.node 6184288298753355439169048261542290904078970898565781561430623099184743444 false (.node 33557506 true .nil (.node 206212958211 false (.node 9685565222630456364144689641237144113532466207314455006342506747923038001720882887853096952608026031081816247465332968481 true .nil (.node 125932754779076373547378186504414207282307268557422870557615090711786301285022433358361951582786179535113888050401886284754327821534701105066672641306515761955523641013711305165943286182545891737689231501047145434171 true .nil (.node 38179345058996369202879842509581938904752741782030951726671472602219230720937794847506589654254263501773309945594704506540578196725259965418822814877687696386228324829621701776331412516389125801991118805854321342108896636112833433061307257574822965916052672708062806484551297611150046932534646846730303238322318740567 true .nil .nil))) (.node 103755140594457574927713983966625072950550980187860273161068852554734029345129494 false (.node 33557506 true .nil (.node 206212958211 false (.node 3157882387665982339193803343222022299550873989522050558722642526237971397083311271338217093371131553513325138086898292341270661394598949 true .nil (.node 874556764800855009173799219710437739321288036636867328502585757596038512618765456652357107276683728916053190623477474998709448357991589572951834808459659272064569940558264481990350421124255306897110916123539821322047970885502120155417665 true .nil .nil)) (.node 1740722404863583137398441959509265961137058134361599598344505103006837906995023278244888 false (.node 33557506 true .nil (.node 2636779534898228817759308074743831608898245575694685349369498160913092735082245214549758484848915545170587661656037912390827290112971549340425886941778626481196 true .nil (.node 29204475782435784830091339896969324884143862427889595223733921889197813209294978127596758238234 false (.node 33557506 true .nil (.node 489969798368694168223965756225825479277106906731815344082352092293601779211425811560235197491411158044 false (.node 33557506 true .nil (.node 19056809630868293225092481424120962561035 true (.node 4836884158379996202677255 true .nil (.node 125786082547704836 true .nil .nil)) .nil)) .nil)) .nil))) .nil))) .nil))) .nil))) (.node 3197614777621893332964433369069696802429025125389 false (.node 33557506 true .nil (.node 206212958211 false (.node 9685565222630456364144689641237144113532466207314455006342506747923038001720882887853096952608026031081816247465332968481 true .nil (.node 125932754779076373547378186504414207282307268557422870557615090711786301285022433358361951582786179535113888050401886284754327821534701105066672641306515761955523641013711305165943286182545891737689231501047145434171 true .nil (.node 38179345058996369202879842509581938904752741782030951726671472602219230720937794847506589654254263501773309945594704506540578196725259965418822814877687696386228324829621701776331412516389125801991118805854321342108896636112833433061307257574822965916052672708062806484551297611150046932534646846730303238322318740567 true .nil .nil))) (.node 103755140594457574927713983966625072950550980187860273161068852554734029345129494 false (.node 33557506 true .nil (.node 206212958211 false (.node 3157882387665982339193803343222022299550873989522050558722642526237971397083311271338217093371131553513325138086898292341270661394598949 true .nil (.node 874556764800855009173799219710437739321288036636867328502585757596038512618765456652357107276683728916053190623477474998709448357991589572951834808459659272064569940558264481990350421124255306897110916123539821322047970885502120155417665 true .nil .nil)) (.node 1740722404863583137398441959509265961137058134361599598344505103006837906995023278244888 false (.node 33557506 true .nil (.node 2636779534898228817759308074743831608898245575694685349369498160913092735082245214549758484848915545170587661656037912390827290112971549340425886941778626481196 true .nil (.node 29204475782435784830091339896969324884143862427889595223733921889197813209294978127596758238234 false (.node 33557506 true .nil (.node 489969798368694168223965756225825479277106906731815344082352092293601779211425811560235197491411158044 false (.node 33557506 true .nil (.node 19056809630868293225092481424120962296843 true (.node 1025 false (.node 1180879921479503852550 true .nil (.node 101585020509480983263414106239007089747910426059682632453492241470965481236117233132056348699870220350062226924897359563077315502225956496954297274380480584637726392260233842509381895864159720191968051995837156238267945783947078307283771964836233142752894997478203135862371796419502893952355283882224809512594233669698671378233562338288679042358005637910885349980677249385994369330693784057661969127943467613519964975166763447835822688995279338360148724566970729795693631362318583784354532157063292255235327567258240931538780622691406448599274333945936038943717296637130701979760221106497391438274576394789817007984397923671479191463766693113007661722248542058320162367549914218300508985955389243960764551319648839860137224356445043255868062024552853507948668824204091729226999325690203802548111966755778763891532269639646282498820227934409282792258001050768983790831 true .nil (.node 2382338266674960054023586487198627691212933272630863934392072930268828713404089524873694354807642553278147618294747632698026506715879806038713101250670759176268480814829244423148974161630851939210854543370305754713357899837515089711910522820889951790074708145342094627837949944293066436065346220499583900251029435886176402932410193730256374917010905199971101243231580047642940867356555006202385213788436149938990276156446987329813180881361867615448095684604862837681333102187888175488976796516264626829654072294260859488504977872892721922501842319238040480165699195785787067554810713456042831208204250215061611333984718366281622494233727165651651476220101065684040004390495492052136890713771557697876890854862354623816253705633497451986332465280837774105155258453862804262680566459812375317670050793567040406008949056665090316814244804236145470798614639350827563388057981419282608202560058614 true .nil .nil))) .nil) .nil)) .nil)) .nil))) .nil))) .nil))) .nil)) (.node 45948052810732674846144335075404262848987157630257745346164815033165685780 false (.node 1025 false (.node 113849354932158324716325058710927040187411127547938903341692745095942856688602867181089530302918488681302547553586741143167410103798399395936813760777848938645070051962804252987192725109089143850327663491430211595355521337455295506846628419831925501074175446874918986788823252923623546546367822897296877851067700834756703919362143717060160191479681234587199121088675375919412469975707559095136994688028048837584347017227303609632066662780629181987104248903809689125067367282017770425665941448792657984927271233752634461344916253842 true .nil (.node 2663696749600658880181032327577034109475396689290909039977611081135283609370054560736449857667407910955775322413209392910845502491350611156273079445941635270283075976484242193626255376638799658612267470488017340757693356648923818949943919905373849518203756496335932465879975709294630647337799152866820770434650798702555388143329903802075914570207194743973950017000331166094749741656199096502324228644133863851710635392116937259075438149991955955847223048434179368942963540622322325168874273917811036552631351465821512573016930093770839466848462567223866521 true .nil (.node 2344888913511888655474419725693514577220628304673909626298329921343672780294975264537378649541251164313480571774038176456555183739023836661258567522692873952596644654797633996593994266254792098527654762548483253723880439987690899814014036390530674505454574886567062112322882018320315747158047264856557613500258876875321486102058630210451181283934980072757586985589636988429577902228026560366868670007896386262906316286130028009607983566303693473830320411707440461094524320223353174338493207188601013152338364829544529094459156431173694362608740324941589370861020284091135225123314338824618945464687923949506663821306943553557488110560083295385060589383837925859518587509614810906452120047578657425433154979442461893 true .nil .nil))) (.node 2415959260072555944966 false (.node 62383538165464494861497338969708752661540687273254189457710101695156393348895872023 false (.node 111138759013551771161992971124931921279245184291110333460996896664174949444319892281283775400821557365090497720872312723981486260186927137644451066341485611 false (.node 815872733402181635262911180170641687019581337487813853013269341827978836482364077907802714373153893932020034188167919007907203354642168368894031780770143681111023176338109003483443377502774085391067975245007551731818105515167188032 false (.node 33557506 true .nil (.node 319720211447957622988713180828464978470190281741 false (.node 38449169441726842586402242098834105401161638025041035663391553810767088153234972488763992788231967558110974959785528892510639057763366347358469854261410866619746848194159181292002776280206292363394782904938305063112245282319929160651482368882762480652317994217076982400756168325579247554967259856868878364303416130342471119303438615874017906456919480822988296684645 false (.node 33557506 true .nil (.node 33670468160340089643965689947860392517678996623541923290856556467731796177777455752140268405393021724407496594463 true .nil .nil)) (.node 6943624194 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 16067906075651 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 22526217161299963792030319509444336278932551602413886624394496757362191827105379161385428263536641789513154035596878833403658644913117806665225336518790350336477767139147612969370260547665174604346913011140359786273968630502441826972608853000460894715513927 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 2664166402 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525257351478293437996954211735758322979476457772307390765604758168245838247101467 false (.node 33557506 true .nil (.node 19056809630868293225092481424120963093515 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068328660523900508437613930504576433663728509492823059 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666177275393814947524132261745509232304872464 true .nil (.node 1208592808987945358491152334847360275683848899361864251524439676158911094854505446305251578473832739217990092609447483445436084527677101101613907446825 true .nil .nil)) .nil) (.node 11538224441868152814518174899457773925494968356874344906878666018424584966020910429656660327061080157518575968054696625122952611733492993062 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 7509780329475 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525326112757566344534448615628201869503145278519479233865118391181452382429348891 false (.node 254369349490944695025337387525160903068029736930665759220130860536063542816555577379864 true .nil (.node 28475463699459 true .nil .nil)) (.node 11265 true (.node 1174558048723030635117523078901656025228638483481398407367074209126674281249108684039864485155846754289058846 false (.node 33557506 true .nil (.node 430533571248138029951258097210792269791340474684105144693881857160649706518664328439697675855654059345168994830163346927267815872213348955409114439566877511847654578416191865007760986356590819698681266724495348553980192930808897125914082627602867949458098752584 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil)))) .nil) .nil)
def atlas30Trie_1 : WordTrie := (.node 79262014798973390169418237960 false (.node 2060381946956649340964624663560 false (.node 19331705787858848616420698413037666123626547638786063713060017902062465076845742874192917988901188014851344218316649701018418864050813165759114128559550065365699604630837767713480601936636844245537045820308859431795821590400849410119019896529057154503327429015008222457049150893048295365639020996957591264343999325356041663557686406936458626557017190268699556196826411062517400320039586228610726985621243923795058 true .nil (.node 19056809630868293225092475511771901199371 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 67703388249882910177363975 false (.node 6793397023547536429167329716252705432482521941533225552425645002123636646728035151504637620364943529920669852929983099026870289988557402914725243568687945988199927239520747762935032447668303921109249376454686624943517742738525175012274886107242646870643925925090124775709097193034315274301824751502514610083913435263712583980174970836881804422078034129593183937469581024092529400339491252578859674568876937649161752488308375560597089839135419142726629391182174489103997184712235262212099704151666040531551290520854926142608 true .nil (.node 158912737996963576049321482275210165899322728463783687170873926883912884176839242257445350841584291579294657063637865683280979173050572989183886943033613660279587637576228996200867901045506480810911073881948298884114949024666873808671256986789362962308067649915068865190575285914834850031461973713404408482500705207089469231859654045853034300762321472061815301635218303021007146619031571499759111309392824694968958625115090762033883706311269645918015402224942708221604262867991745462174319693895154642176313867263588003053044213333452391407455057047 true .nil .nil)) .nil)) (.node 6793397023547536429167329716252705432482521941533225552425645002123636646728035151504637620364943529920669852929983099026870289988557402914725243568687945988199927239520747762935032447668303921109249376454686624943517742738525175012274886107242646870643925925090124775709097193034315274301824751502514610083913435263712583980174970836881804422078034129593183937469581024092529400339491252578859674568876937649161752488308375560597089839135419142726629391182174489103997184712235262212099704151666040531551290520854926142608 true .nil (.node 158912737996963576049321482275210165899322728463783687170873926883912884176839242257445350841584291579294657063637865683280979173050572989183886943033613660279587637576228996200867901045506480810911073881948298884114949024666873808671256986789362962308067649915068865190575285914834850031461973713404408482500705207089469231859654045853034300762321472061815301635218303021007146619031571499759111309392824694968958625115090762033883706311269645918015402224942708221604262867991745462174319693895154642176313867263588003053044213333452391407455057047 true .nil (.node 14542433674334137963912150123872141254546332279064279416572364576555386902551896398099909179575183469834751319280384331407369148996425750775628331875919737315968007228584421331221234712501253639016310118054573939662543624363217051638014590366981435386433465556490137701856695042736711682739782094397203901095034154784054136149423969106212027251163401919207506188696792999659076273921575046139166793404743090243277406030870001365630342232143791685944152472485138828136818132977061891159008125516520109170763516264724110034151282454789643872796418675858491122461007333139510534401159535893014512804 true .nil .nil)))) .nil)) (.node 609408438370831672061078535 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 45683079262113695190494860694981664071921697805 false (.node 316020438982304880615813599180679390529239861226772044957910227986 false (.node 62383538165464494861497338969708752661540687273254189457710101695156393348895996951 false (.node 111138759013551771161992971124931921279245184291110333460996896664174949444319892281283775400821557365090497720872312723981486260186927137644451066341663787 false (.node 815872733402181635262911180170641687019581337487813853013269341827978836482364077907802714373153893932020034188167919007907203354642168368894031780770143681111023176338109003483443377502774085391067975245007551731818105515167188032 false (.node 33557506 true .nil (.node 319720211447957622988713180828464978470190574605 false (.node 645070020744450651070069078576433134482055452059926864188423390858862563637864232198051080030609977827420378870913131903891773770132474096764078174432210574026682737472618522919089650252697491539824766069257410717727771346462432632948620422937784814599759889666651422365684799330601361347157591546818255995645101956639791942315559201259427204495532824375132418948712107111 true .nil (.node 8428852226 true .nil .nil)) .nil)) (.node 19401857954819 true (.node 1025 false (.node 33557506 true .nil (.node 430533571248138029951258097210792269791340474684105144693881857160649706518664328439697675855654059345168994830163346927267815872213348955409114439566877511847654578416191865007760986356590819698681266724495348553980192930808897125914082627602867949458098752584 true .nil .nil)) .nil) .nil)) (.node 3217992706 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525257351478293437996954211735758322979476457772307390765604758168245838247101467 false (.node 33557506 true .nil (.node 19056809630868293225092481424120963537931 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068328660523900508437613930504576433663728509492823059 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 8953401181187 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525326112757566344534448615628201869503145278519479233865118391181452382429641755 false (.node 254369349490944695025337387525160903068029736930665759220130860536063542816555577379864 true .nil (.node 34558958273539 true .nil .nil)) (.node 11265 true (.node 1018766710508675825336904924736013155717044637271587188282503084613377677653940533326775321 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258097210792269791340474684105144693881857160649706518664328439697675855654059345168994830163346927267815872213348955409114439566877511847654578416191865007760986356590819698681266724495348553980192930808897125914082627602867949458098752584 true .nil .nil)) (.node 664607387580350786976867129785315806683556230328692254021929575424200552980739686009736957097453005631304448274478523720288292906054376510718172507136694455255151162942234098488282190962069662759632094227741097540396686678054975225990209 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685725990763550920994679658770863676207402002 true .nil .nil)) (.node 48646784310144637506106094645061825104998511936003628206196998883087637869537863768830684034069795246018044563076909463573819450390438906623059093900235703099977322890905405374542576065913113152043152827158577505392162550041615275733593398171126734493935522075666893227554346732135535262903252266602306660137446444304651622468381982644214786349680674396366028758667890362680359324052692987448311410092687181817640483886196 true .nil .nil)) .nil) (.node 397932409861346213709344981946333991372857838857598326513363439249557303440296584621520145791017262804438200444115993366715215485168385522837464109440034249856388492972039037136932016787822715682805761166569145432486559678350186821489267226041016975621031652193114564298861444043691865970194593662426501141887517274619569622368240389984152822318428710513503633606085077093141792250427723751828919133959986418801 true .nil (.node 9370365329696054340757518910419080748204002030672316554719882503340578833607245168991113312616986967666167927602608292354211493932298875375455400249059268027667699473397710652023506999269400284943329514403563429642546598436526540846143188350299721509935335501723911354148835846923384232284143644639203878430647386767221905959189799890202941309185089065514485034562357216841158780476138030200951437212420927600292336215620423887590798456 true .nil (.node 157463844890069241477278331459228097454822263865344034438823839905869679630644571005482589912614746717384921208885262165515721943239052700119116511040517980204210708539117896900689795275851052612264613444237532221667928319823475109003018418706778413146325986128277356287032387353654318935276721109870841708019311869044817271437539742961657201659717938391814885767423291447568129913629886924543895467416587676444021615413897763909447307006837882 false (.node 157164307486321364509478672634523320994453434668406521198206856982873661197485956890428690535915370138777165691779967492840892904524576665062306048117802 true .nil (.node 19056809630868293225092475511772188263435 true (.node 4836884158379996202677255 true (.node 19705814087964809140046447824907659977738811538429722334194543538096991315395918175755963608568776396064286748707872 true .nil .nil) (.node 17517644178500397586314334186012298381897429227153782469876595116645360112689831905412381386214427 true .nil .nil)) .nil)) (.node 541225270870480102857409212064761027826398416382733207306784420260294136125797251872280604673380381045321694946189529839941048494487114171825905290214189192503307803300481734138052811065528941405476755983265928148548675148849563214544750780161184488080606100968910881374997546554104378699008968520455741352532384755771745200256864588111586841438935607634959349272094256523813037686377342127254406191214288884916051722128411185206968173900863024919010027407068179955926544545608802247758671591974294649646525996624987574406512192826576907636630209170584 true .nil .nil))))) (.node 164319658776170012732542634951689 false (.node 274104037195550196394205205008171881532162886669 false (.node 295997889796581033857194416480858597726270649082182457421147597201185008649434503007110495255239099157533 true .nil (.node 1514595330 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503407941942172682 true (.node 4836884158379996202677255 true (.node 19705814087964809139983870079718125892962317223279853062453395294547385778161046199612559078188434659606466226293792 true .nil .nil) (.node 902405784028742003861900806085667696002129795363925839880493873007043604 true (.node 4836884158379996202677255 true (.node 19705814087964809140046447824907659977738811538429722334194543538096991315395918175755963608568776396064286748707872 true .nil .nil) (.node 17517644178500397586314334186012298381897429227153782469876595116645360112689831905412381386214427 true .nil .nil)) (.node 80455378820639748 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640900359077856322011963240829703088965767394583678120291349 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971324403204351392224833349196109083879680610829330 true (.node 4836884158379996202677255 true (.node 12858643671374503870512972132544248344309885695771574987283473 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) (.node 50737292706674001767874394726648650600132816190724199781027010247339090143862555377107992 true .nil (.node 1193074946609718660464526085559508729038460036858557342194906078522588493861289672811778780983439320266974227870751 true .nil (.node 257925185433577283091110423127967850255497283300397381320551210865083197730011583608254892077667280268140637581371946256549667162443276160226564301836256377249467339426429752015983555358696399888496261953608499596347 true .nil .nil)))) .nil) (.node 463251415371085698598357123335129061152794679402173581426753579688431691465749 true .nil (.node 10290433992910100085349751358827000549986300324433647701949907848928862185974403263840745401245002380316 true .nil (.node 946361224123777921240422641427039125832582452727340439259864529883016895442264762419135990108967271379453822114361405554554491623865863787349090403369 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 4810989767569533906927774835853075198941903196999000220396835974130429647312870048830481126318575660972753554463 true .nil (.node 407117725205352415852302211025045851741235987021838328801201093222559772885154053530455880349779504218009092154036239023373852598397519286505806491070395431419474238674943104564745766831638499363267990302854955308601411108186909062696967864426957577808472384271327279930514982356239509065192107973361003466131879629985451050953053611675193977699449560071806493504285339290727 true .nil .nil)) .nil) (.node 3289168918850140453075022159407967061713585429897643643147856260313147371915747666422208552575747322122736637799278724152670576676523805526760259170859641067558658727817860704278516071176339754143497650721367988741154143864722439182067744176829123212082537628563924183497571609992309912152527051141526302865628595619846082523649415022123901965692394543807822040164 true .nil .nil)) (.node 17517644178500397586314334186012298381897429227153782469876595116645360112689831905412381386214427 true .nil .nil)) (.node 570933311845291764891325511690901093491794728141984539327595325315940904460539856994135126502670556927289850296496602576759307524707787260471489517355501452777403769522105450133127566401225840618393155346881138420354108 true .nil (.node 8973466798015269134727269208789680331207237633318192243283488932270948321265664971199793978361967900347540015273653680557758109836850182217571160243045045422640466539410070708335242143344357841155380263957581280465528978972438385192253525058 true .nil .nil)))))) (.node 1379297032247287099543401356657674754861978891018037190061742395433319807746968289869572919160772553559066256047014896012887075 false (.node 33557506 true .nil (.node 102554495816375929507658492347239846074347465346242826924518790576225587285862935964865802027631643 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092475511771901381643 true (.node 4836884158379996202677255 true (.node 19705814087964809139904604935803537042579767128254400514084148676358798777041516919021203354600973848628007306005536 true .nil .nil) (.node 17375801289396274651155289775836976561787034365415589931522193859910599858722029357976101943512091 true .nil (.node 13443987348403204 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139904604935803537042579767128254400514084148676358798777041516919021203354600973848628007306005536 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil)) (.node 10386436279732724761358252850164745 true (.node 4836884158379996202677255 true (.node 45683079262113693170336403433835323576130087949 true (.node 4836884158379996202677255 true (.node 19705814087964809139833683478321071428345792227127011776795035039076907521213801265355837304975607232535804198267936 false (.node 62383538165464494861497338969708752661540687273254189457710101695156393348896132119 false (.node 111138759013551771161992971124931921279245184291110333460996896664174949444319892281283775400821557365090497720872312723981486260186927137644451066341862443 false (.node 815872733402181635262911180170641687019581337487813853013269341827978836482364077907802714373153893932020034188167919007907203354642168368894031780770143681111023176338109003483443377502774085391067975245007551731818105515167188032 false (.node 33557506 true .nil (.node 319720211447957622988713180828464978470190937101 false (.node 645070020744450651070069078576433134482055452059926864188423390858862563637864232198051080030609977827420378870913131903891773770132474096764078174432210574026682737472618522919089650252697491539824766069257410717727771346462432632948620422937784814599759889666651422365684799330601361347157591546818255995645101956639791942315559201259427204495532824375132418948712107111 true .nil (.node 10249735170 true .nil .nil)) .nil)) (.node 23732384922627 true (.node 17213426691 true .nil .nil) .nil)) (.node 3948000258 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525257351478293437996954211735758322979476457772307390765604758168245838247101467 false (.node 33557506 true .nil (.node 19056809630868293225092481424120964092939 true .nil .nil)) (.node 11265 true (.node 215732242341683068328660523900508437613930504576433663728509492823059 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 11049899047939 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208481957819692775349940712396645204698856438383386091426341233808840350327745254134964874873779581378164131543323416552486035166799513565743878079835037806176139909008435 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil) .nil) .nil) .nil) .nil))) .nil)
def atlas30Trie_2 : WordTrie := (.node 79262014798973390169418237960 false (.node 10386436279732724761358252850164745 false (.node 1025 false (.node 4836884158380047780022279 false (.node 11153095522976976471252411451479211882195980 false (.node 1809693213965381325129650509451963872927251324961622640008782011715744171029 false (.node 3039999827873066487846470658371172178298104014149592456958694444265840046234753099858105556345756104726348330181463002811763762412605708665194631303824907415009761852601176949809 false (.node 4836884158379996219444231 true .nil (.node 664607387580350786976867129785315806683556230328692254021929575424200552980739686009736957097453005631304448274478523720288292906054376510718172507136694455255151162942234098488282190962069662759632094227741097540396686678054975225990209 true .nil .nil)) (.node 368612307235798563907685725990763550920994679658770863676207402002 true .nil .nil)) (.node 164319658776170012732542634951689 false (.node 274104037195550196394205205008171881532162944013 false (.node 295997889796581033857194416480858597726270649082182457421147597201185008649434503007110495255239099157533 true .nil (.node 1858614274 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503407941942371338 true (.node 4836884158379996202677255 true (.node 19705814087964809139983870079718125892962317223279853062453395294547385778161046199612559078188434659606466226293792 true .nil .nil) (.node 902405784028742003861900806085667696002129795363925839880493873007408148 true (.node 4836884158379996202677255 true (.node 19705814087964809140046447824907659977738811538429722334194543538096991315395918175755963608568776396064286748707872 true .nil .nil) (.node 17517644178500397586314334186012298381897429227153782469876595116645360112689831905412381386214427 true .nil .nil)) (.node 98052479801261060 true .nil .nil))) (.node 11265 true (.node 3619386427930762640900359077856322011963240829703088965767394583678120291349 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971324403204351392224833349196109083879680610829330 true (.node 4836884158379996202677255 true (.node 12858643671374503870512972132544248344309885695771574987283473 true .nil .nil) .nil) (.node 50737292706674001767874394726648650600132816190724199781027010247339090143862555377107992 true .nil (.node 1193074946609718660464526085559508729038460036858557342194906078522588493861289672811778780983439320266974227870751 true .nil (.node 257925185433577283091110423127967850255497283300397381320551210865083197730011583608254892077667280268140637581371946256549667162443276160226564301836256377249467339426429752015983555358696399888496261953608499596347 true .nil .nil)))) .nil) (.node 463251415371085698598357123335129061152794679402173581426753579688431691465749 true .nil (.node 10290433992910100085349751358827000549986300324433647701949907848928862185974403263840745401245002380316 true .nil (.node 946361224123777921240422641427039125832582452727340439259864529883016895442264762419135990108967271379453822114361405554554491623865863787349090403369 true (.node 4836884158379996202677255 true .nil .nil) (.node 570933311845291764891325511690901093491794728141984539327595325315940904460539856994135126502670556927289850296496602576759307524707787260471489517355501452777403769522105450133127566401225840618393155346881138420354108 true .nil (.node 8973466798015269134727269208789680331207237633318192243283488932270948321265664971199793978361967900347540015273653680557758109836850182217571160243045045422640466539410070708335242143344357841155380263957581280465528978972438385192253525058 true .nil .nil)))))) (.node 23140764238171701083053145935338847420066470042063304265527193283837858845889595566843938089101862558420551308053421351068705170132005 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092475511771901412363 true (.node 4836884158379996202677255 true (.node 19705814087964809139904604935803537042579767128254400514084148676358798777041516919021203354600973848628007306005536 true .nil .nil) (.node 17375801289396274651155289775836976561787034365415589931522193859910599858722029357976101943512091 true .nil (.node 16541311922715652 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139904604935803537042579767128254400514084148676358798777041516919021203354600973848628007306005536 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil)) (.node 18936622058727110742978895833707028325159542644052680996938183855704399117219665528280926472971982124046682693097528985263586576107625547013424186141991308524960335196461828782411056902356484444869235814260226419701091614245711965624568742746976866963108502512030587075293568899187704446556623466082288699802125265781132912911881553791016955990834272 true .nil (.node 443214784606586633633117024051545909562467216295687923837033237360243452733439036201005983782725308285643757527442776907871442423245470877302807470610962128677776927521032674518370251504306881929660155184916065099740988705621746397227895050102343806788095654208333963104723972078070822055278628695885456266985224488004596189792517532530616109626241421966082756596077237908583 true .nil .nil))) (.node 155788258506906115529450250078724172114162270962094547190425864213763336690001941886137812640955598166908343113078739748435304464605189473536338998220814884631970577335743443458261195744314625427475335496929654735246822866618826297291037871775798362724046327143558267301271145863145184888084582903420803592357844042931757712904772427250781 true .nil (.node 3624639190330449372982373836513291714360132410090701767228037899972469198008218623161696869777599584809700107584898230194972283849230972139266351871091387167744055482769420032538544954413303833422684647290414780663917879780379846274522501650413697319087692592786706345546851957831920315952301606761908765148680207557992955756239333336245982475371536504829291541604 true .nil (.node 60955793692754733666310574997012310669268885658051351984233483908248463572899129653243234004751594790680257037557434811229788145981610616439661199691899495433017401018505199298977513298759538993533242408343425717719570151603671887979257965572781465495751583811285252309599490360227121506584576534113536101974363303711717419125799285958459629606026899882032118125584974950 false (.node 157164307486321364509478672634523320994453104698173641474638338510849812295633610607030568916973535764395665416411938890354586254815303605059530061253674 true .nil (.node 19056809630868293225092475511772187687947 true (.node 4836884158379996202677255 true (.node 19705814087964809140046447824907659977738811538429722334194543538096991315395918175755963608568776396064286748707872 true .nil .nil) (.node 17517644178500397586314334186012298381897429227153782469876595116645360112689831905412381386214427 true .nil .nil)) .nil)) (.node 211001540577511374472408955144415025899855077856654095175983447693837276967590803040386895623504714972189117316276834056522297237174699712956227606951775430189177592352404673510232208677457741238297510319601902660786586329540952474422084516126103972351558813250598666873817540721077643764171376120186629217490912127182715420383256900742198431146296188619491762266587375900973425472130820026332491336630730511518217816637454786776694251866798891829162602722010004493795905723436164 true .nil .nil))))) (.node 164755413792780289920340188111881 false (.node 3192197941502294852693998930554323230360038801429911047184 true .nil (.node 3110366039043 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194380630535142196038269562538262085584837478521700205202453 true .nil (.node 11265 true (.node 187117892657617687225262153448379208180031287198734 false (.node 66919930955944872166554005128948213264688140 false (.node 50016327374373894268517569012435580146965109399618385155042656955090358855350778293212817996655746176983205736130256914371842702401604646 true .nil (.node 2415959260072556397574 false (.node 62383538165464494861497338969708752661540687273254189457710101695156393348896549911 false (.node 111138759013551771161992971124931921279245184291110333460996896664174949444319892281283775400821557365090497720872312723981486260186927137644451066342472747 false (.node 13688073076798816166039077658537772441731912328601950379795870614025835783093302325700034224424707479738589429902277821466164858636756261433302852296845346889034755810430543782986481968133581429808391891368144617035886428938751188685294658 true .nil (.node 35830654577667 true .nil .nil)) (.node 6012208130 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233809868804018844135546429331520099783942840461692467814400508521362919116063142878120990 true .nil .nil)) .nil) .nil)) (.node 16789687135235 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 19056809630868293225092475511771901199371 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 157164307508046609752978597013642913832225083384744148182287293946519377145378502151511054298923130563322325887765632751348448503665594173694146661846058 true .nil (.node 183319465614985956486029125305220714889073787427114855962796919169528913367769432839900567870257976621521937066567098580800641604179960826801394536156202 true .nil .nil))) (.node 121868646351708044498670153862574107221812856952833199710220098140377987357080750234869563431540974933707120170853344107581934627 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 2842382353052505376641437659498203267044049215516115895752613098501242245917042393536858407162559123640018001961302727635252824955442141356934179962817855305427959216885837281669123400050590365796091856113822520599688209503423957653729821415320791137861691294644388161374731217882903552521652825190524237568129829007813656979089458727371224572422396995232412752351351036197387837904048555135336161991837825036211678291129344041251362450802667227664087038801257413496895392792171456973773414220294239603245056009179439797684263469823033862498528233541149164043419 true (.node 4836884158379996202677255 true (.node 19705814087964809139983870079718125892962317223279853062453395294547385778161046199612559078188434659606466226293792 true .nil .nil) (.node 902405784028742003861900806085667696002129795363925839880493873008593940 true .nil .nil)) (.node 196033556418253021263053011732934829431819 true (.node 4836884158379996202677255 true (.node 766434888325602046876620892349559525766175302594212879 true (.node 4836884158379996202677255 true (.node 45683079262113693170336403433835323576130087949 true (.node 4836884158379996202677255 true (.node 187117892657617687225262153448379208180031287198734 false (.node 316020438982304880615813599180679390529239861226772044957910438930 false (.node 62383538165464494861497338969708752661540687273254189457710101695156393348896310295 false (.node 111138759013551771161992971124931921279245184291110333460996896664174949444319892281283775400821557365090497720872312723981486260186927137644451066342120491 false (.node 815872733402181635262911180170641687019581337487813853013269341827978836482364077907802714373153893932020034188167919007907203354642168368894031780770143681111023176338109003483443377502774085391067975245007551731818105515167188032 false (.node 33557506 true .nil (.node 378307309121522316082849689624071369474208448302398903347095952300428468715581948156867114135217060980243241989243166090223774676891136636270907695504284970040488397899793047857248994016149930084144263512378279758445412854324147645948323070269978517586248847055529611091057087357620061121916297316238917408608009330604372627419637210681604563609311512903356050301475680588026805262851380961399365171362193101382620286068 true .nil .nil)) (.node 28647312737283 true .nil .nil)) (.node 4761953282 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 430100999613400620627780041339248320657508152400552308424440098960879913270956398416424769372682266348573 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 13318371787779 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208481957819692775349940712396645204698856438383386091426341233808840350327745475153368307165519941504521323960853890636806747920882707586982633030206062128208760807623731 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685725990763550920994679658770863676207402002 true .nil .nil)) .nil) (.node 15009590646689234050386893277580908065848009434855527921988461835388727243240470 false (.node 295997889796581033857194416480858597726270649082182457421147597201185008649434503007110495255239099157533 true .nil (.node 2211060738 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503407941942627338 true (.node 4836884158379996202677255 true (.node 19705814087964809139983870079718125892962317223279853062453395294547385778161046199612559078188434659606466226293792 true .nil .nil) (.node 902405784028742003861900806085667696002129795363925839880493873007854612 true (.node 4836884158379996202677255 true .nil .nil) (.node 118184058498778116 true .nil .nil))) (.node 11265 true (.node 3619386427930762640900359077856322011963240829703088965767394583678120291349 true (.node 4836884158379996202677255 true (.node 215732242341683068328660523900508437613930504576433663728509492823059 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil) .nil) .nil) .nil))) .nil)
def atlas30Trie_3 : WordTrie := (.node 79262014798973390169418237960 false (.node 196033556418253021263053011732934829431819 false (.node 1025 false (.node 4836884158380047780022279 false (.node 187117892657617697447378774404933956805741502411790 false (.node 143378668057010575946585048799488398093509267425376847012047552289095268650287531008042687065574908888093 false (.node 9367722719092450410692612685830791055825223043544068998573503477268815141611928023345746694883192213349266938151302088093911714372395858160256040 false (.node 4836884158380047780022279 false (.node 50737292706674001767874394726648650600132816190724199781027010247339090143862555377107992 true .nil (.node 1193074946609718660464526085559508729038460036858557342194906078522588493861289672811778780983439320266974227870751 true .nil (.node 257925185433577283091110423127967850255497283300397381320551210865083197730011583608254892077667280268140637581371946256549667162443276160226564301836256377249467339426429752015983555358696399888496261953608499596347 true .nil .nil))) (.node 463251415371085698598357123335129061152794679402173581426753579688431691465749 true .nil (.node 10290433992910100085349751358827000549986300324433647701949907848928862185974403263840745401245002380316 true .nil (.node 946361224123777921240422641427039125832582452727340439259864529883016895442264762419135990108967271379453822114361405554554491623865863787349090403369 true .nil .nil)))) (.node 19056809630868293225092475511771901516811 true (.node 4836884158379996202677255 true (.node 19705814087964809139904604935803537042579767128254400514084148676358798777041516919021203354600973848628007306005536 true .nil .nil) (.node 17375801289396274651155289775836976561787034365415589931522193859910599858722029357976101943512091 true .nil (.node 25973851343707140 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139904604935803537042579767128254400514084148676358798777041516919021203354600973848628007306005536 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 164755413792780289920340188156937 false (.node 3192197941502294852693998930554323230360038801429911047184 true .nil (.node 4072774362115 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194380630535142196038269562538262085584837478521700205202453 true .nil (.node 11265 true (.node 187117892657617687225262153448379208180031287198734 false (.node 66919930955944872166554005128948213264688140 false (.node 50016327374373894268517569012435580146965109399618385155042656955090358855350778293212817996655746176983205736130256914371842702401604646 true .nil (.node 2415959260072557048838 false (.node 1046622094646241570622230939320021200493243003171836559436925241521604964995416389082694681 true .nil (.node 29747118056451 true .nil .nil)) .nil)) (.node 19056809630868293225092475511771901199371 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 157164307508046609752978597013642913832225083384744148182287293946519377145378502151511054298923130563322325887765632751348448503665594173694146661846058 true .nil (.node 183319465614985956486029125305220714889073787427114855962796919169528913367769432839900567870257976621521937066567098580800641604179960826801394536156202 true .nil .nil))) (.node 121868646351708044498670153862574107221812856952833199710220098140377987357080750234869563431540974933707120170853344107581934627 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 437582346946797965947656867047619719238782907496486265679065288671929148823548208572801174845200175561065719859863780542122457466526341991678843663431803046598728890965680911125915280114544912422097285083461419971160489973885821861518005229336713492930267132290142712906 true .nil (.node 10220773682873380319912141784965783045362075805214971954406631087317660933405300937097577090394134937413639250803781404068937800138637465527742809927785679305550022996133094572052948376262860681737773652267610420030970023172629158164370737564262986851645157808267452043706574205122211704484148305 true .nil .nil))) (.node 3633916801686764607601024274825037526871214889796415920293575092652316174234712630721176669961398056935857060258242256920762215827821820758849060559166550997724564645566927835601141837124691527844012842672528623585387925273915368559502549665862021177569326151 true .nil (.node 84230957083227916525346630568666420615317615528650105811622712070527998361946773550942858538492219579496034759468721556454705181827905184368984356225616933627706487759607197405437541624070793162573662969440898224173119505522794662501652007833856694376019755632017969795154865689736270 true .nil (.node 1418033617877744732315886587116656964765474657757914517387883504141661936911410413418488148890669287334246798761230491130588512636778641652701563238666276355439460968594264262540600605163771523003997859346250957930405690136931816413910189274070040357398882529991730449440451609687585363854416 false (.node 9367722719092450410692612685830791055825524074749459089392341332822538932280149547933462283360132086487170518996238125326117786417183941013275688 false (.node 33557506 true .nil (.node 139716131842842967511227142954423459990667512029034785199297458592643081524153140815274536266913186158782881702575069002526064959172847459693327802278160570554472495526084076964329091219130190807991555942371270411351479932160468604292112148632062720575605846179979538261441590040478933124832337 true .nil .nil)) (.node 19056809630868293225092475511772187288587 true (.node 1025 false (.node 1180879921479503852550 true (.node 19705814087964809140046447824907659977738811538429722334194543538096991315395918175755963608568776396064286748707872 true .nil .nil) (.node 124449938874172589191636880862291100822806230462678647224601839316124777666125980316863748775015922320732306919785970675105899984184861917260761193155893042758679737277625945302846711500766682983190081836408887433893136238466388824678579437123761800516789777515208691491998159632817784780098605517642260975003032709473751594535834810130100604343114683780343599870094443446680838125231496330294892407305732262171539236870730842070445877559764140237616582677918240784267245649486722864071613488830487164895312004911646355198475008350492039420594968332320239540722969709774490435995888519582101402634935476420762575330434784841321456321555257578068735073357535093601738202535587608729291380383095230397611391226182122676072327882686602381527697934427162908200914096475785589741322164827368614151386836429750446395561496385174745673966603402890350570556119000082241417434182668913510018475497526493257367473942113910517134765429797533811694870332962579082725900581638162146517880685284907104582109897884347994085240864367004004088619215351740475222856960151816588581 true .nil (.node 2912593694591046190413444024261347932745143010493736687885224501083963141242966888061384435737152140305868712675280206506224254293977930704336927768307424549418571798843749866364405083696978081955291824880786797999444050654900432240353938388556707825351240447014333757713246054485331218574490042666588141818567587694565094972392489768366518376446491939085018852391938858835947253630464619769609566747030144044370761281461924651222610439161168157560427545757826535575629965992618026837412758325307722421644214023974144546082161257667262204281916592686520523194710227837383141202399669700338545432999491087249707658374650133456845738017528679476425268086269245650610088083514373747906697098293906376448744273910291013067924892062372333953377676935293766545542082069377602942431677889542997793963485123356122582828192833396950109397345624924401179852512236094082881854537781985881224895193947376128597210075259760784719455012076859468031083862538472892038683415673366519913533228418408066618349983520555207842111731300843609677610210610135178495037952546277348001144216275974021938531022124 true .nil .nil))) (.node 1044132958561205720085760008455055855625714613625632671706473536291441924136270994270585881 false (.node 33557506 true .nil (.node 8327730407884297818614670214320627450386733533682512354808894311943237872371264744715364948923181662486963373576108753831748065899184194784958827631363902721075564356212858972807472420879017758845779653928951645574061866531400001304871568002227706943488469492195817128505801560488215631 false (.node 51759807264781423624658432726002933163445743715939754963982195109674580270086306425178265481852141557241853559931361058552453090312785901722426597461890784510500190886965628328442686928018831565530044352581357024185844698739030056253633241411291070630089590913100693456474951977966542225672882861317754866096318818213912610078056878210312364709297507799906135016134160398824297265278762942935506881647 true .nil (.node 9435786242 true .nil .nil)) .nil)) .nil)) .nil)) (.node 4886647711193447282726396743543705798214870326927441231664608048874287863712032073536993793659415460338385344362745278526388671280230110026041274354141363802458701165800304294687098786652731973074470573500615481225923752004384642255505416327053799062786035604333815437520084248132507308950784660409257610094317609247164453300257396623463388673002056656608015766639279871389256347489678360883878693998 true .nil (.node 662793681733057487103333257518935072463341811850216567103665534854999563622408076556803375554257213869160609889496472941910186469690333391904241916351252257759613862721441116841569997045362969949470102124763755097017284416655903126394553386004592217867077941630519156330993585920337878048346511867463737270995783369821547214086160767570819581225260472274585958273949138896484671524030094360859118101827050577476255261174203745123651419304731741554314641222814325122167967742158359685 false (.node 2894823629510621897739588750181739171086706064221733962118292888725671680132721299444685893396169878013828606855856792160217280309185865003833998028532188035409157170737561548562526621655641692954280452146298148238885569316136133483543506115609529879585298978287956471268745094386242532755764468326012286734511365888148980640785476394690070896417978141653874607784891282271914924343108380396653 true .nil (.node 8697373698 true .nil .nil)) .nil)))))) (.node 2764801778369292948329520263128420637707 false (.node 53569084407762707145528517767117206733274483552439026282517236754 true .nil (.node 3350976510979 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 91077429329889854604026714732699555554585832735369600631011056866393329708918901783 true .nil (.node 11265 true (.node 45683079262113693170336403433835323576130087949 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 45683079262113695190494860694981664071921697805 false (.node 316020438982304880615813599180679390529239861226772044957911251986 false (.node 1046622094646241570622230939320021200493243003171836559436925241521604964995416457818952729 true .nil (.node 29781494576131 true .nil .nil)) (.node 368612307235798563907685725990763550920994679658770863676207402002 true .nil .nil)) (.node 30395647443471414680231875233143041676713563270971669097167064894830905897883385098979235568605023870913565 true .nil .nil)) .nil) (.node 354678531952706139901614523007081495809559400598130659545590801025486160879483538277979675167770 true .nil .nil)) (.node 164319658776170012732542634951689 false (.node 274104037195550196394205205008171881532163783693 false (.node 17642849075590433708262110738805448873416820113788989628621792626451552429761558950371175721600027 false (.node 33557506 true .nil (.node 118237283592712261735154813691107474697559198262042245283095340120962752741969375957029794356549979724384020476202016 true .nil .nil)) (.node 6045768706 true (.node 17213426691 true .nil .nil) .nil)) (.node 19056809630868293225092475511771902411787 true (.node 4836884158379996202677255 true (.node 1174558048723030635112798508155556740914569325939083130007037441513466762127966697157693109190522065676928030 false (.node 33557506 true .nil (.node 118237283592712261735154813691107474697559198262042245283095340120962752741969375957029794356549979724384020476202016 true .nil .nil)) .nil) (.node 1035678463542239347169118510236559901344003341520761843414437404865658274812819323419100185 false (.node 33557506 true .nil (.node 118237283592712261735154813691107474697559198262042245283095340120962752741969375957029794356549979724384020476202016 true .nil .nil)) (.node 101571948070812676 true .nil .nil))) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 3517256950110170864184014520457645453958298371085 true (.node 4836884158379996202677255 true (.node 12858643671374503870512972132544248344309885695771574987283473 true (.node 4836884158379996202677255 true (.node 766434888325602046876620892349559525766175302594212879 true (.node 4836884158379996202677255 true (.node 45683079262113693170336403433835323576130087949 true (.node 4836884158379996202677255 true (.node 187117892657617687225262153448379208180031287198734 false (.node 316020438982304880615813599180679390529239861226772044957910574098 false (.node 62383538165464494861497338969708752661540687273254189457710101695156393348896508951 false (.node 111138759013551771161992971124931921279245184291110333460996896664174949444319892281283775400821557365090497720872312723981486260186927137644451066342413355 false (.node 13688073076798816166039077658537772441731912328601950379795870614025835783093302325700034224424707479738589429902277821466164858636756261433302852296845346889034755810430543782986481968133581429808391891368144617035886428938751188685294658 true .nil (.node 34730807311363 true .nil .nil)) (.node 5819210754 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233809868804018844135546429331520099783942840461692467814400508521362919116063142878120990 true .nil .nil)) .nil) .nil)) (.node 16308482978819 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 368612307235798563907685725990763550920994679658770863676207402002 true .nil .nil)) .nil) (.node 164319658776170012732542634951689 false (.node 274104037195550196394205205008171881532163126285 false (.node 295997889796581033857194416480858597726270649082182457421147597201185008649434503007110495255239099157533 true .nil (.node 2790034434 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503407941942979594 true (.node 4836884158379996202677255 true (.node 19705814087964809139983870079718125892962317223279853062453395294547385778161046199612559078188434659606466226293792 true .nil .nil) (.node 902405784028742003861900806085667696002129795363925839880493873008499732 true .nil .nil)) (.node 11265 true (.node 3619386427930762640900359077856322011963240829703088965767394583678120291349 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971324403204351392224833349196109083879680610829330 true .nil (.node 50737292706674001767874394726648650600132816190724199781027010247339090143862555377107992 true .nil .nil)) .nil) (.node 463251415371085698598357123335129061152794679402173581426753579688431691465749 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092475511771901754379 true (.node 4836884158379996202677255 true (.node 19705814087964809139904604935803537042579767128254400514084148676358798777041516919021203354600973848628007306005536 true .nil .nil) (.node 17375801289396274651155289775836976561787034365415589931522193859910599858722029357976101943512091 true .nil (.node 46949786268634116 true (.node 17213426691 true .nil .nil) .nil))) .nil)) .nil)) .nil) .nil) .nil) .nil) .nil) .nil) .nil)) .nil)
def atlas30Trie_4 : WordTrie := (.node 79262014798973390169418237960 false (.node 3517256950110170864184014520457645453958298371085 false (.node 1025 false (.node 4836884158380047780022279 false (.node 3139317302581666177275393814947524132261745509232304872464 false (.node 7412503404402201907731048486715244023510021428989918158474260180754838352704534 false (.node 15099536109469141312854000564769610024824204611594749731879912898628903561068202788575272163822886728720600518630514620752659842292716578979648962990734802063419154377775 true (.node 19705814087964809139904604935803537042579767128254400514084148676358798777041516919021203354600973848628007306005536 true .nil .nil) (.node 164755413792780289920340188261385 false (.node 3192197941502294852693998930554323230360038801429911047184 true .nil (.node 6375640433667 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194380630535142196038269562538262085584837478521700205202453 true .nil (.node 11265 true (.node 187117892657617687225262153448379208180031287198734 false (.node 12451839294968080334219143816688321242309033996779416342461229630197175782764644509531256561987572643282337079790080513112911733452745075104216171981168723424007105760896790082620466 true .nil (.node 19056809630868293225092475511771901199371 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 157164307508046609752978597013642913832225083384744148182287293946519377145378502151511054298923130563322325887765632751348448503665594173694146661846058 true .nil (.node 183319465614985956486029125305220714889073787427114855962796919169528913367769432839900567870257976621521937066567098580800641604179960826801394536156202 true .nil .nil))) (.node 121868646351708044498670153862574107221812856952833199710220098140377987357080750234869563431540974933707120170853344107581934627 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 2764801778369292948329520263128420697099 false (.node 53569084407762707145528517767117206733274483552439026282517236754 true .nil (.node 4725794001923 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 91077429329889854604026714732699555554585832735369600631011056866393329708918901783 true .nil (.node 11265 true (.node 45683079262113693170336403433835323576130087949 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 4810989767569533694163428249264525805922591894341034689141830637338507592006043809095932351581410951208500202527 true .nil (.node 30395647443471414680231875233143041676713563270971669097167064894830905897883385098979235568605023870913565 true .nil .nil)) .nil) (.node 354678531952706139901614523007081495809559400598130659545590801025486160879483538277979675167770 true .nil .nil)) (.node 164319658776170012732542634951689 false (.node 274104037195550196394205205008171881532164721677 false (.node 17642849075590433708262110738805448873416820113788989628621792626451552429761558950371175721600027 false (.node 33557506 true .nil (.node 118237283592712261735154813691107474697559198262042245283095340120962752741969375957029794356549979724384020476202016 true .nil .nil)) (.node 10702846978 true .nil .nil)) (.node 19056809630868293225092475511771903349771 true (.node 4836884158379996202677255 true (.node 19705814087964809139904604935803537042579767128254400514084148676358798777041516919021203354600973848628007306005536 true .nil .nil) (.node 17375801289396274651155289775836976561787034365415589931522193859910599858722029357976101943512091 true .nil .nil)) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 608027143016127321207956959814733862566692796377492257640168406774055009907343388555743186008577234262473655361811796110511564428538228513692153408581405723332914119209157104450700338 true .nil (.node 14289749267962241905210217481043162766130327265646095671628223598933953459854097429908279671265491279985202513149895456198791098572355910639790599946487003794284343717831832713111450487699097233587542492722233 true .nil (.node 47634690086846137114110083218972551840638182498017128099144136309355694165918684220172051582235119672129660514633406822641765350010692637181284849150597588908330824848896546601983551837214795320196598130026206125767148775499469777427712700273680477872477535539257350382498805236306409756663374624829798030941476491411172947843458651844742017119866970970826526997305256182857096246676535114354612298434507275716297778269700759176613650619413903911865847022718 true .nil (.node 1111785699773196914563168445817627883254892294060299242093371784175004196348525588291533116126328452139254647890726499370551455840142840282768584770721912329608002962982499341996653871501660092916643753320710003330233432443244145697644115283941082828634473376970298828656964878564087633264415663177874964895386026490208469524008673909013720784996513408996668599068996711767051198210725436693383667498815530010008892476178515567725922875268972906751637979264420188791934032147784938629 true .nil .nil))))) (.node 5102994380597115807105930279468776233121236180521624291321348140994417379855937964768679816206462877936530997708561903125466765377447959739361904427616143157504134154060847 true .nil (.node 117394023394615954188674908623029982113548998234775155144284345383155713283033183273978498399545220973756600443068135858502510185337588765684192870002854591021051633500141253318574294113954123756598 true .nil (.node 1979342654221839785343399396551639863604192533533685221211636459013038804116149951446353270622442238463812322238500065857726005570616213790227177008454397645023468554651277675874003785091788003243095753784 false (.node 274104037195550196394205205008171881532171568141 false (.node 705665838801956625391533271644626978750245187173433645833726933698823795196585175683700676532177075433436225738902326479954291345186816404644261249590040826613951948899656086091240413143445503668931360562461344268759649928994165582410223675974941263043910920512048554831890737143490351287657130487928821357761961485697364930494146233899400143457616629556294217133193448750385523112198036779436109334980707037996119590465226763515978344337655448016445078368955953804227634368005026391580016955666109473995060184531764991990550140141437063693336836902589773078432042101728644844335289417833604646319641820696090288802120808167066596270647633176015813832155610784231588750073277895284029097063322076031196884680160074644590409725672903198080400763954357673207660114042511063057979332556859399342599695279025142281093827876025810530830976311871261826350705032357092746687751732764745211440267901746576208602572437053514391943461312759294246916272811191176039629209108037268828051612189782471007675361636711654895992599062284842419398608300031834714201132680243865563336049755752288983980651147507308565150034271012772330420470643006848864339536345218007497957137010446619437786254036248634122672979506791247063911880297393885143175802714176545370245671220357194413977358194547755186355869018313577308964281304861528246751717561023372071678938421860656567477674339271264996823521165314344077564420731626779576264101816513063318181911753165393797225330969151312157664480784949874000445721752547973070641402558309651237751219701430432107538197571533121664580426008359193328651484171020980659247310068602649351894317267680326133296054256045670813734482510346365925932928461 true .nil (.node 17647020925269966735766788515575311279890653521062735007379012537640074021263412138184042786849819 false (.node 33557506 true .nil (.node 16745106196933008329492584707218294895019187972886042199067465409644094631067706867300388391844789055921101067007076835195372300711082990899750324884300781798480999645788951352233416950285698264486967 false (.node 6990815354093718825175624783708465698338662388873519750415840486891286519711107997343531164452761365488141424699960051726043325603413832222393910072103165080948635624909766797379128235539287130634025581453691690221809006486576393315040295163758383797180572708246949888884975865870201621116092561976807052798196853226999088218 true .nil (.node 5374487554 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil)) (.node 19056809630868293225092475511772187020299 true (.node 1025 false (.node 1180879921479503852550 true (.node 19705814087964809140046447824907659977738811538429722334194543538096991315395918175755963608568776396064286748707872 true .nil .nil) (.node 5073944143640850052843281870636050208702294275515075211206059942147895005808289395692534266588351108787451830594269015279728908772535230845536695919161561522260044931565932511660413098159823914195142969616731090370045544471581228378786344817837166152593464860755610672289420916516932368227689525681825911333663306778259644892190403767213289507627796787971887310139658578056613380857900844974080239833109453318385878113087567555402944384753156849259791974835235821438795454857942194945967763025051266233128969763476191607004426590613622687079397084678291511554631906920084490357864290691060249132313820126041132561501557972086260706261102748502075483266683239473524773791204244142241105399537050485953 true .nil (.node 118452961703591300483291232675424332593570859864323100049088749861646261819677380307410136911565273364881235819590361509983541325415819504530622167381684944778903104345831505539157577640033176240661336582563708582228929618102403024501480205659404211743980818129977736455346123345243587480369564062694702221405087879440171537637447851880938276033164613664582632100682492492173858446602789869957550515852555589874498718688377766451920277084151621471976553237686105172496850605334134742167473758532844546815974233383550220698448580002457546902573205362856569754807448543071886262338119971678672848710267243008548117582440862829499815378163599684171013745179185899151953389748923010995542126103132780753110838736392625944705119432 true .nil (.node 196779246660508828329248154340747300083489482690446873202529757910279423524932203553784004267914349115811079027036196956819762070863017501436556194063411277796566310402764611277378264050634264171231015553657795890014042499357006561441803538317920992049623897784974317465919595234161693770151029224906992449480174880828173290028811025454593984473148294262679005581623049851420484103781806213921563212754814334660139106032358332163623690684391878854593547065266304588085210941547209722321594838438521964604823300292936713475474306550541291716913040875393674968792891833566142102542629964427719421201099751423631134414911171037238445052108779831048516902360275184890793218900557502800709940016004504713775387781070106590082107131846388702398250629767299429412259790537980644986872222925020172640453057552813798533669681011088682495681250200281706640397358658329827526108934983095541058124564908332623292009842976621145392431777196091156591302330403558760381734144809727124949204431205074263321222258664636523945999251714875500124137449977560060463647207372645275715828372599653519137971430549239165307016451019423878452 true .nil .nil)))) (.node 1044132958561205720085760008455055855625714613625632671706473536291441924136270994270585881 false (.node 33557506 true .nil (.node 16745106196933008329492584707218294895019187972886042199067465409644094631067706867300388391844789055921101067007076835195372300711082990899750324884300781798480999645788951352233416950285698021473335 false (.node 101062448718276300688814627308128707168510987109203870957216786671243561917839310649481505825248379798281539149630782398560682079716205238769052482511020083799587763983757864205581299054814286301650477203497396970010783503910540986915433766585834689450147468549652035651627139928084767937211180035953146757235346519 true .nil (.node 6566030338 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil)) .nil)) (.node 6811554889206912425656431321289087214600795675633468116644676281218212785124821690560043666837977552840516883780769317860470509404032376595522488795911474077816590675821988661039360944516174107950659248714653465478167158966575807713238809686605458932248756003851654520001678249491114435181660736607121532782644310 true .nil (.node 908059119650459073135442816227936973227661714445515377928517822400295101883213619868697865992671058573377946019542497167058231596282310689901825555338224468998007486111680676504924162607181403330820075415098961663871446635094806779377846222746709688783155187532633992927871595410644008790647084900323009649859451643239643604312185251571599537841228646349164811412339512026669549790545159958711405 false (.node 111138759013551771161992971124931921279245184291110333460996896664174949444319892281283775400821557365090497720872312723981486260186927137644451066342462507 false (.node 13688073076798816166039077658537772441731912328601950379795870614025835783093302325700034224424707479738589429902277821466164858636756261433302852296845346889034755810430543782986481968133581429808391891368144617035886428938751188685294658 true .nil (.node 35693182059523 true .nil .nil)) (.node 5978643458 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233809868804018844135546429331520099783942840461692467814400508521362919116063142878120990 true .nil .nil)) .nil) .nil)) (.node 1624295134819343419510356663437568243628170342266422766890446688673890722178733459446863642740555636466857149392854439551311956183017194680461509087495944858170467365966566377718334844740221496751662757465540152683614402036565037396462665851480018508229337394704157346973758154401401120851076614816366630795694607357599035700919092106257666351662349494510832618753973599046356660582200778000285802602631395087165303489408535389151984186388139187588617445610573024452377336079888843909 true .nil .nil))))))) (.node 46474879613679880568958616158441945425600779277 false (.node 53633365068083937052549255914334908983447307465713147730062214162 false (.node 33557506 true .nil (.node 206212958211 false (.node 608027143016127321207956959814733862566692796377492257640168406774055009907343388555743186008577234262473655361811796110511564428538228513692153408581405723332914119209157104450700338 true .nil (.node 14289749267962241905210217481043162766130327265646095671628223598933953459854097429908279671265491279985202513149895456198791098572355910639790599946487003794284343717831832713111450487699097233587542492722233 true .nil .nil)) .nil)) (.node 3729051112451 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 91077429329889854604090995393020785461606570882587302881183880779667451156463879191 false (.node 33557506 true .nil (.node 206212958211 false (.node 608027143016127321207956959814733862566692796377492257640168406774055009907343388555743186008577234262473655361811796110511564428538228513692153408581405723332914119209157104450700338 true .nil (.node 14289749267962241905210217481043162766130327265646095671628223598933953459854097429908279671265491279985202513149895456198791098572355910639790599946487003794284343717831832713111450487699097233587542492722233 true .nil .nil)) .nil)) (.node 11265 true (.node 766434888325602046876620892349559525766175302594212879 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 11153095522976976471252411451479211882195980 true (.node 4836884158379996202677255 true (.node 19705814087964809139833683478321071428345792227127064368663288532760199393340611349516229059794039231354522495355936 true .nil .nil) (.node 164319658776170012732542634951689 false (.node 274104037195550196394205205008171881532164725773 false (.node 295997889796581033857194416480858597726270649082182457421147597201185008649434503007110495255239099157533 true .nil (.node 10728018946 true .nil .nil)) (.node 19056809630868293225092475511771903353867 true (.node 4836884158379996202677255 true (.node 19705814087964809139904604935803537042579767128254400514084148676358798777041516919021203354600973848628007306005536 true .nil .nil) (.node 17375801289396274651155289775836976561787034365415589931522193859910599858722029357976101943512091 true .nil .nil)) .nil)) .nil)) (.node 9685565222630456364144689641237144113532466207314455006342506747923038001720882887853096952608026031081816247465332968481 true .nil .nil)) .nil) (.node 108053318018105507730128131643496435875271403012033622615652999781587382016537470491501605935958021334575877150 true .nil .nil)) (.node 164755413792780289920340189156361 false (.node 190269824355977466863036091956753923318388390626318 false (.node 33557506 true .nil (.node 33280836646719863722044973946399880346942104655384227103091936860805052968686378872991873592466750599506254120628742232870448270372 true .nil .nil)) (.node 24832215411715 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 66672257283829004677126020792127216355301891299451530255 true (.node 4836884158379996202677255 true (.node 215732242341683068328660523900508437613930504576433663728509492823059 true (.node 4836884158379996202677255 true (.node 12858643671374503870512972132544248344309885695771574987283473 true (.node 4836884158379996202677255 true (.node 766434888325602046876620892349559525766175302594212879 true (.node 4836884158379996202677255 true (.node 45683079262113693170336403433835323576130087949 true (.node 4836884158379996202677255 true (.node 187117892657617687225262153448379208180031287198734 false (.node 316020438982304880615813599180679390529239861226772044957911260178 false (.node 1046622094646241570622230939320021200493243003171836559436925241521604964995416767148895257 true .nil (.node 29953368787971 true .nil .nil)) (.node 368612307235798563907685725990763550920994679658770863676207402002 true .nil .nil)) .nil) (.node 164319658776170012732542634951689 false (.node 274104037195550196394205205008171881532163791885 false (.node 295997889796581033857194416480858597726270649082182457421147597201185008649434503007110495255239099157533 true .nil (.node 6079333378 true (.node 17213426691 true .nil .nil) .nil)) (.node 19056809630868293225092475511771902419979 true (.node 4836884158379996202677255 true (.node 19705814087964809139904604935803537042579767128254400514084148676358798777041516919021203354600973848628007306005536 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil)) .nil)
def atlas30Trie_5 : WordTrie := (.node 121468684239472812518778769878112901704190704357129756754016918373711646585524513815 false (.node 1025 false (.node 4836884158380047780022279 false (.node 52669004477949971324403204351392224833349196109083879680610829330 false (.node 124361170716391092281615870368094779475136707700570590249985569165920116371513199975448 false (.node 7412503404402201907731048486715244023510021428989918158474260180754838352704534 false (.node 780627720518577790783603203803444110800024612593196095050353342996034948058870687864620699695276926825682292711681869674073834712912587685798952 false (.node 17375801289396274651155289775836976561787034365415589931522193859910599858722029357976101943512091 true .nil (.node 102135069898445828 true .nil .nil)) (.node 164755413792780289920340188623881 false (.node 3192197941502294852693998930554323230360038801429911047184 true .nil (.node 13868270267395 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194380630535142196038269562538262085584837478521700205202453 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) (.node 2764801778369292948329520263128420918283 false (.node 53569084407762707145528517767117206733274483552439026282517236754 true .nil (.node 9400203650051 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 91077429329889854604026714732699555554585832735369600631011056866393329708918901783 true .nil (.node 11265 true (.node 45683079262113693170336403433835323576130087949 true (.node 1025 false (.node 1180879921479503852550 true (.node 1204666938830388028624972173627811555364554837725131604450812550660935418455187606830828734760989375386881054 true .nil .nil) (.node 354678531952706139901614523007081495809559400598130659545590801025486160879483538277979675167770 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 46474879613679880568958616158441945425600904205 false (.node 899818550554098918061022217114074264355635901970682073507163460165700628 true .nil (.node 6444376691715 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346901429113363714610179033146716477819295044303558729236221444297032993817 true .nil (.node 11265 true (.node 766434888325602046876620892349559525766175302594212879 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 11153095522976976471252411451479211882195980 true (.node 4836884158379996202677255 true .nil .nil) (.node 9685565222630456364144689641237144113532466207314455006342506747923038001720882887853096952608026031081816247465332968481 true .nil .nil)) .nil) (.node 108053318018105507730128131643496435875271403012033622615652999781587382016537470491501605935958021334575877150 true .nil .nil)) (.node 1034186493833011837584244260662977617580859524487235963186733369306922374467623839596547097 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 50737292706674001767874394726648650600132816190724199781027010247339090143862555377107992 true .nil (.node 1193074946609718660464526085559508729038460036858557342194906078522588493861289672811778780983439320266974227870751 true .nil (.node 641227827844483696122347731646103920496274385975856786744754547791272674034790884346894165193582371503882380360738437424982895725443038905459565997291358701974027805255812404727780402 true .nil (.node 15012275793573850948385432143094257686090811852298007334754031117105576405047076346078426942202628216077210542497385642383441186972400084337069518195845493069200772104395843156293672597286058552264713272570937 true .nil (.node 220209769728542530694311356277370911971490801519680244659389964594998079205697579046640407069052063069739638320729686486687080789082440491790079002111402448241130525783423297341878131712488695577654 true .nil (.node 115398059794741402209981873900801518097639314036923580200169234779829116766610951233189036378848681765734350215522629100537894763616454851579915998319490342032250727122308106238579248452059447182480616147951895782392331745320535355716864313353787123572892856500620361 true .nil (.node 5208524409575393396680340560259947861047729578709316705196205195123992184930305045394437218257859207733186350143134344456215334726484900189068725998898715165486713143008537621962119122619038426773871042926630204142740583485 true .nil (.node 39432008731865383851253448757069759348524134322141740664002864911951105996972244999591243379546553324896759306181073270064126186122053709125340948027379581612285820106079152719685085496088704858864364068276318777504463286579357670587767198034088359364709686254508054928456987708493 true .nil .nil))))))))) (.node 463251415371085698598357123335129061152794679402173581426753579688431691465749 true .nil (.node 10290433992910100085349751358827000549986300324433647701949907848928862185974403263840745401245002380316 true .nil (.node 173819105124182134327475954391728763372926798858347545098870870647340994040882122846608556818646723102452483102 false (.node 274104037195550196394205205008171881532171385869 false (.node 1025 false (.node 137109482338722802283353998305251556984008726995453249268322546267999139743491223134322322809600636819570862149038786350591722849876467315888708654720612684559966424112103678404875219117091428849020511375260759769484698929605991617992987848819351333516731538015755810743014918967386069879336145111885673717318910367744385449202736578171997 true .nil (.node 3211683675344984689305093974329933790514297596221166698210958422954666284293830543407626311002198848413417599872413634730872481792858762524263401831549373961798268554065790291250401816065661833032409197602826173731009456904121464543996612939682348536796008522237111675388924535755781205078609956527119101722556421491276621019921244807831164222345750629271277155428 true .nil (.node 47111991364065955207220322930865408034000829260030000777530342430389535661825985325219845076325188240638048682754183786347208067073297388790537504921281172396487932041888998510483940619339803718860749715396330193282082519712729831321656959063511818228262512071843860420429771433563894241559241997886131604381366919148384163758433124912865681173706620001 true .nil (.node 24699515357629830500100609810064508132135092393319998461468839069588667884331656629844651498615867272993245905420611997686923032564389214479989975206215773895995803550267566713181429180209139764942736959919614718152756513707248349349192501972337899821151259734183253010102776356099051492420453359778185361852555022500960857230853311053641411027933285849114457371578302261131647519724806772020325365267338645882248861060212 true .nil (.node 1114834430742813956454094317280713486755801811765068132672178873111801107024769118361395126784470570356052115352631835372996263813244631976439440231102018843537233042410481526448804800478855623702940380133684542375816914391903163075564277598374813773324029450116719329443754029378168877953492349196471041982645391975001589638862266116552602079445017613969129688804806565954597992 true .nil (.node 317208466651118628070511700846636728638201805604444516454589589804111465455704213212561825836678274172709962985042388287123084570742984757143400470947970388877821707938846183204838196508667767388878607540978193024741123179046314456267924689890489343121202907888631519976756332515518861881956903393950559653418150252994965840671183567243661964177413044242968425753825055757626358559692015275116 true .nil (.node 8442994084538988374726157579320736912695849199728179150539132965779937147445415490442196006042279905693046948368955319046304081076237602689728277211457702578281804823195518666513575248138519464877963825682840697436790565638821958194236667139192013152123943463509453232385340679755293668110946988554063220017962061077244815011385178660095920401277386817802489418566194246048394985251474397949663135951389651052487016447214489110531017848 true .nil (.node 221498908914885404004514406375843306473398338908925188302210972164228874708594484287520426294982754037744179870958297262340589133571040704226261496345827934544281330049433126990671242299142311149507090130023562764350353738250395525413775247243263386845447502837292388214985076271509479200291249849432813059049099012873519134240344510053271798961521376013353795471461018421180922384865780371369013478812029869144373820289046270338926288360721117792039735829963718777041290875762371965086944527978693661371582913832355723384233023543293379943014208867192051793473952942744348271771677800576123612852704522999466794739906224348418040935390420498307661437844117971376780001412282 false (.node 33557506 true .nil (.node 3197722919960796932318161557237082878120454986866293025317019130156646226244934245693701266322838650169398952344034670760553193419766455949959840984222072375975179315817400671715608661256928124008476478925805118572500872813936091274965378206372066854288510930598980611324329977938147438540816728742450098028799423356680584201052010940639395369646909731978274431326032642224235355600435824060810305867841260850998457251090981382159979024718674848747523000723474494084851746781407212314525110701491792922777519667582620632506281013222403087316662328279760675784900357634393599263515401042985268418078586044336386874731243239528511133543558383277815207937233073498702141154875401214889376474303 true .nil .nil)) .nil)))))))) (.node 17647020925269966735766788515575311279890653521062735007379012537640074021263412138184042786849819 false (.node 33557506 true .nil (.node 206212958211 false (.node 17711622319979992009099725164382830204009824424133557399251432401481263688016916128599561245398883636252 true .nil (.node 421129357997920196193575144572781190784338611239429999930379654074760163077759023435322487248724771065231325206268764165926564899 true .nil .nil)) (.node 2006916294118171313045364019147181064944207467051859098127875117524373303519335731991545462929786688730141 false (.node 818715062859228301765719598023713484480217719481856220197640779128901861867116239095270624326472591140643410605376006346477980518751299333603084058857838673658433316933197632020800372759103260592474589497765888307006853382877533248 true (.node 17213426691 true .nil .nil) (.node 3738223618 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 215732242341683068328660523900508437613930504576433663728509492823059 true .nil .nil) .nil)) .nil) .nil)) .nil))) .nil)) (.node 19056809630868293225092475511772186838027 true (.node 1025 false (.node 1180879921479503852550 true (.node 19705814087964809140046447824907659977738811538429722334194543538096991315395918175755963608568776396064286748707872 true .nil .nil) (.node 224809481033647381132118214677623480112496384632121587396623230499014669250486319703153369665322149567678789041949630546277215088370616729039341222080469794683817958141695831115400957436352509304085020664965792773085870334654763515875106586374435555721274230356217933866621761100652108635344963146860651535874826042958376871593601492603187935435838060670260332080861280976565329540792259720344059550499825490784354771522073956497195089560062788351019556285352590039152958844070191800756554179850166761491358034447413807285324525560666464767741463805203082876052610370396628609592136636232782254521500471421183405404453880662522185930481113537861594303906156259412631805828987191948235346802402318833693425586864728275300590889894322633370753391184942617695778335657185152600601535841972116321936247027259479754408898637648416094088675000095568644388093871100087326553453489450084771094707824364584708908200064643513815437085221593788063417535770315437031352065263775644845620336259460833116999955663520258063309710127452501440144159170391931677310456499412940908178331548787924685773391073389048213199704948975742354355721830186957366996481161029923095711011856034139154512477511389344333484367563160898520637689339223866558865339096538752735189380404611652637209643825458291979701127580603689427179073111785916277689245493098874616117911795797364 true .nil (.node 166662905772635304025565046383274302596430104011564070292666125190672611830986428905220008018195109330136096454513931700983951872468441217825853945582402608934884337068094146669601211703938196493773547760989194716541395703425815370313895643101672599031438238353452812255763886758736151279509589841787586979520905918950416081863045302811185945193501480254400210285361552721182051093981639700333864911944958056166468135356904638240894321551953001347320891360316182655120800714015326057099571807372760392807399435348628147619116929464434582916099714501030407257950721448803492406245393612659674252698567086078189562615030690296872392237881454214383032093871182681977645514734006519213721770313184195151325063700436301652784910904065638733645194672383844825550564712361297090912978191771151616767409672225804540398776582102476897864729843092093989413878651566252505215116054464695923692356365610350379465499142309354829899197612202589421301656612206333985456463592592093687581745664426685714325055265471914396771465488553435359263321863278027081998185055797354577070519882636868960140532256771774674710515486570667336550398277073407019324609712569282401357330827396574198846546750430817196608752184279305923951282094240588197823409480923477334730673657490853312248488899031818440929953658265540289996971618761404628018490660028365669457637918868756284568923824173403007631101219233151891191194483391224716842810435940392485703674054324415469700353909004182901112224144331437909010698585368363599329897964613627967655522864802115749658612826883145369670944826342881749819942768887565848345405751976885436767105436982694040535532706896454955262583868157734517313157144110520415776859997577005380876254488928658922084178304691059809076440735511452964767113307046874103783502530050861782796340718 true .nil .nil))) (.node 1044132958561205720085760008455055855625714613625632671706473536291441924136270994270585881 false (.node 33557506 true .nil (.node 2006916294118171313045364019147181064944207467051859098127875117524373303519335731991545462929786546299933 false (.node 11866989146678161752687760880509412546897210375548294638061203048766716225905333856617630810483590544810881312289632588889252494988221351050977701871303285878500588135452969932423655856372039951513422593262219259883293757 true .nil (.node 4577354754 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) .nil)) .nil)) (.node 570933311845291764891325511690901093491794728141984539327595325315940904460539856994135126502670556927289850296496602576759307524707787260471489517355501452777403769522105450133127566401225840618393155346881138420354108 true .nil (.node 75013288504255774789911317932744519156494933337115292672731593982311634562530705132532958391518912385685206041680682578775341917373195453037083989889393616134352933424500823874839676137302353214031357085221385054244737977223953620371405982188901383093964070484348231221254384148081319351057813538110547 false (.node 111138759013551771161992971124931921279245184291110333460996896664174949444319892281283775400821557365090497720872312723981486260186927137644451066341905451 false (.node 815872733402181635262911180170641687019581337487813853013269341827978836482364077907802714373153893932020034188167919007907203354642168368894031780770143681111023176338109003483443377502774085391067975245007551731818105515167188032 false (.node 33557506 true .nil (.node 319720211447957622988713180828464978470191006733 false (.node 645070020744450651070069078576433134482055452059926864188423390858862563637864232198051080030609977827420378870913131903891773770132474096764078174432210574026682737472618522919089650252697491539824766069257410717727771346462432632948620422937784814599759889666651422365684799330601361347157591546818255995645101956639791942315559201259427204495532824375132418948712107111 true .nil (.node 10610543618 true .nil .nil)) .nil)) (.node 24557261982723 true (.node 17213426691 true .nil .nil) .nil)) (.node 4082260994 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525257351478293437996954211735758322979476457772307390765604758168245838247101467 false (.node 33557506 true .nil (.node 19056809630868293225092481424120964191243 true .nil .nil)) (.node 11265 true (.node 215732242341683068328660523900508437613930504576433663728509492823059 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 22153593122935629419546328826585285761891198336658510673476474711252888847101961232930319628765246864766507595144943592553404400563427553661824729278231723649947324690481367437591383108498200054373630613918777 true .nil (.node 527097710437958507593670314759144530585810784836736897350892396085556266842158993768864333968680820203212915880677768361695778878131901264663705822347311909546134049750145278338531778215368205241427126733750168218306644115419660563520 true .nil .nil)))))))) (.node 780654454900595689038871237050949107588782751219964943 false (.node 900897369669951617893525365130731059272998851814848725068826914706162708 false (.node 33557506 true .nil (.node 206212958211 false (.node 50737292706674001767874394726648650600132816190724199781027010247339090143862555377107992 true .nil (.node 1193074946609718660464526085559508729038460036858557342194906078522588493861289672811778780983439320266974227870751 true .nil (.node 641227827844483696122347731646103920496274385975856786744754547791272674034790884346894165193582371503882380360738437424982895725443038905459565997291358701974027805255812404727780402 true .nil (.node 15012275793573850948385432143094257686090811852298007334754031117105576405047076346078426942202628216077210542497385642383441186972400084337069518195845493069200772104395843156293672597286058552264713272570937 true .nil (.node 220209769728542530694311356277370911971490801519680244659389964594998079205697579046640407069052063069739638320729686486687080789082440491790079002111402448241130525783423297341878131712488695577654 true .nil .nil))))) .nil)) (.node 4794530259971 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346902507932479567310011536294733134614212407253402895887783107751573455897 false (.node 33557506 true .nil (.node 206212958211 false (.node 50737292706674001767874394726648650600132816190724199781027010247339090143862555377107992 true .nil (.node 1193074946609718660464526085559508729038460036858557342194906078522588493861289672811778780983439320266974227870751 true .nil (.node 641227827844483696122347731646103920496274385975856786744754547791272674034790884346894165193582371503882380360738437424982895725443038905459565997291358701974027805255812404727780402 true .nil (.node 15012275793573850948385432143094257686090811852298007334754031117105576405047076346078426942202628216077210542497385642383441186972400084337069518195845493069200772104395843156293672597286058552264713272570937 true .nil (.node 220209769728542530694311356277370911971490801519680244659389964594998079205697579046640407069052063069739638320729686486687080789082440491790079002111402448241130525783423297341878131712488695577654 true .nil .nil))))) .nil)) (.node 11265 true (.node 12858643671374503870512972132544248344309885695771574987283473 true (.node 4836884158379996202677255 true (.node 766434888325602046876620892349559525766175302594212879 true (.node 4836884158379996202677255 true (.node 45683079262113693170336403433835323576130087949 true (.node 4836884158379996202677255 true .nil .nil) .nil) (.node 1034186493833011837584244260675833121934931446691571659925462670127099998417886182278958105 true .nil .nil)) .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil)
def atlas30Trie_6 : WordTrie := (.node 68748838915 false (.node 576601524159907845 false (.node 12405754478102210113354113678282134398896138393155535790023051640933686017509746029694609687268523701791165605907401073545000807079377906887130762006504777196916539192105096916928518396536052789 false (.node 1025 false (.node 219727169452661507593530024042338279782501182483491315042133786398877848682873800956962527153920102439171389015545295078663231416152262042673260966644906200108 true .nil (.node 32728404559665678413613648257061075415686847648152733178679655045480879973798611829493830673184704306723556700939144900119586 true .nil (.node 644358102787717193471185007895334759702602555879588480087677877302853252760184323494615840480238356023827836423851035339201107091799865095115616743876391343333275059817059324909148593500580783542629644089670225855547 true .nil .nil))) (.node 2764801778369292948329520263128422241291 false (.node 3192966247067612835498363838620019360379843923594893591568 false (.node 33557506 true .nil (.node 9367722720478258510093766124110584579920893937303009822048960756197565361391158717566925239629525513082043425551179161907639705301485836061117480 true .nil .nil)) (.node 36346210075651 true .nil .nil)) .nil)) (.node 3486488995027803244814288290824 false (.node 66919930955944872166554005128948213264690188 false (.node 1025 false (.node 14750870366631605963478856405607909374147198251409671357988984352425038314619904591248247380253204389121041137328753919189919758112318452038934917265921057145523733156889999163729782140104837549842076357639651543556660501921911256140921418102095619071538539166300391318930533745741 false (.node 1025 false (.node 202711001538972357385973791854142904331857925445237018346309713970833596517040149297568419831049100553434253998540824991434019655382409466660375333399286093950999649982394856598373247627159031274300396512829364501105649046998809943034087687461050526335631485548093314282516778099230505041766843190082354361916762946768172078536986364301323426196431450871448946519064311901524580163209019622018774193429797273757507016404591320781985045732770172461934593195912313219390369725946204941213489969630318820363829331721065498232617298165844764101006971684047976518545405568495627627348894167417409552637497211619125526645585135227877592142363824 true .nil (.node 4716646441931616243390813459524401097987318364698520716149902777694605379533848046244442264938672463013911282494015876524186390511664063470413287254828635022103074879907906133866966318963630873493258624014738714949966205739329986379062205531954360219710024773544923676509290123707212624910592241537321870484675923145429576490813924305582093081352690620915986991902473420631291440990248470622248048333758764436704117514836177044057662914156082649551662316805384480161549971090078041537336189143761619860299705437535522480953793238356340774592866483187285052445299841787674047383685525446039092281493898548536500349652286785392608999646005773889964714037713372722359 true .nil (.node 15737353358774887208457679104409001031506391559732478173896220449284366332782032843124946443234447698362489083468984406343379262515098261930551594809961842879500958395094786421546495569377734450261640807013813572208543939844387429116325294011699427019319588024809880613424287047603612965410914379801241613456909435368072498569306586694591265515110066517473748960702055407027061358032999679641001205917926233438743089314804993020686024201351253515831576487907198392382936898399760800458816444165312704225906466294362403198958220323565061353944337692116417319033133744476172864215541167179064485991298839201705189783707957894054126524397186213582675361857784960436685608921635002770073583883870181240835784354816948931388347252230275886486840740849261177861390505504463758481774883603497142869279832386305283010734162397373464629101347238743727239098538550059252129080960997883231078859386088548846172424872019064125862351356692723546950599544529058677600911449036688651 true .nil .nil))) (.node 524466773831028559226301536638638299305053559477121679590959654801824213014998266129755581302948083017528733822671252137598039306426758134284641968074605564979138824132969233457 false (.node 15755593665285333661308879411989275289025760467752986900834500528847377400320665278757090362083139782606445270228564558319880452480157724990291790377631558956322094124761234754124971035150402800993276236355394117138056206896066362406064902089740434963469383 false (.node 6946560324089486640902477981271830409895842553335077429177379781173584967657703336697998019699778117764150149006143715254972414140329738598222555705236255219461887341902231952857427936785254487380820501394834149433902517926628581905906610665895228067124047126700093319370129542888871590572835522770500123294209532054147695706 false (.node 33557506 true .nil (.node 1037720416986078872551991318704113946641129315169935673497634002569940487737746067331744595701424611815914547512118918799088446136907590135876909729145172166546997508798911991254136689834899441802118937666539949035357262518093973899945758977267486042740504821389853198648270963826282148265240456649212605262403439485373754705226729840028821831277256586214364920146924904329669526163591716791691439934432795469787223277382705070013661557776623105444197812607399597924705259254570881355554965472812607002439067039676675864171281207477451194257557144831798157495555143714137082655560124996063303707492565691842340392829268571644185208980381588142790589164407909152338141839646800362799261491545625615773874428334076598067137736 true .nil .nil)) (.node 1629185 true (.node 17213426691 true .nil .nil) .nil)) (.node 4510227458 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525210306524923116346602506908577461779718226370307119334848959899422209064569883 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) (.node 738726684059444359034304404223527434169174217592871253170535969228059513274387236317684985372945362309739073294397582150913913987058609817582943045139473901114501485857437289011898687292226192332867777084464645359748197104936462352961070621528445733587773438731392831880409453886908906296905750345987200842539211297442960562715475183818778417485196008942051837254450994574920588164880436340418632018208262180735570723354131001450390253483225360359591266760844062403050783177822255590591057580770667442552048279470726970958985089645771737955426719371997688999808809376939040680091762738787101397899992346203505341873277228705486465039236723529252723747054013582184669141328548012503076467016069571747921588151732384483741049099130058 false (.node 7997874497709741775890308551452921812669514943024377803993970191851941774694245613280251030335901384612333460286077171258857578485334112525592698092499702672368818354840318369221570061469961032545483263841839837515977347766682595188412732611281933558684505634937247558976541877846792305107490191657565868767298013992522742547332616304923073631 false (.node 3557704409330724065656809263063344484137286459267819995887130250929185160885044904922453408971666878264032967369093251295430034995163340160151998644743350388178392757402081799923791632547381918738691338345576165157282647479029037294156404645980184696487014269745135844621966082366686494581766755240115008505583578472914668304405730836496861817054834424501676223142732618721159795470911879347621779598589097413746 true .nil (.node 2329601 true .nil .nil)) (.node 6498903042 true (.node 17213426691 true .nil .nil) .nil)) (.node 130940114685878745501948630190216944032825621724866190661917600948019492059694147674782407926857914187018539559374350324325247917535261842093342856705536116616302409113760926471809626794512991014920034978530555098918894498651335556405388795361338894388521763625686464571445008159874593014567947788476054322030086225927458511222372460041717416002324021820414290967754013364991025639197266119727314010965861940294528093424196673208717682539052040205791043693613184164510991639801488814412053077352404291147584855661308074184425089584421390893794206097354666208253691950205670136001027834869516584731439760145935783284892156094084415530585823986241060177075480440936895783485968545753382786398627125949728280703374554268818137125971560885839746863017036926779140104637192808033914988250268530830279818791520324423525182114351878706356664033154116170181006766025076151180371886836724737443270216171422233791996807310717648297729460237463380355820991322066318306478432908622422541119197559067927826 true .nil .nil))) (.node 2415959260072555951110 false (.node 62383538165464494861497338969708752661540687273254189457710101695156393348895884311 false (.node 111138759013551771161992971124931921279245184291110333460996896664174949444319892281283775400821557365090497720872312723981486260186927137644451066341501995 false (.node 815872733402181635262911180170641687019581337487813853013269341827978836482364077907802714373153893932020034188167919007907203354642168368894031780770143681111023176338109003483443377502774085391067975245007551731818105515167188032 false (.node 33557506 true .nil (.node 319720211447957622988713180828464978470190308365 false (.node 38449169441726842586402242098834105401161638025041035663391553810767088153234972488763992788231967558110974959785528892510639057763366347358469854261410866619746848194159181292002776280206292363394782904938305063112245282319929160651482368882762480652317994217076982400756168325579247554967259856868878364303416130342471119303438615874017906456919480822988296684645 false (.node 33557506 true .nil (.node 33670468160340089643965689947860392517678996623541923290856556467731796177777455752140268405393021724407664415775 true .nil .nil)) (.node 7052710914 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 16411587372035 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 22526217161299963792030319509444336278932551602413886624394496757362191827105379161385428263536641789513154035596878833403658644913117806665225336518790350336477767139147612969370260547665174604346913011140359786273968630502441826972608853000460894715513927 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 2731291650 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525257351478293437996954211735758322979476457772307390765604758168245838247101467 false (.node 33557506 true .nil (.node 19056809630868293225092481424120963128331 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068328660523900508437613930504576433663728509492823059 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666177275393814947524132261745509232304872464 true .nil (.node 1208592808987945358491152334847360275683848899361864251524439676158911094854505446305251578473832739217990092609447483445436084527677101101613907446825 true .nil .nil)) .nil) (.node 11538224441868152814518174899457773925494968356874344906878666018424584966020910429656660327061080157518575968054696625122952611733492993062 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 7715989107715 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525326112757566344534448615628201869503145278519479233865118391181452382429375515 false (.node 254369349490944695025337387525160903068029736930665759220130860536063542816555577379864 true .nil (.node 28922282945539 true .nil .nil)) (.node 11265 true (.node 1018766710508675825336904924736013155717044637271587188282503084613377677653940533326775321 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258097210792269791340474684105144693881857160649706518664328439697675855654059345168994830163346927267815872213348955409114439566877511847654578416191865007760986356590819698681266724495348553980192930808897125914082627602867949458098752584 true .nil .nil)) (.node 664607387580350786976867129785315806683556230328692254021929575424200552980739686009736957097453005631304448274478523720288292906054376510718172507136694455255151162942234098488282190962069662759632094227741097540396686678054975225990209 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 19056809630868293225092475511772186412043 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 67703388249882910177363975 false (.node 883414745777278465730883063541370451987299052596173610093273100486437452649144949076868791973441458854930929916950512886928325096182317203260735187362129588168918543373476449837382934264240751558767666114940389310261510958301446984112259652871148122450533044650904503852107 false (.node 524466773831028559226301536638638299305053559477121679590959654801824213014998266129755581302948083017528733822671252137598039306426758134284641968074605564979138824132969679921 false (.node 12164946212952196703701593809097708884446895800922091565269731282168457337722203854430394007194820520399683010807833107904732036252919159032644860608570178041201712637898724296678010176753091889125003578957329608486572505796693230963454905755316785065528340678760668742480148282848951614038690787695344785044479402146736605499306527209581910355517198732505556815345112367568508233296408872091935098909817400174777697454752165577083815986704852713150255907718680056764603441125973922116882777904900010728335373642331091781396491722973535587880067249032840319038705091659959455 true .nil (.node 6717064194 true (.node 17213426691 true .nil .nil) .nil)) (.node 18680110451715 true (.node 17213426691 true .nil .nil) .nil)) (.node 87687221775946291225262379598269114144771355759799790791478664941973591322220351472896061579214128259241322632260077563508609494291873675952305169903217757938131605251846453709082307437755161321169972327266428961789360356087555105523789213660449595242028620037531264564245063327136103963620134162541951034389481380207580925834513851428904841967310127186503086672923249323527213413032383028107308741061951962629563576825308995442487217621569484430429270677140607 false (.node 4431711648496109315530494577745560734964344265259534081755660176840659806063320668466558833118858318919855509131217724470279653986067250886061901552385422027367303308549184156666704617042215961209709295538551920811089657222478482936943866664493902448744577304387409101899 true .nil (.node 26825726344195 true .nil .nil)) .nil)) .nil)) (.node 894956846040493511888980712378761643010688415453148482279712085457105800785457110838561163941489171308800917478287103150623613419006119512653713724145330967096399570601871758235076255769057386577915029187055470802410326090147946439661059070456307080418102941211214406225139996314216792211379475534434780098843253243098588525981021164157321934158138969331194918172470659048370448903906777170399280437646868805708127049513395885922410903594507179203708 false (.node 939106563644727090675168002366380410732374219164430314352184565594636046905557231828992984419056164181616620435033116240494278221139772235768544100381824908037310488507821247227488221833133864461974873325561342298256997329914418856425959382241057861 false (.node 6948129619519992694705765378092244371590978316886837952940091974908937069563386508871450491722761097078085118163895910109105027381287044709532562077150706648046988556532500391836093825340125925957404388224253064398280535891920063886855470874735788694569418030668059366361110070540504272736089909071314793760537229221282450522 true .nil (.node 33355964652547 true .nil .nil)) (.node 5617820674 true (.node 1025 false (.node 33557506 true .nil (.node 489969798368694168223965709180872108955456555026988163221152334062199778939995055761966373862228626460 true .nil .nil)) .nil) .nil)) (.node 44178657259667054699159060978067607683856887843171471621591876232326422983006211218692693279320361313731818576243593877945765283027728503175367430208181261729318245731774880516355800158196704493947235851758162619160984105139581201373800950160998161557247767159892686630387913916814040971668802775426232823040606291237292281175744920663714015209414780814897333673477378677126631446319978699069995562266969350743894008816494038308580172764224744250251554386439752071938603195858279841339603929267352820526028564493250623796711452089023538104769546421027844478268750363221542497366998681829033282782171907836610591881413838527800279919059745691429491657301866821047154867733012653875130633448748708949357930076163307685669274824 false (.node 183049632529648935710024851085524628170324822890850696755349557641840384874284152531676310166517454194400297954672516582482498665094080538028204230504220944046585519808354032678448954937590926806721137857035212810412051068524865602172318992203190441853292351134712129307163226742597252421241322889323245495707268338063588195903790063666955990552921694543804579084009743096284257547164407088490646772305375046801454386458844073046801721543883378204719732978287818106020324304609243321970742115879017115136306657550148905691359857835627511120158953159496224203459260554502926593747338479054239632894923203888366816595405261623751343462498509381677971555225557068855291494659830048946669750258402499224313443833977755552263111493095897039899853 true .nil (.node 7975719938 true .nil .nil)) .nil))) .nil)) (.node 495465585246812640038942426476660596649065614935121259157102012965385969707969229004939107335495018589807085357087 false (.node 270351117585358937925540255320178181896542048238083679842798735554967800287026670025659628803017045433444851474054542442599844009341274599357808862336725426824283250379782154443715125326109686012533815 false (.node 524466773831028559226301536638638299305053559477121679590959654801824213014998266129755581302948083017528733822671252137598039306426758134284641968074605564979138824132969407537 false (.node 939106563644727090675168002366380410732374219164430314352184565594636046905557231828992984419056164181616620435033116240494278221139772235768544100381824908037310488507821247227488221833133864461974873325561342298256997329914418856425959382241035333 false (.node 6948129619519992694705765378092244371590978316886837952940091974908937069563386508871450491722761097078085118163895910109105027381287044709532562077150706648046988556532500391836093825340125925957404388224253064398280535891920063886855470874735788694569418030668059366361110070540504272736089909071314793760537229221282450522 true .nil (.node 33081011217411 true .nil .nil)) (.node 5500357634 true (.node 1025 false (.node 33557506 true .nil (.node 489969798368694168223965709180872108955456555026988163221152334062199778939995055761966373862228626460 true .nil .nil)) .nil) .nil)) (.node 15208660894723 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 24149981277122086749900829531982071432340218993857200611046937587261591590084698378911405012564919114667136544739302738369073471604150168769005008323415428731591593233187256429469419912370445067862892965155484264373519677627476270615034152243781272342991611738545662560345837000751484602583692044663146773082212024094636958691118509349796999735259189267034871061117932771837962735854828651 false (.node 264150598555571396084457312687966867385169521883698349103668938686887014273603002337608267850807804996958703346921069888489225744370654278162831160568322064123588997635196695129078901829851625037772017451438422251408675743489175017889968554049366858526741105216585 false (.node 183049632529648935710024851085524628170324822890850696755349557641840384874284152531676310166517454194400297954672516582482498665094080538028204230504220944046585519808354032678448954937590926806721137857035212810412051068524865602172318992203190441853292351134712129307163226742597252421241322889323245495707268338063588195903790055016543643789822099537484704111612387400802477669936651473048920875937350832890700338257578170612632799093291959183192345414835549845325281550716408228434386085343906963661763390153420903577892516305178859807453582628892494995410525938347639060611434790641104818480255337651355113187677818348562955076696816500100105496248474575790311518191496311667809616103913031355796911146295843109403882644314082590592205 true .nil (.node 7858256898 true .nil .nil)) (.node 21910798552067 true (.node 17213426691 true .nil .nil) .nil)) (.node 563302599682130863605466574230731311778730116595317109051776749064989324617517393516451934934697585031303708534718952110248265623340441959745364876800641591313338400746877632219397920940483822509025755030224249436718776676005307273029485820470789244335888606457480316064548418920881952555773031221979628605218068179584435215301331403961872083923088821825302839788498486209868259567531335022872465847471145838603266489003130482010306745380356270948328120205419568012156281790451388408050829336652838321792661769505571963200532748499775593855663030779051092886085274572573854 true .nil (.node 4645003895487485519666048542901682958786650609334394415206237594555829634176998560521799775472522000105100303374973346737005288088812868739816206103496297134081833376579693557000863955424099051660690008313969272747388676554496269945414100501099730608660185242797775264736641426451927846468101242822819866852895818816836141327213022223509017770192295261541649932915305123873626682682174148982745239830344204530695646374825009194401064494129799245679746542152639122105974403733459332333528637565618750120695781185854632443024 true (.node 4836884158379996202677255 true .nil .nil) .nil)))) .nil))) (.node 59780985334390952182971641513090398815005855700197049359 false (.node 1046622094646241570622230939320021200493243003171836559436925241521604964995386452872778777 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525257351478293437996954211735758322979476457772307390765604758168245838247101467 false (.node 33557506 true .nil (.node 19056809630868293225092481424120962415627 true (.node 4836884158379996202677255 true .nil (.node 113397505947646980 true .nil .nil)) .nil)) (.node 11265 true (.node 215732242341683068328660523900508437613930504576433663728509492823059 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666177275393814947524132261745509232304872464 true (.node 4836884158379996202677255 true (.node 766434888325602046876620892349559525766175302594212879 true .nil .nil) .nil) (.node 1208592808987945358491152334847360275683848899361864251524439676158911094854505446305251578473832739217990092609447483445436084527677101101613907446825 true .nil (.node 608027143016127321207956959814733862566692796377492257640168406774055009907343388555743186008577234262473655361811796110511564428538228513692153408581405723332914119209157104450700338 true .nil (.node 14289749267962241905210217481043162766130327265646095671628223598933953459854097429908279671265491279985202513149895456198791098572355910639790599946487003794284343717831832713111450487699097233587542492722233 true .nil .nil)))) .nil) (.node 11538224441868152814518174899457773925494968356874344906878666018424584966020910429656660327061080157518575968054696625122952611733492993062 true .nil (.node 5102994380597115807105930279468776233121236180521624291321348140994417379855937964768679816206462877936530997708561903125466765377447959739361904427616143157504134154060847 true .nil (.node 117394023394615954188674908623029982113548998234775155144284345383155713283033183273978498399545220973756600443068135858502510185337588765684192870002854591021051633500141253318574294113954123756598 true .nil .nil)))) (.node 82114004631359069229693854680502589478960439238574543869990168183330146467845592990385954150145723468197070544092269601 true .nil .nil)) .nil) .nil)) .nil)) .nil) (.node 5103877002243 true (.node 1025 false (.node 33557506 true .nil (.node 243673365867769583266527926752050863074646214340156553530447835671097625319626921869916626566923154116655759734365196718277871905190579521500388978789091517648118722182631790257417358412852 true .nil .nil)) .nil) .nil)) .nil)) .nil)
def atlas30Trie_7 : WordTrie := (.node 324657212798447629907742486001673 false (.node 2972910300163 false (.node 2785411385191695799966936069357862664203 false (.node 25636017299497164525326112757566344534448615628201869503145278519479233865118391181452382428867611 false (.node 23235076297988271781507683806565191592357032452280252481138762527256937184625833067798254077159330071079264075852690106551571783142437 true .nil (.node 18851959487491 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233809868804018844135546429331520099783942840461692467814400508521362919116063142878120990 true .nil .nil)) .nil) .nil)) (.node 11265 true .nil .nil)) (.node 3900916935683 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503407941941826570 true (.node 4836884158379996202677255 true .nil (.node 52158860547658756 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 11265 true (.node 3619386427930762640900359077856322011963240829703088965767394583678120291349 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971324403204351392224833349196109083879680610829330 true (.node 4836884158379996202677255 true (.node 12858643671374503870512972132544248344309885695771574987283473 true (.node 4836884158379996202677255 true (.node 766434888325602046876620892349559525766175302594212879 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) .nil) (.node 82114004631359069229693854680502589478959715538016810643768770864673842168421510052981793896620476858297021087032020001 true .nil .nil)) (.node 50737292706674001767874394726648650600132816190724199781027010247339090143862555377107992 true .nil (.node 1193074946609718660464526085559508729038460036858557342194906078522588493861289672811778780983439320266974227870751 true .nil .nil))) .nil) (.node 463251415371085698598357123335129061152794679402173581426753579688431691465749 true .nil (.node 10290433992910100085349751358827000549986300324433647701949907848928862185974403263840745401245002380316 true .nil .nil))) (.node 780654454900595689038871237050949107588782751221091343 false (.node 900897369669951617893525365130731059272998851814848725068826914706162708 false (.node 33557506 true .nil (.node 206212958211 false (.node 50737292706674001767874394726648650600132816190724199781027010247339090143862555377107992 true .nil (.node 1193074946609718660464526085559508729038460036858557342194906078522588493861289672811778780983439320266974227870751 true .nil .nil)) .nil)) (.node 27788042363907 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 846249254610161901785580551 false (.node 33557506 true .nil (.node 206212958211 false (.node 6498073289706107524748885029896 true .nil (.node 148682940865390415485282084390395958368573046950891369487 true .nil (.node 1314509489204149658304739156996186772000878977724839503583551867030194776012598126027067412731091984529238820569245661430218441813028 true .nil (.node 30361510942463037059424605348593858674514938399411956731102714604629971568597787150854046367719460343166433437850684644650971606744260474574981114468560286763 true .nil (.node 15965891160429230419058275165411859174804506211546297373770769376086429696521946050814935107384982926696474566892386832099820838144165338742931722838292034040939472551747426008912600166620328938784187825974003991581053163832382 true .nil (.node 59188570798779729648000221530241379822221010936276143417196742738351910151015684116102790872682841275239755630411505394158630568399450668564586111789962778675346779288475658315504738395064594802159212275100255290 true .nil (.node 370591434785409044978711042451030155140420994004987778786809258016020421174476488698178076745908522458613563011075989179275865603590218340945290596108165651187955754745528982995822792361789404012361990418901820643034952105093039649940893706690207167557 true .nil (.node 1399286166164578232774790289831658267005327282357018142546416858192686422193359968865148057459411630008610440048371503091763971333229799533961043143376382451665354759941418606939906767560036874010252768304411387319622567959997029399147585 true .nil (.node 11530578394546382772064049682715327616793364874071261122502000915255750148423648392244075175751106033826512761524907767817465250140520072440728716276548354409542700640525613262067649716960153589560929337593109359594217674603676258851414676878719952144021272988992649100309591518569787252735571515123500738565790806 true .nil (.node 5906123908393686410962918468992697964249532750366696169049166428927804369513619124140466308846852436037595127823518343546314713126574086452364281858604796664861711451260643845567103015567926376476053715208006408529711537383364469734677222041162756395643810185619653173318241156851071055803403331028022277555425101862832431384501600740290502416407227506333101316947558109173796155554636995874626241646 true .nil (.node 271112702864688355063122585670314385513061356624276375454081158617586651286377952795526234248908968910876676373877020624262895509558420846411067197917227283619967466908288027916788673789718497556328895018743616772217218898671680233089996658472319310272374759591837341913993199502764516486252699537524384533031930793989924801829422237758557 true .nil .nil))))))))))) (.node 67703388249882910177363975 false (.node 14217510706672644 true .nil (.node 304951500832146380804230497472305696879627 true .nil (.node 408968575051382176578162690789498737540398816619831401023184543656160751082517 false (.node 15161594718154948653300844879458004419090136106649980498560122283462497163805718 false (.node 33557506 true .nil (.node 78056692248036529049978803913199457634184204 false (.node 8799092349386313640308453761318348693313533458916517476780321775895642015782637150484393414725121425571011353549461294102944026620411909398650443781052761678457047546464837314173760563 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525210306524923116346602506908577461779718226370307119334848959899422209064569883 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) (.node 12459109817347 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 6340566450856086820086109160617182701317833690204673004812139166494496257215210548379325495727337544643364833222282543576225158007060549351416529260864904574515010976713049190918917124911088177719762630099444400328637965050485262112500224678554324444803535972733437348939 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) (.node 7063011423235 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525257351478293437996954211735758322979476457772307390765604758168245838247101467 false (.node 33557506 true .nil (.node 19056809630868293225092481424120962661387 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068328660523900508437613930504576433663728509492823059 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666177275393814947524132261745509232304872464 true (.node 4836884158379996202677255 true .nil .nil) (.node 1208592808987945358491152334847360275683848899361864251524439676158911094854505446305251578473832739217990092609447483445436084527677101101613907446825 true .nil (.node 608027143016127321207956959814733862566692796377492257640168406774055009907343388555743186008577234262473655361811796110511564428538228513692153408581405723332914119209157104450700338 true .nil .nil))) .nil) (.node 11538224441868152814518174899457773925494968356874344906878666018424584966020910429656660327061080157518575968054696625122952611733492993062 true .nil (.node 5102994380597115807105930279468776233121236180521624291321348140994417379855937964768679816206462877936530997708561903125466765377447959739361904427616143157504134154060847 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 2502450758811045953673609657167231514272807964235277171472640721755732321334095442925646079394262806264678220348714016 true .nil (.node 54882675312673728519107612803850671820932804130494109826310332984818666176739881924683244999283754247034812644130173799146986909195551853524007 true .nil (.node 4378445218288689812107513083593958523707167118613240099355106426653001952348877481676658185918536835652515317917528996730088797892219642644313340436017665304181678411326511 false (.node 900897369669951617893525365130731059272998851814848725068826914706162708 false (.node 33557506 true .nil (.node 102554495816375929507658492347239846074347465346242826924518790576225587285862935964865802027631643 true .nil (.node 10926691628395674019219227476312842076672645752308341528550471500971749656494574825694342216124227558422204266865001036985972386633985394064852008 false (.node 4431711648496109315530494577745560734964344265259534081755660176840659806063320668466558833118858318919855509131217724470279653986067250886061901552385422027367303308549184156666704617042215961209709295538551920811089657222478482936943866664493902448744577293698383821899 true (.node 17213426691 true .nil .nil) (.node 17820865266691 true (.node 17213426691 true .nil .nil) .nil)) .nil))) (.node 10121934375939 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346902507932479567310011536294733134614212407253402895887783107751573455897 false (.node 33557506 true .nil (.node 102554495816375929507658492347239846074347465346242826924518790576225587285862935964865802027631643 true .nil (.node 2667649323338787602348444208084189960125157654372153693493767456291931068480120807054282767608453993755420963590088143795403414705562842262567 true (.node 4836884158379996202677255 true .nil .nil) .nil))) (.node 11265 true (.node 12858643671374503870512972132544248344309885695771574987283473 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 27619245916244940690223634574214239595150841377962065408555003040235374542118278326244477952943622006074574476594483309744778890933283978364401575402661034297872921062662760488415686165035205101167231285242004538 true .nil (.node 629620623693906191408250618219936085227246508761695429818079569748831189336909947380474708224135639863087528562083508703027274948378213463299166671007346227871746143768941658681889835683827197213069347838534190683656403768818571208045633 true .nil (.node 2988314363913193588258237263848828774841468213279759289172572674975797208164611841074959171493549594924266409145794678468095277058393790329247563563431400865377652175915769233206119324761740176262034689321625244016547088983730486161027387051691921614521959495 false (.node 53633365068083937052549255914334908983447307465713147730062214162 false (.node 33557506 true .nil (.node 91169029936557414230271338009756766308659750437643058445095355113862411727475058374143547050431754205662613216804723983038109045689074409919781393127328746599489960058423979057768854490690965098385395097160853478703962996329316484990082114 false (.node 134090399146670773926687448215942955391596551656680821471696597714443338397500569741877914979361293098904498605926045691858208720223652312201807322421336172416353478202396572549751624173459307237290333833835234874516348570763699937391267782432491195023442719507229264959703997319493204415581379700409611205422927284227070520993332037370781099295915105 true .nil (.node 25966481159171 true .nil .nil)) .nil)) (.node 14624369124355 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346901429113363714610179033146716477819295044303558729236221444297032993817 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 19703414958998291930009346449448842985006858972726026197079193407045008199296427659051245223033887031775492503236043551300104927485957046442361508909989740058211926228921066339892852508797140520087218895042138815903439900425722348614768001079074482815416778174825752078852414901354671274200309849170 true .nil (.node 453857783038541236130109337346995272448497253995176672047562768728439090911097362753506035974397632508347491396667334597990109845809581801886354889079809139454128136962837506862344962550069116626321301970196102260739442200584414365484976442316141657317966139957942666027257766529949951741888128425140928951285789086483231833 true .nil (.node 128194696172722260932861621826445143764233291005280116469605469162340120399374268874211959104486841071653893680909811003004967222114475963024947487140668250668290966958800834035832495806544213364902675305620815053114832863014315410413796893792296006534711969331339766367693687607143498075978453405818439541321023697634480433586159064441949 false (.node 53569084407762707145528517767117206733274483552439026282517236754 true .nil (.node 21326506781699 true (.node 17213426691 true .nil .nil) .nil)) (.node 845778732917194216181885188569117550365342103307713479380014473266477118840827408590461048157583358319138652480412215599906995836096349952509439335912101957885417384132092586634942042567685934633143168355227257752175067091538882925323565725713247386624388537833085733345822171300858185603382427895519982720191245115906395474249925794923916268154594213415041889167528968857990248 true .nil (.node 19593987975670235352820173499443637771436528156152232007642906117290606703494042845212625214078267971306855488122338860207510598075977513151680134521240244776794083826355431680689408268162181881190147331482378473257564466699794760303615039365486068208986132684208281259189407680056026261448631184869092788761181979734370046834953600628588681882272579328290010917142631966791253482630812252447496210494575 true .nil (.node 329518969691655292339191743582639281385848852418563836888485545136223695074132412505027524713264836675853503222415642712657715894597882848837919642756912677818239816886885340493193540220597586039953577983799037721898794564813555490076031110400311178233228799332605252280342335470513699937945546946374554695788075360026245170323995913630838679124513386891504983298302572816864658279901934629894406020747169844337 false (.node 3192197941502294852693998930554323230360038801429911047184 true .nil (.node 30984463019011 true .nil .nil)) .nil))))))))))))))) .nil))) .nil)) .nil)
def atlas30Trie_8 : WordTrie := (.node 5446844185077520351650255760027627291659 false (.node 5576547761488487998625374790206680087922700 false (.node 2162287366192530116783667483191465743677798396572385647332611379002066527544233021864626957948326218800970087562360588691084799466255905376096443530943727799331003697750318299528757200595158019492047197719581741690280848173404607494043592670422883263727157569417380797927388836707454521694168384500024636276434687659431801212039985860016825821240079583551736141633764093520142050070509536096257563793275165392701280652757543201741043595164144464178300 true .nil (.node 410657716857287395028936041429395756202447865510961587438942694751522172253801904809946584723674107301754823083227611732571414795244901553097302707546788731443557389477329433541533876193592679714884447375300951412713604527908144251968 true .nil (.node 50769032495074342869927441635697527490065671993954077592826807460779572455935719662744355711052377192206810819512306273657364972691914516328847751539102425301582256440943073000462709012073405654928872045007281847607303611559029244352542678768340410740931697503610969588352223160974807443752546233339851059302392647257425313142342191568378527389778287804316533672715614667387141353915042845910709598448818759063208063509380572993703323298948722903859203042078761260377111016579 true .nil (.node 9820154678125470797531990766762252518635169443409807507549461120569791930148112695307102452201651151496450566603876649451551525564728831697450494176737671403162930341539892966635492290696423767596468516378491566869366448967580574043581174202200222062748906567 true .nil (.node 41396623724251605288891990924728240189603839990988613461207501758229129933797087142739818821758808196026984355725958720794962582814606436748141703745704058260401909612142385458823229791934530975863037660519198442474872089823333418860149987099816006878382583779655979872215029886517515575364195429418033597658492982518949058425866648843841633344007553132650167923560351069601156238041415530361572199692420444181622153315444 true .nil (.node 977383935789342027252068127549447307271476128496624219933192299826295478623646064480768705032593761888992835051801683754893044628870500908353197936422617420456178891082469205065634970464003788312960385769160784440960394003702922817382814525712942756801084787470777817619527165676689199740166504469302078527499859034486118897396107268517348092009190192672444716784992768947406085373787654041503742994716163373471072328794400305369856286720834679931 true .nil .nil)))))) (.node 14217510706672644 true .nil (.node 304951500832146380804230497472305696879627 true .nil (.node 12122963388827568855640447886550595428192441851463195714056672730813271327679430211275468483925199044519950190228316629921049151701385210415690373639570457643 false (.node 33557506 true .nil (.node 78056692248036529049978803913199457634077708 false (.node 8799092349386313640308453761318348693313533458916517476780321775895642015782637150484393414725121425571011353549461294102944026620411909398650443781052761678457047546464834702103589939 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346902507932479567310011536294733134614212407253402895887783107751573455897 false (.node 33557506 true .nil (.node 2667649323338787602348444208084189960125157654372153693493767456291931068480120807054282767608453993755420963590088143795403414705562842838055 true .nil .nil)) (.node 11265 true (.node 12858643671374503870512972132544248344309885695771574987283473 true .nil .nil) .nil)) .nil)) .nil) (.node 10431247541251 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 6340566450856086820086109160617182701317833690204673004812139166494496257215210548379325495727337544643364833222282543576225158007060549351416529260864904574515010976713049190918917124899067913949115931473130229780167441815635369795865111390808735159544065708026209766475 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) (.node 2502450758811045953673609657167231514272807964235277171472640721755732321334095442925646079394262806264678220348714016 true .nil (.node 54882675312673728519107612803850671820932804130494109826310332984818666176739881924683244999283754247034812644130173799146986909195551853524007 true .nil (.node 4378445218288689812107513083593958523707167118613240099355106426653001952348877481676658185918536835652515317917528996730088797892219642644313340436017665304181678411238447 false (.node 1025 false (.node 724681899481719722971117686257544445455205120608949079328873840205121374096972559649372796831914681955594918025839943120824341692387104963841448611130339760215618441386181747757675945747690200390096497175148996343495193967393913330571539087046583935079270892847766775474684067785135445048839976063524783507262207678380447953145616546817469863930243629705412816738282970267485288 true .nil (.node 16923522440975643803988025409823460258259552153865899900222545733845824736782668862702613132005652829833889107621903906197614313403694010128822088104640210838060442577409141285761773122765570189316409979462572717332811678379746729727748196585788974280349584005851659990421397577477393926290167706585731845813641571828844481579211817077334447419012242455923927273870345715503807749388947412253678134899823 true .nil .nil)) (.node 900897369669951617893525365130731059272998851814848725068826914706162708 false (.node 33557506 true .nil (.node 206212958211 false (.node 50737292706674001767874394726648650600132816190724199781027010247339090143862555377107992 true .nil (.node 1193074946609718660464526085559508729038460036858557342194906078522588493861289672811778780983439320266974227870751 true .nil .nil)) (.node 10926691628395674019219227476312842076672645752308341528550471500971749656494574825694342216124227558422204266865001036985972386633985394064698408 false (.node 4431711648496109315530494577745560734964344265259534081755660176840659806063320668466558833118858318919855509131217724470279653986067250886061901552385422027367303308549184156666704617042215961209709295538551920811089657222478482936943866664493902448744577289745931443275 true (.node 1025 false (.node 33557506 true .nil (.node 29204475782435784830091338818150209031444029924741578566939004526247969042643416464142217776154 true .nil .nil)) .nil) (.node 14933682289667 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil))) .nil)) (.node 27619245916244940690223634574214239595150841377962065408555003040235374542118278326244477952943622006074574476594483309744778890933283978364401575402661034297872921062662760488415686165035205101167231285242004538 true .nil (.node 629620623693906191408250618219936085227246508761695429818079569748831189336909947380474708224135639863087528562083508703027274948378213463299166671007346227871746143768941658681889835683827197213069347838534190683656403768818571208045633 true .nil (.node 2988314363913193588258237263848828774841468213279759289172572674975797208164611841074959171493549594924266409145794678468095277058393790329247563563431400865377652175915769233206119324761740176262034689321625244016547088983730486161027387051691921614521832519 false (.node 1025 false (.node 36082851187720590823412352076114625059349692426976673436003563107653510584777270378191531688997468927878520965706305907885045253123945791240211011090214997375738794138769100316262322562930953858246338841044066488876625649243688505508868416321936586958578109762660231711376730088792791615702737466734932681029951166763136743804788365733186636220975967149335162161929134074487017831977256261844483161781105715744354959736053623660861391166778074775040953250855006120697988365457682806939244863188637210996024353439912015395450542276443725201457069551704806149234057960433169064119610206401889363739408754810773073245436533345638270064051553081604312433844 true .nil (.node 839132413023703819496735061979189574469632196450055754254295946219916894086129673157497968225429549030696981156841304331162911032909253162253553018605841651417209054055183748219393725452613904138105523499960885042273122486752736579041448908385388763410229541725933633868104914933297828175894536044679275770523741867007639183067877706188901829815953304318544894958167194223226357033681787066343773488036346723355604946060240311977652198493718543231777466089867330236774122840273678588125556802580511191117515889466434954372019751985109324581108555183923434129222419394975609376195868522737385067922305099960848070461980016064447626686579690461345507658063318955164918817086256315 true .nil .nil)) (.node 53633365068083937052549255914334908983447307465713147730062214162 false (.node 33557506 true .nil (.node 91169029936557414230271338009756766308659750437643058445095355113862411727475058374143547050431754205662613216804723983038109045689074409919781393127328746599489960058423979057768854490690965098385395097160853478703962996329316484989848642 false (.node 134090399146670773926687448215942955391596551656680821471696597714443338397500569741877914979361293098904498605926045691858208720223652312201807322421336172416353478202396572549751624173459307237290333833835234874516348570763699937391267782432491195023442719507229264959703997319493204415581379700409611205422927284227070520993332037370775634503191649 true .nil (.node 21635819947011 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil)) (.node 19703414958998291930009346449448842985006858972726026197079193407045008199296427659051245223033887031775492503236043551300104927485957046442361508909989740058211926228921066339892852508797140520087218895042138815903439900425722348614768001079074482815416778174825752078852414901354671274200309849170 true .nil (.node 453857783038541236130109337346995272448497253995176672047562768728439090911097362753506035974397632508347491396667334597990109845809581801886354889079809139454128136962837506862344962550069116626321301970196102260739442200584414365484976442316141657317966139957942666027257766529949951741888128425140928951285789086483231833 true .nil (.node 128194696172722260932861621826445143764233291005280116469605469162340120399374268874211959104486841071653893680909811003004967222114475963024947487140668250668290966958800834035832495806544213364902675305620815053114832863014315410413796893792296006534711969331339766367693687607143498075978453405818439541321023697634480433586159064263773 false (.node 1025 false (.node 384510852042609051300842659735754899702706473239731264011456049357707433109508559492578611233120241880500746808926130646537020983436236334327808565283489054726031282571106883411240669859676130480951598195412192959664025693059635423969991357526581605365873539393858835261724702810828014971363490493954701547470802605690635677463342672148106548464720911184622815308881201719471715652187201859036520076316439630953789626701000495026724460673306194173200886719266890091798408167631509630771734371160177851463765660435104156275160850839176940433034335671266253451470774480946797813998049139323671366033551027515654336780647010940939958461885394669264050366147328732437121798018431894311972779927490656215964763307687297410956785656723681159382101203359449774839189185770035987589356461233135101146108042958727040658558005833530453021848025781617167947573022661916821571742173081007754996692908285013588330296570 true .nil (.node 8972372978430068886898202929585807785342633154277305681551308262827437020625753172422985864393713711070517952940723167266541409851571793691947364837047451280138174579818610087942951660375166901050263097353658183583235284263461705510521722490013901946398014314624782552241564615285193150525415783454743722828520920388227430504548271390501534337000659875832254985069300721093914226513236329747233157129199688971820696628746142746444547608257992008970682318432967639277142803211829690324173421691083808848751540137508046679528176676864715300238006072899005204176748857376558461372987881706496848550975524970924954762547623552563517180352341821749768071778311002647742844737068101449830089286969274049491805379571680898767268327450143206613214908071274064187459295888255013023709356278682744800169451217253789489818751035548089800459821877791446397767215787556671589117073694789062612651086210295601480551723181517866516097183206356225 true .nil .nil)) (.node 3192966247067612835498363838620019360379843923594893591568 false (.node 33557506 true .nil (.node 3115773856351551811195733827507691991733789106812009606483151040526698271039355255092959574096460363010810630301599259384872821320802006014176058771833062519614774040084929881835309258860226987048445056250514251665002833335817272800298861652065836679215769358532311856940008439124886960437932999101771328620467374682016375324896242811997 true .nil .nil)) .nil)) (.node 845778732917194216181885188569117550365342103307713479380014473266477118840827408590461048157583358319138652480412215599906995836096349952509439335912101957885417384132092586634942042567685934633143168355227257752175067091538882925323565725713247386624388537833085733345822171300858185603382427895519982720191245115906395474249925794923916268154594213415041889167528968857990248 true .nil (.node 19593987975670235352820173499443637771436528156152232007642906117290606703494042845212625214078267971306855488122338860207510598075977513151680134521240244776794083826355431680689408268162181881190147331482378473257564466699794760303615039365486068208986132684208281259189407680056026261448631184869092788761181979734370046834953600628588681882272579328290010917142631966791253482630812252447496210494575 true .nil (.node 329518969691655292339191743582639281385848852418563836888485545136223695074132412505027524713264836675853503222415642712657715894597882848837919642756912677818239816886885340493193540220597586039953577983799037721898794564813555490076031110400311178233228799332605252280342335470513699937945546946374554695788075360026245170323995913630838679124513386891504983298302572816864658279901934629894406020747169580145 false (.node 1025 false (.node 865354521518693696575897329238690648780309670494677809702793061744031396045471728082630251180741634734482103464999081096688661183786241298507517338801533779175118822686105100156412330620020142654166189448390007055203694573206731016802604948067974232140731037084210329857067788940828360550331880292575657937580865379643660250866332334340119385035411767558400019704502288326365260416262487749965794088460288372369994824847487450235862853915714347849317209762688417920501096397970383897799317063365830157723496887548080085687346500944799587729479195220443958481442857594257169492062769185889793075066515183502340497091034364958318060341871880949328548236086041678933313896495254193248012638102952998001380158465993408751933953537525808130137518179172525168741980981995916905231856407305800928788466204406312042667030171454730573637750670279339760042283975082941479712208050875018793519362908199582504448043183138721350433172866229866344451159324851538209510785173837017514704744699451214784794144387941081450172314502382197827328261893731943243082238952036038437186959408062004121313690704431529914859831280010654807114230284083005099670842 true .nil (.node 20248065793351182253953435013554965775712647077127145763742411508066238168043434693193996716801041346719430179798579449087245684690651984324989276625304627658163759825200508736385182329334463117372357067069830019202403165036883179369280877256124380619418523570454925784848992911630223085122412558624794086394596660650051228078054596210538010452776188061844302154915533738696970711246521699661435383251023926628495056763626740292681918250306091831027731785353003219044299158946849483801772096027765487591902549887143341098321975924868675618040963782136592528471589735557240723607011103262462303855309353303672414123723052207774359526743038967415610122175897999366464051582606800582315858231226120662352286827083604812720586432320051922260046765259004664744753069576972828820743137240822621283715545599942731974234928690749236545820134373815504568497216204385616690073145212903217416407409711713337915282614415155501151761198800250165479355863656112277151870845770912039398539578714216577298324987871414733936411841243888731908461949021029568116782207261564068357707339212516079667699455588273385786853407025621561288892042781451062478776033394908085101672364258625 true .nil .nil)) (.node 3192197941502294852693998930554323230360038801429911047184 true .nil .nil)) (.node 2162287366192530116783667483191465743677798396572385647332611379002066527544233021864626957948326218800970087562360588691084799466255905376096443530943727799331003697750318299528757200595158019492047197719581741690280848173404607494043592670422883263727157569417380797927388836707454521694168384500024636276434687659431801212039985860016825821240079583551736141633764093520142050070509536096257563793275165392701280652757543201741043595164144464178300 true .nil (.node 410657716857287395028936041429395756202447865510961587438942694751522172253801904809946584723674107301754823083227611732571414795244901553097302707546788731443557389477329433541533876193592679714884447375300951412713604527908144251968 true .nil (.node 50769032495074342869927441635697527490065671993954077592826807460779572455935719662744355711052377192206810819512306273657364972691914516328847751539102425301582256440943073000462709012073405654928872045007281847607303611559029244352542678768340410740931697503610969588352223160974807443752546233339851059302392647257425313142342191568378527389778287804316533672715614667387141353915042845910709598448818759063208063509380572993703323298948722903859203042078761260377111016579 true .nil (.node 9820154678125470797531990766762252518635169443409807507549461120569791930148112695307102452201651151496450566603876649451551525564728831697450494176737671403162930341539892966635492290696423767596468516378491566869366448967580574043581174202200222062748906567 true .nil (.node 41396623724251605288891990924728240189603839990988613461207501758229129933797087142739818821758808196026984355725958720794962582814606436748141703745704058260401909612142385458823229791934530975863037660519198442474872089823333418860149987099816006878382583779655979872215029886517515575364195429418033597658492982518949058425866648843841633344007553132650167923560351069601156238041415530361572199692420444181622153315444 true .nil (.node 977383935789342027252068127549447307271476128496624219933192299826295478623646064480768705032593761888992835051801683754893044628870500908353197936422617420456178891082469205065634970464003788312960385769160784440960394003702922817382814525712942756801084787470777817619527165676689199740166504469302078527499859034486118897396107268517348092009190192672444716784992768947406085373787654041503742994716163373471072328794400305369856286720834679931 true .nil .nil)))))))))))))))))))))) (.node 6145 false (.node 9217 false (.node 19811877512724464394605431816 true .nil (.node 15361 true (.node 4836884158379996202677255 true .nil (.node 1478276384087044 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 17409 false (.node 19811877512724464394605431816 true .nil (.node 23553 true (.node 4836884158379996202677255 true .nil (.node 2322941891122180 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 19457 false (.node 19811877512724464394605431816 true .nil (.node 27649 true (.node 4836884158379996202677255 true .nil (.node 2745291837096964 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 25601 false (.node 19811877512724464394605431816 true .nil (.node 35841 true (.node 4836884158379996202677255 true .nil (.node 3308344886512644 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 37889 false (.node 19811877512724464394605431816 true .nil (.node 50177 true (.node 4836884158379996202677255 true .nil (.node 4293747881901060 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 52225 false (.node 19811877512724464394605431816 true .nil (.node 64513 true (.node 4836884158379996202677255 true .nil (.node 5279150868900868 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 66561 false (.node 19811877512724464394605431816 true .nil (.node 78849 true (.node 4836884158379996202677255 true .nil (.node 6264519496160260 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 80897 false (.node 19811877512724464394605431816 true .nil (.node 93185 true (.node 4836884158379996202677255 true .nil .nil) .nil)) .nil)))))))) .nil))
def atlas30Trie_9 : WordTrie := (.node 29107512644861156118367239 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) (.node 66919930955944872166554005128948213264653324 false (.node 2415959260072555887622 false (.node 62383538165464494861497338969708752661540687273254189457710101695156393348895786007 false (.node 111138759013551771161992971124931921279245184291110333460996896664174949444319892281283775400821557365090497720872312723981486260186927137644451066341350443 false (.node 815872733402181635262911180170641687019581337487813853013269341827978836482364077907802714373153893932020034188167919007907203354642168368894031780770143681111023176338109003483443377502774085391067975245007551731818105515167188032 false (.node 33557506 true .nil (.node 319720211447957622988713180828464978470190021645 false (.node 38449169441726842586402242098834105401161638025041035663391553810767088153234972488763992788231967558110974959785528892510639057763366347358469854261410866619746848194159181292002776280206292363394782904938305063112245282319929160651482368882762480652317994217076982400756168325579247554967259856868878364303416130342471119303438615874017906456919480822988296684645 false (.node 33557506 true .nil (.node 33670468160340089643965689947860392517678996623541923290856556467731796177777455752140268405393021724405658928159 true .nil .nil)) (.node 5726907394 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 13043426755587 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 22526217161299963792030319509444336278932551602413886624394496757362191827105379161385428263536641789513154035596878833403658644913117806665225336518790350336477767139147612969370260547665174604346913011140359786273968630502441826972608853000460894715513927 true .nil (.node 11265 true (.node 19705814087964809140046447824907659977738811538429722334194543538096991315395918175755963608568776396064286748707872 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 2152326146 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525257351478293437996954211735758322979476457772307390765604758168245838247101467 false (.node 33557506 true .nil (.node 19056809630868293225092481424120962724875 true (.node 4836884158379996202677255 true (.node 19705814087964809139983870079718125892962317223279853062453395294547385778161046199612559078188434659606466226293792 true .nil .nil) (.node 902405784028742003861900806085667696002129795363925839880493873008348180 true .nil .nil)) .nil)) (.node 11265 true (.node 215732242341683068328660523900508437613930504576433663728509492823059 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666177275393814947524132261745509232304872464 true (.node 4836884158379996202677255 true .nil .nil) (.node 1208592808987945358491152334847360275683848899361864251524439676158911094854505446305251578473832739217990092609447483445436084527677101101613907446825 true .nil (.node 608027143016127321207956959814733862566692796377492257640168406774055009907343388555743186008577234262473655361811796110511564428538228513692153408581405723332914119209157104450700338 true .nil .nil))) .nil) (.node 11538224441868152814518174899457773925494968356874344906878666018424584966020910429656660327061080157518575968054696625122952611733492993062 true .nil (.node 5102994380597115807105930279468776233121236180521624291321348140994417379855937964768679816206462877936530997708561903125466765377447959739361904427616143157504134154060847 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 6100678609923 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525326112757566344534448615628201869503145278519479233865118391181452382429088795 false (.node 254369349490944695025337387525160903068029736930665759220130860536063542816555577379864 true .nil (.node 23491791238147 true (.node 17213426691 true .nil .nil) .nil)) (.node 11265 true (.node 1018766710508675825336904924736013155717044637271587188282503084613377677653940533326775321 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258097210792269791340474684105144693881857160649706518664328439697675855654059345168994830163346927267815872213348955409114439566877511847654578416191865007760986356590819698681266724495348553980192930808897125914082627602867949458098752584 true .nil .nil)) (.node 664607387580350786976867129785315806683556230328692254021929575424200552980739686009736957097453005631304448274478523720288292906054376510718172507136694455255151162942234098488282190962069662759632094227741097540396686678054975225990209 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 4519585223683 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503407941941978122 true (.node 4836884158379996202677255 true (.node 19705814087964809139983870079718125892962317223279853062453395294547385778161046199612559078188434659606466226293792 true .nil .nil) (.node 902405784028742003861900806085667696002129795363925839880493873006732308 true (.node 4836884158379996202677255 true (.node 19705814087964809140046447824907659977738811538429722334194543538096991315395918175755963608568776396064286748707872 true .nil .nil) (.node 17517644178500397586314334186012298381897429227153782469876595116645360112689831905412381386214427 true .nil (.node 116213183738170372 true .nil .nil))) (.node 65673371422675972 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640900359077856322011963240829703088965767394583678120291349 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971324403204351392224833349196109083879680610829330 true (.node 4836884158379996202677255 true (.node 12858643671374503870512972132544248344309885695771574987283473 true (.node 4836884158379996202677255 true (.node 766434888325602046876620892349559525766175302594212879 true .nil .nil) .nil) .nil) (.node 82114004631359069229693854680502589478960569504674935850710019700688281241741927919118702995780267857979079446363114529 true .nil .nil)) (.node 50737292706674001767874394726648650600132816190724199781027010247339090143862555377107992 true .nil (.node 1193074946609718660464526085559508729038460036858557342194906078522588493861289672811778780983439320266974227870751 true .nil .nil))) .nil) (.node 463251415371085698598357123335129061152794679402173581426753579688431691465749 true .nil (.node 10290433992910100085349751358827000549986300324433647701949907848928862185974403263840745401245002380316 true .nil (.node 946361224123777921240422641427039125832582452727340439259864529883016895442264762419135990108967271379453822114361405554554491623865863787349090403369 true (.node 4836884158379996202677255 true (.node 19705814087964809140046447824907659977738811538429722334194543538096991315395918175755963608568776396064286748707872 true .nil .nil) (.node 17517644178500397586314334186012298381897429227153782469876595116645360112689831905412381386214427 true .nil .nil)) (.node 570933311845291764891325511690901093491794728141984539327595325315940904460539856994135126502670556927289850296496602576759307524707787260471489517355501452777403769522105450133127566401225840618393155346881138420354108 true .nil .nil))))) (.node 780654454900595689038871237050949107588782751221400591 false (.node 900897369669951617893525365130731059272998851814848725068826914706162708 false (.node 33557506 true .nil (.node 206212958211 false (.node 50737292706674001767874394726648650600132816190724199781027010247339090143862555377107992 true .nil (.node 1193074946609718660464526085559508729038460036858557342194906078522588493861289672811778780983439320266974227870751 true .nil .nil)) .nil)) (.node 34352732718083 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 67703388249882910177363975 false (.node 1821460524035 false (.node 19811877512724464394605431816 true .nil (.node 138241 true (.node 4836884158379996202677255 true .nil (.node 10487675182302212 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 299764615324763483883685562673673841599425762776637899944409746486811413183615035626742270524107275784104163076641403612150491335875550300090915944022424109379805572101100988241960989463651410451224180367784234528711272009818679005054209746107836455492670430900004013510558500375967488138400746141305034480149876970398717738340533294428452651547037290585370981196581834503403895355371620829047581702122822627288660613400274182965328427597128858281084 true (.node 4836884158379996202677255 true (.node 19705814087964809139983870079718125892962317223279853062453395294547385778161046199612559078188434659606466226293792 true .nil .nil) (.node 165745765824241166636392298578953 false (.node 157164307486321364509478672634523320994453910248279532899435504602694511038234000466144844470689188365198900964107553201050694303571749580724670014950442 true .nil (.node 19056809630868293225092475511772189092875 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 104387522740155396 true .nil .nil))) (.node 172090553123826542561221205227892419952128799931843610593835741278949174157674906390346783988573376945148200598339018398215417024568647539201056142602759173132362815603722267568903624106548234310806605407961258688672611235307191066689864230755955625253333835456535799007632517497075673894874971492076524094392537708650810479622070557137835387774693050179738912056383162083511400 true (.node 4836884158379996202677255 true (.node 19705814087964809139983870079718125892962317223279853062453395294547385778161046199612559078188434659606466226293792 true .nil .nil) (.node 165745765824241166636392298578953 false (.node 274104037195550196394205205008171881532172780557 false (.node 296067881819774090238774336552126361609961950504030054769559287210695652110724858339335533588220953496605 true .nil (.node 9016230914 true .nil .nil)) (.node 19056809630868293225092475511772188232715 true (.node 4836884158379996202677255 true (.node 19705814087964809140046447824907659977738811538429722334194543538096991315395918175755963608568776396064286748707872 true .nil .nil) (.node 17517644178500397586314334186012298381897429227153782469876595116645360112689831905412381386214427 true .nil .nil)) .nil)) (.node 70882308212380676 true (.node 17213426691 true .nil .nil) .nil))) (.node 6214248614408325780712827683630960365657375025446904516708670362155081404347236474066426101084958203721401873969892960880043095801542069699140079093837728307365303941938905324075394824619207132038145505066995515954600065387739530486623614920678237117839541274379583255027219945286187324996105860178 true (.node 4836884158379996202677255 true (.node 187117892657617687226688260496450362083880950825998 false (.node 21716759204745007759137659982609126038149421985334922421796799317414345946133 true .nil (.node 368612307235798563907685725990769067736406872913126177328557198354 true .nil .nil)) .nil) (.node 15139856758299554807063943994273315823875815629429787915779832353454320235246614 false (.node 296067881819774090238774336552126361609961950504030054769559287210695652110724858339335533588220953496605 true .nil (.node 6163244034 true .nil .nil)) .nil)) .nil)))) .nil)))
def atlas30Trie_10 : WordTrie := (.node 67703388249882910177363975 false (.node 6214248614408325780712827683630960365657375025446904516708670362155081404347236474066426101084958203721401873969892960880043095801542069699140079093837728307365303941938905324075394824619207132038145505066995515954600065387739530486623614920678237117839541274379583255027219945286187324996105860178 false (.node 165745765824241166636392298578953 false (.node 316020438982304880615813599180679390529250962698540537031191170066 true .nil (.node 19056809630868293225092475511772187655179 true (.node 4836884158379996202677255 true (.node 19705814087964809140046447824907659977738811538429722334194543538096991315395918175755963608568776396064286748707872 true .nil .nil) (.node 17517644178500397586314334186012298381897429227153782469876595116645360112689831905412381386214427 true .nil (.node 103542857224729604 true .nil .nil))) .nil)) (.node 48920557882901508 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 13317608935465908801934190738247453128935978436998079125358366275819203596435417729061892568189309764602565875571469694751294166523435026041437069561929550341592493723325364135545201407786487947654765385005542458 true (.node 4836884158379996202677255 true (.node 187117892657617687226688260496450362083880950825998 false (.node 316020438982304880615813599180679390529249532633328961991308620818 false (.node 62383538165464494861497338969708752661540687273254189457710101695156393348897086487 false (.node 2894823629510621897739588750181739171086706064221733962118292888725671680132721299444685893396169878013828606855856792160217280309185865003833998028531601250139063743561442521604943150969492954221916652228183277551450334039208181861249620081932833101999921146155734346109506879840680028628692492993407173690454992021151747359640725505529831262241829220233916586810502496444616995749485959187565 true .nil (.node 8647019522 true .nil .nil)) (.node 24419747511299 true (.node 17213426691 true .nil .nil) .nil)) (.node 368612307235798563907685725990769067736406872913126177328557198354 true .nil .nil)) .nil) (.node 165745765824241166636392298578953 false (.node 274104037195550196394205205008171881532171803661 false (.node 296067881819774090238774336552126361609961950504030054769559287210695652110724858339335533588220953496605 true .nil (.node 4166177794 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503407941943864330 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640900359077856322011963240829703088965767394583678120291349 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092475511772187255819 true (.node 4836884158379996202677255 true (.node 19705814087964809140046447824907659977738811538429722334194543538096991315395918175755963608568776396064286748707872 true .nil .nil) (.node 17517644178500397586314334186012298381897429227153782469876595116645360112689831905412381386214427 true .nil (.node 70037642696954884 true (.node 17213426691 true .nil .nil) .nil))) .nil)) (.node 33716406705777668 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139983870079718125892962317223279853062453395294547385778161046199612559078188434659606466226293792 true .nil .nil) .nil)) .nil) .nil))) (.node 1852264701620343785184682907871866653002754542006737982767794658165738863012521036405586522570198750178730320417029152 true (.node 4836884158379996202677255 true (.node 187117892657617687226688260496450362083880950825998 false (.node 316020438982304880615813599180679390529249532633328961991308239890 false (.node 62383538165464494861497338969708752661540687273254189457710101695156393348896529431 false (.node 111138759013551771161992971124931921279245184291110333460996896664174949444319892281283775400821557365090497720872312723981486260186927137644451066342439979 false (.node 13688073076798816166039077658537772441731912328601950379795870614025835783093302325700034224424707479738589429902277821466164858636756261433302852296845346889034755810430543782986481968133581429808391891368144617035886428938751188685294658 true .nil (.node 35315090684931 true .nil .nil)) (.node 5928289282 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233809868804018844135546429331520099783942840461692467814400508521362919116063142878120990 true .nil .nil)) .nil) .nil)) (.node 16652164275203 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 368612307235798563907685725990769067736406872913126177328557198354 true .nil .nil)) .nil) (.node 165745765824241166636392298578953 false (.node 274104037195550196394205205008171881532171535373 false (.node 296067881819774090238774336552126361609961950504030054769559287210695652110724858339335533588220953496605 true .nil (.node 2857155586 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503407941943004170 true (.node 4836884158379996202677255 true (.node 19705814087964809139983870079718125892962317223279853062453395294547385778161046199612559078188434659606466226293792 true .nil .nil) (.node 902405784028742003861900806085667696002129795363925839880493873008557076 true .nil .nil)) (.node 11265 true (.node 3619386427930762640900359077856322011963240829703088965767394583678120291349 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971324403204351392224833349196109083879680610829330 true .nil (.node 50737292706674001767874394726648650600132816190724199781027010247339090143862555377107992 true .nil .nil)) .nil) (.node 463251415371085698598357123335129061152794679402173581426753579688431691465749 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092475511772186987531 true (.node 4836884158379996202677255 true (.node 19705814087964809140046447824907659977738811538429722334194543538096991315395918175755963608568776396064286748707872 true .nil .nil) (.node 17517644178500397586314334186012298381897429227153782469876595116645360112689831905412381386214427 true .nil (.node 48075892367475716 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140046447824907659977738811538429722334194543538096991315395918175755963608568776396064286748707872 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 23439511132886020 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139983870079718125892962317223279853062453395294547385778161046199612559078188434659606466226293792 true .nil .nil) .nil)) .nil) .nil))) (.node 13373051425225732 true (.node 4836884158379996202677255 true (.node 187117892657617687226688260496450362083880950825998 false (.node 316020438982304880615813599180679390529249532633328961991307975698 false (.node 62383538165464494861497338969708752661540687273254189457710101695156393348896148503 false (.node 111138759013551771161992971124931921279245184291110333460996896664174949444319892281283775400821557365090497720872312723981486260186927137644451066341882923 false (.node 815872733402181635262911180170641687019581337487813853013269341827978836482364077907802714373153893932020034188167919007907203354642168368894031780770143681111023176338109003483443377502774085391067975245007551731818105515167188032 false (.node 33557506 true .nil (.node 319720211447957622988713180828464978470190971917 false (.node 645070020744450651070069078576433134482055452059926864188423390858862563637864232198051080030609977827420378870913131903891773770132474096764078174432210574026682737472618522919089650252697491539824766069257410717727771346462432632948620422937784814599759889666651422365684799330601361347157591546818255995645101956639791942315559201259427204495532824375132418948712107111 true .nil (.node 10417556482 true .nil .nil)) .nil)) (.node 24179170608131 true (.node 17213426691 true .nil .nil) .nil)) (.node 4031906818 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525257351478293437996954211735758322979476457772307390765604758168245838247101467 false (.node 33557506 true .nil (.node 19056809630868293225092481424120964142091 true .nil .nil)) (.node 11265 true (.node 215732242341683068328660523900508437613930504576433663728509492823059 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 11324844084227 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208481957819692775349940712396645204698856438383386091426341233808840350327745271449770673716911314659952483023037785489967381327257643972937697592076085794538142467886131 true .nil (.node 11265 true (.node 1018766710508675825336904924736013155717044637271587188282503084613377677653940533326775321 false (.node 4836884158379996219444231 true .nil (.node 664607387580350786976867129785315806683556230328692254021929575424200552980739686009736957097453005631304448274478523720288292906054376510718172507136694455255151162942234098488282190962069662759632094227741097540396686678054975225990209 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685725990769067736406872913126177328557198354 true .nil .nil)) .nil) (.node 15139856758299554807063943994273315823875815629429787915779832353454320234396694 false (.node 296067881819774090238774336552126361609961950504030054769559287210695652110724858339335533588220953496605 true .nil (.node 1950917634 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503407941942426634 true (.node 4836884158379996202677255 true (.node 19705814087964809139983870079718125892962317223279853062453395294547385778161046199612559078188434659606466226293792 true .nil .nil) (.node 902405784028742003861900806085667696002129795363925839880493873007508500 true (.node 4836884158379996202677255 true (.node 19705814087964809140046447824907659977738811538429722334194543538096991315395918175755963608568776396064286748707872 true .nil .nil) (.node 17517644178500397586314334186012298381897429227153782469876595116645360112689831905412381386214427 true .nil .nil)) (.node 102557454229332996 true .nil .nil))) (.node 11265 true (.node 3619386427930762640900359077856322011963240829703088965767394583678120291349 true .nil .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil)))) .nil)
def atlas30Trie_11 : WordTrie := (.node 67703388249882910177363975 false (.node 13373051425225732 false (.node 165745765824241166636392298578953 false (.node 2287041679465930276048001144001657972613649306784284157939771020417928067177954273950091892644231416573032518008406834861820252153998542564391 false (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971324403204351392224833349196109083879680610829330 true (.node 4836884158379996202677255 true (.node 12858643671374503870512972132544248344309885695771574987283473 true .nil .nil) .nil) (.node 50737292706674001767874394726648650600132816190724199781027010247339090143862555377107992 true .nil (.node 1193074946609718660464526085559508729038460036858557342194906078522588493861289672811778780983439320266974227870751 true .nil (.node 263312879871528117141331702476368564970880608684915753725572280806596187782943747285495892700880753419069426156026637040283867904020207895858255728929780901729336857999511681846243248486145198717722095292774233410619 true .nil .nil)))) .nil) (.node 463251415371085698598357123335129061152794679402173581426753579688431691465749 true .nil (.node 10290433992910100085349751358827000549986300324433647701949907848928862185974403263840745401245002380316 true .nil (.node 946361224123777921240422641427039125832582452727340439259864529883016895442264762419135990108967271379453822114361405554554491623865863787349090403369 true (.node 4836884158379996202677255 true .nil .nil) (.node 570933311845291764891325511690901093491794728141984539327595325315940904460539856994135126502670556927289850296496602576759307524707787260471489517355501452777403769522105450133127566401225840618393155346881138420354108 true .nil (.node 9142771851975109184655077945663462267462866262595744598918550165772769579257128285515767842837222208510934901777776305706955368597399068495663414694775702199235680279735131436492029015414922515065594127773813996301556248128373539109056023618 true .nil .nil)))))) (.node 23140764238171701083053145935338847420066470042067007478102998579879299070149477899759725177138805699382937575459486137362377598831653 true .nil .nil)) (.node 19056809630868293225092475511772186805259 true (.node 4836884158379996202677255 true (.node 19705814087964809140046447824907659977738811538429722334194543538096991315395918175755963608568776396064286748707872 true .nil .nil) (.node 17517644178500397586314334186012298381897429227153782469876595116645360112689831905412381386214427 true .nil (.node 32871741190351876 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140046447824907659977738811538429722334194543538096991315395918175755963608568776396064286748707872 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 17667418071895044 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 187117892657617687226688260496450362083880950825998 false (.node 21716759204745007759137659982609126038149421985334922421796802836917050739733 true .nil (.node 368612307235798563907685725990769067736406872913126177328557198354 true .nil .nil)) .nil) .nil)) .nil) .nil)) (.node 408968575051382176578162690789498737540398816619831401023184543656160751031317 false (.node 338114860612961227620074115207028685724901624086200208419741284557049762001054959077711887616305176504527685404939839321122 false (.node 524466773831028559226301536638638299305053559477121679590959654801824213014998266129755581302948083017528733822671252137598039306426758134284641968074605564979138824132969055281 false (.node 42110994735126789028820189884833871503850315296772011175635776649661935244981329563519614808384805300193113537266715227852808343905148408790897150539428830399198453838529181409636086898833263812502840411193 false (.node 1122730136352973604430664519713472026755774744386574 false (.node 6946560324089486640902477981271830409895842553335077429177379781173584967657703336697998019699778117764150149006143715254972414140329738598222555705236255219461887341902231952857427936785254487380820501394834149433902517926628581905906610665895228067124047126700093319370129542888871590572835522770500123294209532054147695706 false (.node 33557506 true .nil (.node 1037720416986078872551991318704113946641129315169935673497634002569940487737746067331744595701424611815914547512118918799088446136907590135876909254289446262601290481449593511829286736372546268376535223661758296109525829037924598371008717371742405177996262881490356293254388223532685777500048047052562220325090497324384862970352251651252097548230592089855454532841883993732861059784662144502136604187415431414341887800097611789378342601763826149904288051154912529567124313980995730294797676823183873965733726502423895680715013979876660317043725779297775854592561341585157425620266018180998405421057499367860775281493564030496728784680394461442940552194109704859655652445067909542675738922404372661284131405387670055848774856 true .nil .nil)) (.node 1614849 true (.node 17213426691 true .nil .nil) .nil)) (.node 78056692248036529049978779696218878036435980 false (.node 414140797824859183711157165652051232551990647130420085963016270095642630431853920750108390553162163321857757458919042951411308490114631933542046670743865170958458695205003046502834190448530073520982527030959908032314809315915111535004107408209788125429714800755265913388795260819226758047109240834195303545030190302296 false (.node 33557506 true .nil (.node 3686723520197002104310937364687511129947698816415651185343570271051094123527555507748390779814771931256396966290789829653421513942062369067878131486022385274741978285541522527408711610814380960671225734895841082654819575138417278940107088873031870586018311154786876671711938781986666844707093730353225089780004693278491319377885751944607326940299159221577564618430703077661328195586454442374386317659843945183607971016451077708397839833447431918233350312647351179368946732146796175703831563622961713031121474154789307065625389544657512123681006040253738345414746547501931901978215545055360561025080262680168791064606256614116267733063831178377157323804160383343763187078434016245173448216300942777989963189444 true .nil .nil)) (.node 27135056292867 true .nil .nil)) .nil)) (.node 3679489026 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346902507932479567310011536294733134614212407253402895887783107751573455897 false (.node 33557506 true .nil (.node 2667649323338787602348444208084189960125157654372153693493767456291931068480120807054282767608453993755420963590088143795403414705562842813479 true .nil .nil)) (.node 11265 true (.node 12858643671374503870512972132544248344309885695771574987283473 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 10328134761475 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 6340566450856086820086109160617182701317833690204673004812139166494496257215210548379325495727337544643364833222282543576225158007060549351416529260864904574515010976713049190918917124898825080337587715339265297041814501952305068940983593950652258608326702672375558704203 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 5860051368963 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 139575754321584322177043954287110974744202387925415171733921455797990875340614080388392432130287930373537094745570520484490174920995925030 true (.node 4836884158379996202677255 true (.node 19705814087964809139983870079718125892962317223279853062453395294547385778161046199612559078188434659606466226293792 true .nil .nil) (.node 902405784028742003861900806085667696002129795363925839880493873008210964 true .nil (.node 111285996811451396 true .nil .nil))) (.node 11265 true (.node 215732242341683068328660523900508437613930504576433663728509492823059 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666177275393814947524132261745509232304872464 true (.node 4836884158379996202677255 true (.node 766434888325602046876620892349559525766175302594212879 true .nil .nil) .nil) (.node 608027143016127321207956959814733862566692796377492257640168406774055009907343388555743186008577234262473655361811796110511564428538228513692153408581405723332914119209157104450700338 true .nil (.node 14289749267962241905210217481043162766130327265646095671628223598933953459854097429908279671265491279985202513149895456198791098572355910639790599946487003794284343717831832713111450487699097233587542492722233 true .nil .nil))) .nil) (.node 5102994380597115807105930279468776233121236180521624291321348140994417379855937964768679816206462877936530997708561903125466765377447959739361904427616143157504134154060847 true .nil (.node 117394023394615954188674908623029982113548998234775155144284345383155713283033183273978498399545220973756600443068135858502510185337588765684192870002854591021051633500141253318574294113954123756598 true .nil .nil))) (.node 82114004631359069229693854680502589478960381342529925211892456397837642123891666355393621329863703739405066587527449633 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 133429589197900977026493485962395355435482399059743987360030727241561288883339721585551834137 false (.node 62383538165464494861497338969708752661540687273254189457710101695156393348895861783 false (.node 1864598965942304991967327067044745828596892773811764944307172510664542588616434805899830657195069845370514139810395655140047914168857172701856280280637212979864621 false (.node 1250033091803949508264859394357290444901515085365289581126940367360285482665006628041887472866442205649678763530652954493365579525663980945784141886003128350694441883368589335728786315513307604100344501386773162487262280381374452575678893280825110122126657940788481533101351745275374671 false (.node 10664965512274809016341287466622880366740582286581194533784125038761228718314212699870331801448813865602564905560395628540866554452171424855752092323232011011567269553362279543204809781041144335749810503029949433158683335041004613237982715082465793719692948618063809342585268421759395249392837075586757039674529698993617096926875255784254527819757439617070374459081440932371891305 false (.node 33557506 true .nil (.node 33670468160340089643965689947860392517678996623541923290856556467731796177777455752140268405393024113508589845535 true .nil .nil)) (.node 6826146818 true (.node 17213426691 true .nil .nil) .nil)) (.node 932865 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503407941943215114 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640900359077856322011963240829703088965767394583678120291349 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 2597039106 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 139575754321584322177043954287110974744202387925415171733921455797990875340614080388392432130287930373537094745570520484490174920996604966 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 215732242341683068328660523900508437613930504576433663728509492823059 true (.node 4836884158379996202677255 true (.node 12858643671374503870512972132544248344309885695771574987283473 true .nil .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 7337939678211 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1761693694416488942096112288456893221211602392249624396833099846047593734429106644679564549044035042677177374 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 4378445218288689812107513083593958523707167118613240099355106426653001952348877481676658185918536835652515317917528996730088797892219642644313340436017665304181678411236399 false (.node 2812375057750662011817086548979318465820178322220500308546102566373854901643107381082567512931207706712704556602008705278024833001664356026457281987401196745260487162379330652995904153259949243426325715383032056845372 false (.node 264150598555571396084457312687966867385169521883698349103668938686887014273603002337608267850807804996958703346921069888489225744370654278162831160568322064123588997635196695129078901829851625037772017451438422251408675743489175017889968554049366858526741104698441 false (.node 21376436713224942848879613717485042625439987262112489932413355928513780855601051071268067803817026298227671267203155443570312892520714578260093281221514590558639517698105121027715977819607401394830531426791690197863713794688140520302798741958550481932470091598749290865864036561991025463133265 false (.node 1122730136352973604430664519713472026755775843869710 false (.node 3557704409330724065656809263063344484137286459267819995887130250929185160885044904922453408971666878264032967369093251295430034995163340160151998644743350388178392757402081799923791632547381918738691338345576165157282647479029037294156404645980184696487014269745135844621966082366686494581766755240115008505583578472914668304405730836496861817054834424501676223142732618721159795470911879347621779598589097413746 true .nil (.node 2315265 true .nil .nil)) (.node 29972592967414005477402952340251995378539383052867457668685620077146933822098977154069681774941519758804182077328017477720310053009805211970962449670807972020212510648334968857829695840990017146553769630873843715026722553730564061598160659063997819765725565110793779389823244077554647688296086347567839714960449045443831703642168266248094695745706217465335391618360068174673460763740409307487766222971315555039095977056222257758618052880156701232252 true .nil .nil)) (.node 5315752962 true (.node 1025 false (.node 33557506 true .nil (.node 29204475782435784830091338818150209031444029924741578566939004526247969042643416464142217776154 true .nil .nil)) .nil) .nil)) (.node 14830569509891 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 8369059077123 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1164578131874164266568434689836392412416442805237198407658164953848905441191380935416547641839083718656822609894750687737569720254202993576326806486371963631036993653762516181996106076753595958026493451667197811409863404405028369472 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 12858643671374503870512972132544248344309885695771574987283473 true (.node 4836884158379996202677255 true (.node 766434888325602046876620892349559525766175302594212879 true .nil .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)))) .nil)
def atlas30Trie_12 : WordTrie := (.node 67703388249882910177363975 false (.node 2988314363913193588258237263848828774841468213279759289172572674975797208164611841074959171493549594924266409145794678468095277058393790329247563563431400865377652175915769233206119324761740176262034689321625244016547088983730486161027387051691921614521830471 false (.node 1396984579523038673211783804988954731176330767087313538428439210917436558872124517389070006194134687205764043410248709504004202486089278293293703693529776910050592960123683322341310366649623778573206379304344362431248530350055223364446399951812962112299783910203736170473126511347428144798346375125267540 false (.node 134090399146670773926687448215942955391596551656680821471696597714443338397500569741877914979361293098904498605926045691858208720223652312201807322421336172416353478202396572549751624173459307237290333833835234874516348570763699937391267782432491195023442719507229264959703997319493204415581379700409611205422927284227070520993332037370775497022284897 true .nil (.node 21532707167235 true (.node 17213426691 true .nil .nil) .nil)) (.node 12081010048003 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 579171765595722680033273357268177662998668871279150678740289819151994533489869964652852795847140725029840731599371227752963202551053417409874111693659081025150043036439104654828515095876112710268357793279691951238345851568538641332535956760888900145362946757763802931451116533627685318860386677968285254657447599682648 true .nil (.node 11265 true (.node 766434888325602046876620892349559525766175302594212879 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 883414745777278465730883063541370451987299052596173610093273100486437452649144949076868791973441458854930929916950512886928325096182317203260735187362129588168918543373476449837382934264240751558767666114940389310261510958301446984112259652871148122450533044650904503682123 false (.node 524466773831028559226301536638638299305053559477121679590959654801824213014998266129755581302948083017528733822671252137598039306426758134284641968074605564979138824132969425969 false (.node 64534911653008726676721170071508071583849514875916234345818114166158857831713444981789042123092540549555999826856200430878230333358726041560235173386778865485095297535022017552895881359976049872868459464112459616206004501362268023475123439874394632012434273352 true .nil (.node 5567478786 true (.node 17213426691 true .nil .nil) .nil)) (.node 15483614315523 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 7518848943853607868277686120368525267757237717955361939842879915999358119286019711054853322308786043278181424896078376397722726584226062363535919317122828509145643407922495997005060194815028 false (.node 1864598965942304991967327067044745828596892773811764944307172510664542588616434805899830657195069845370514139810395655140047914168857172701856280280637212980042797 false (.node 20972075188342690553253331268761442968848817314431902205116201962322859364335071840090403179974440035701080946366687238573364894667242151747304837796121861015324401476721630900818365433210912548433965374178192890051896526610881567743921139213351530742705319630723564992852528122466757694026833 true .nil (.node 1133569 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503407941943655434 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640900359077856322011963240829703088965767394583678120291349 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 3167642626 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 139575754321584322177043954287110974744202387925415171733921455797990875340614080388392432130287930373537094745570520484490174920997045286 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 215732242341683068328660523900508437613930504576433663728509492823059 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 128194696172722260932861621826445143764233291005280116469605469162340120399374268874211959104486841071653893680909811003004967222114475963024947487140668250668290966958800834035832495806544213364902675305620815053114832863014315410413796893792296006534711969331339766367693687607143498075978453405818439541321023697634480433586159064261725 false (.node 2842297209124471719738932037888166889840234020607847184405244663250431674199277951451433114053201032170061878932265285966534056885397545415577467064024633757722524689542854224862403722761165085641847685524442828690288935731391700374921853502517158931505217639054742732137061760978899615857279359778331322383097096083155555543890503876251595469029918718649951000620451877331266359662601889750125 true .nil (.node 17442765497347 true (.node 17213426691 true .nil .nil) .nil)) (.node 87687221775946291225262379598269114144771355759799790791478664941973591322220351472896061579214128259241322632260077563508609494291873675952305169903217757938131605251846453709082307437755161321169972327266428961789360356087555105523789213660449595242028620037531264564245063327136103963620134162541951034389481380207580925834513851428904841967310127186503086672923249323527213413032383028107308741061951962629563576825308995442487217621569484430429270676890751 false (.node 4431711648496109315530494577745560734964344265259534081755660176840659806063320668466558833118858318919855509131217724470279653986067250886061901552385422027367303308549184156666704617042215961209709295538551920811089657222478482936943866664493902448744577298613311614027 true .nil (.node 22185751972867 true (.node 17213426691 true .nil .nil) .nil)) (.node 22644371171796394955234366044170457390674598053389794923589181045261002164538800116522794467572868014553154387636892793114969840149716638505570823525071091666513994333027217099521452253534836121890348268777639757629210650843148370677724898762366431659759116057902178960350396072481873816854933657016182050959568201889538379331512194769313483902265966537811344055795772200977476873126310773160421404679273453177706807170164 true .nil (.node 2145475174692292564518042747433596680662026455934070247924416164994778447269462680912063496657370451908604614252867270931160161570800146091990679682217686338778264344957875874647828265838055371774516587735891919751169034693183789018474687146255272694061421712390035807264890779231035063947396641047354072853870972208802527696373713211543592157408520259066609220328247653579967180142940195725052900266663266966260223427447881654082521975270331918591216494756400172386435344552932748752333690652522445418663434204884588998136933671907730868060998716680845667303626184103909020334352538131213964263226577913292137213072369725930256305247469005606066 true .nil (.node 853152474795790375281208118089038147001638984306222561334347218831590218076814336904777483000664756011423617837630634804546756733200578918338242790457779235724746988860800067431803803593775418498333023771738735499788859793582974700746035078283464098591569475337530980825529765713177817773865499318569460661922877682724691935936928146010507476661663960472817521588744930730309809702811051184655521795355658525042575642042406399582142100377561294871155298900006543570800899045168514181 false (.node 4598702638501779883748001872746381421591539696582910991 true .nil (.node 19056809630868293225092475511771903421451 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 14542433674334137963912150123872141254546332279064279416572364576555386902551896398099909179575183469834751319280384331407369148996425750775628331875919737315968007228584421331221234712501253639016310118054573939662543624363217051638014590366981435386433465556490137701856695042736711682739782094397203901095034154784054136149423969106212027251163401919207506188696792999659076273921575046139166793404743090243277406030870001365630342232143791685944152472485138828136818132977061891159008125516520109170763516264724110034151282454789643872796418675858491122461007333139510534401159535893014510756 true .nil .nil))))))))) (.node 1821460513795 false (.node 19811877512724464394605431816 true .nil (.node 123905 true (.node 4836884158379996202677255 true .nil (.node 9361569075074052 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 299764615324763483883685562673673841599425762776637899944409746486811413183615035626742270524107275784104163076641403612150491335875550300090915944022424109379805572101100988241960989463651410451224180367784234528711272009818679005054209746107836455492670430900004013510558500375967488138400746141305034480149876970398717738340533294428452651547037290585370981196581834503403895355371620829047581702122822627288660613400274182965328427597128858059900 true (.node 4836884158379996202677255 true (.node 19705814087964809139983870079718125892962317223279853062453395294547385778161046199612559078188434659606466226293792 true .nil .nil) (.node 165745765824241166636392298578953 false (.node 274104037195550196394205205008171881532173165581 false (.node 296067881819774090238774336552126361609961950504030054769559287210695652110724858339335533588220953496605 true .nil (.node 10962961410 true .nil .nil)) (.node 19056809630868293225092475511772188617739 true (.node 4836884158379996202677255 true (.node 19705814087964809140046447824907659977738811538429722334194543538096991315395918175755963608568776396064286748707872 true .nil .nil) (.node 17517644178500397586314334186012298381897429227153782469876595116645360112689831905412381386214427 true .nil .nil)) .nil)) (.node 86086424996197380 true (.node 17213426691 true .nil .nil) .nil))) (.node 172090553123826542561221205227892419952128799931843610593835741278949174157674906390346783988573376945148200598339018398215417024568647539201056142602759173132362815603722267568903624106548234310806605407961258688672611235307191066689864230755955625253333835456535799007632517497075673894874971492076524094392537708650810479622070557137835387774693050179738912056383162083370088 true (.node 4836884158379996202677255 true (.node 19705814087964809139983870079718125892962317223279853062453395294547385778161046199612559078188434659606466226293792 true .nil .nil) (.node 165745765824241166636392298578953 false (.node 274104037195550196394205205008171881532172469261 false (.node 296067881819774090238774336552126361609961950504030054769559287210695652110724858339335533588220953496605 true .nil (.node 7438697474 true (.node 17213426691 true .nil .nil) .nil)) (.node 19056809630868293225092475511772187921419 true (.node 4836884158379996202677255 true (.node 19705814087964809140046447824907659977738811538429722334194543538096991315395918175755963608568776396064286748707872 true .nil .nil) (.node 17517644178500397586314334186012298381897429227153782469876595116645360112689831905412381386214427 true .nil (.node 124941417032283140 true .nil .nil))) .nil)) (.node 58634434782893060 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil))) (.node 6214248614408325780712827683630960365657375025446904516708670362155081404347236474066426101084958203721401873969892960880043095801542069699140079093837728307365303941938905324075394824619207132038145505066995515954600065387739530486623614920678237117839541274379583255027219945286187324996105765970 true (.node 4836884158379996202677255 true (.node 187117892657617687226688260496450362083880950825998 false (.node 316020438982304880615813599180679390529249532633328961991308885010 false (.node 1046622094646241570622230939320021200493243003171836559436925241521604964995416010982925337 true .nil (.node 29334708886531 true .nil .nil)) (.node 368612307235798563907685725990769067736406872913126177328557198354 true .nil .nil)) .nil) (.node 165745765824241166636392298578953 false (.node 274104037195550196394205205008171881532171981837 false (.node 296067881819774090238774336552126361609961950504030054769559287210695652110724858339335533588220953496605 true .nil (.node 5072413698 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503407941944437770 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092475511772187433995 true (.node 4836884158379996202677255 true (.node 19705814087964809140046447824907659977738811538429722334194543538096991315395918175755963608568776396064286748707872 true .nil .nil) (.node 17517644178500397586314334186012298381897429227153782469876595116645360112689831905412381386214427 true .nil (.node 85241759480771588 true (.node 17213426691 true .nil .nil) .nil))) .nil)) (.node 40192462052893700 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil))) (.node 754542115294266842574654471 false (.node 19811877512724464394605431816 true .nil (.node 175105 true (.node 4836884158379996202677255 true .nil (.node 13021637385638916 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 13317608935465908801934190738247453128935978436998079125358366275819203596435417729061892568189309764602565875571469694751294166523435026041437069561929550341592493723325364135545201407786487947654765385005481018 true (.node 4836884158379996202677255 true (.node 19705814087964809139983870079718125892962317223279800470585141800864093906034236109935351920848154862391128977517600 false (.node 62383538165464494861497338969708752661540687273254189457710101695156393348896793623 false (.node 2894823629510621897739588750181739171086706064221733962118292888725671680132721299444685893396169878013828606855856792160217280309185865003833998028519865544737195200039061982453273737246518179574640653865885863802745628500649149415371899408398897550292364503511291842924742588929429946087252986341304912809327514681207081736745707722325038578718850791834756167322726779898658423877037535005805 true .nil (.node 7128230914 true (.node 17213426691 true .nil .nil) .nil)) (.node 19986141320195 true .nil .nil)) .nil) .nil) .nil)))))))
def atlas30Trie_13 : WordTrie := (.node 13317608935465908801934190738247453128935978436998079125358366275819203596435417729061892568189309764602565875571469694751294166523435026041437069561929550341592493723325364135545201407786487947654765385005481018 false (.node 1809693213965381325129650509451963872927251326387729688079935915565407798293 false (.node 1492364328951788421516199916596386001359901052613070134533026360193366625373423142964248 true .nil (.node 368612307235798563907685725990769067736406872913126177328557198354 true .nil .nil)) (.node 165745765824241166636392298578953 false (.node 274104037195550196394205205008171881532171662349 false (.node 296067881819774090238774336552126361609961950504030054769559287210695652110724858339335533588220953496605 true .nil (.node 3436147714 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503407941943389194 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640900359077856322011963240829703088965767394583678120291349 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092475511772187114507 true (.node 4836884158379996202677255 true (.node 19705814087964809140046447824907659977738811538429722334194543538096991315395918175755963608568776396064286748707872 true .nil .nil) (.node 17517644178500397586314334186012298381897429227153782469876595116645360112689831905412381386214427 true .nil (.node 57789769267467268 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil))) .nil)) (.node 27663113638298628 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139983870079718125892962317223279853062453395294547385778161046199612559078188434659606466226293792 true .nil .nil) .nil)) .nil) .nil))) (.node 1852264701620343785184682907871866653002754542006737982767794658165738863012521036405586522570198750178730320416994336 true (.node 4836884158379996202677255 true (.node 187117892657617687226688260496450362083880950825998 false (.node 316020438982304880615813599180679390529249532633328961991308104722 false (.node 62383538165464494861497338969708752661540687273254189457710101695156393348896330775 false (.node 111138759013551771161992971124931921279245184291110333460996896664174949444319892281283775400821557365090497720872312723981486260186927137644451066342147115 false (.node 815872733402181635262911180170641687019581337487813853013269341827978836482364077907802714373153893932020034188167919007907203354642168368894031780770143681111023176338109003483443377502774085391067975245007551731818105515167188032 false (.node 33557506 true .nil (.node 378307309121522316082849689624071369474208496768109943137975337498151414841994262590761454394728109509132205168943520546009125607951831410530650242431533816225918310815089194146996705938688423272804682705146491184753538918264028512429083686331351887772726801059848751538727993033831219113747915362388926142741236772141496863792889754418002275722655842630341720650668610500550584968754076980674803846026786937306024512628 true .nil .nil)) (.node 29094131983363 true .nil .nil)) (.node 4845865986 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 430100999613400620627780041339248320657508152400552308424440098960879913270956398416424769372682266348573 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 13593333601283 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208481957819692775349940712396645204698856438383386091426341233808840350327745495523728070510380804188978208054635501151490684580245213948387126574019059761575822641597491 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685725990769067736406872913126177328557198354 true .nil .nil)) .nil) (.node 165745765824241166636392298578953 false (.node 274104037195550196394205205008171881532171441165 false (.node 296067881819774090238774336552126361609961950504030054769559287210695652110724858339335533588220953496605 true .nil (.node 2336920578 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503407941942692874 true (.node 4836884158379996202677255 true (.node 19705814087964809139983870079718125892962317223279853062453395294547385778161046199612559078188434659606466226293792 true .nil .nil) (.node 902405784028742003861900806085667696002129795363925839880493873007983636 true (.node 4836884158379996202677255 true .nil .nil) (.node 123956014036886532 true .nil .nil))) (.node 11265 true (.node 3619386427930762640900359077856322011963240829703088965767394583678120291349 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971324403204351392224833349196109083879680610829330 true (.node 4836884158379996202677255 true .nil .nil) (.node 50737292706674001767874394726648650600132816190724199781027010247339090143862555377107992 true .nil (.node 1193074946609718660464526085559508729038460036858557342194906078522588493861289672811778780983439320266974227870751 true .nil (.node 263312879871528117141331702476368564970880608684915753725572280806596187782943747285495892700880753419069426156026637040283867904020207895858255728929780901729336857999511681846243248486145198717722095292774233410619 true .nil .nil)))) .nil) (.node 463251415371085698598357123335129061152794679402173581426753579688431691465749 true .nil (.node 10290433992910100085349751358827000549986300324433647701949907848928862185974403263840745401245002380316 true .nil (.node 946361224123777921240422641427039125832582452727340439259864529883016895442264762419135990108967271379453822114361405554554491623865863787349090403369 true .nil .nil)))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092475511772186893323 true (.node 4836884158379996202677255 true (.node 19705814087964809140046447824907659977738811538429722334194543538096991315395918175755963608568776396064286748707872 true .nil .nil) (.node 17517644178500397586314334186012298381897429227153782469876595116645360112689831905412381386214427 true .nil (.node 39347796537467908 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140046447824907659977738811538429722334194543538096991315395918175755963608568776396064286748707872 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 20060780259402756 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139983870079718125892962317223279853062453395294547385778161046199612559078188434659606466226293792 true .nil .nil) .nil)) .nil) .nil))) (.node 13373051425203204 true (.node 4836884158379996202677255 true (.node 187117892657617687226688260496450362083880950825998 false (.node 316020438982304880615813599180679390529249532633328961991307889682 false (.node 62383538165464494861497338969708752661540687273254189457710101695156393348896013335 false (.node 111138759013551771161992971124931921279245184291110333460996896664174949444319892281283775400821557365090497720872312723981486260186927137644451066341684267 false (.node 815872733402181635262911180170641687019581337487813853013269341827978836482364077907802714373153893932020034188167919007907203354642168368894031780770143681111023176338109003483443377502774085391067975245007551731818105515167188032 false (.node 33557506 true .nil (.node 319720211447957622988713180828464978470190601229 false (.node 645070020744450651070069078576433134482055452059926864188423390858862563637864232198051080030609977827420378870913131903891773770132474096764078174432210574026682737472618522919089650252697491539824766069257410717727771346462432632948620422937784814599759889666651422365684799330601361347157591546818255995645101956639791942315559201259427204495532824375132418948712107111 true .nil (.node 8571499522 true .nil .nil)) .nil)) (.node 19745564417027 true (.node 1025 false (.node 33557506 true .nil (.node 430533571248138029951258097210792269791340474684105144693881857160649706518664328439697675855654059345168994830163346927267815872213348955409114439566877511847654578416191865007760986356590819698681266724495348553980192930808897125914082627602867949458098752584 true .nil .nil)) .nil) .nil)) (.node 3285122050 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525257351478293437996954211735758322979476457772307390765604758168245838247101467 false (.node 33557506 true .nil (.node 19056809630868293225092481424120963578891 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068328660523900508437613930504576433663728509492823059 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 9159626736643 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525326112757566344534448615628201869503145278519479233865118391181452382429668379 false (.node 254369349490944695025337387525160903068029736930665759220130860536063542816555577379864 true .nil (.node 35143241647107 true .nil .nil)) (.node 11265 true (.node 1018766710508675825336904924736013155717044637271587188282503084613377677653940533326775321 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258097210792269791340474684105144693881857160649706518664328439697675855654059345168994830163346927267815872213348955409114439566877511847654578416191865007760986356590819698681266724495348553980192930808897125914082627602867949458098752584 true .nil .nil)) (.node 664607387580350786976867129785315806683556230328692254021929575424200552980739686009736957097453005631304448274478523720288292906054376510718172507136694455255151162942234098488282190962069662759632094227741097540396686678054975225990209 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685725990769067736406872913126177328557198354 true .nil .nil)) .nil) (.node 15139856758299554807063943994273315823875815629429787915779832353454320234335254 false (.node 296067881819774090238774336552126361609961950504030054769559287210695652110724858339335533588220953496605 true .nil (.node 1590113282 true (.node 1025 false (.node 33557506 true .nil (.node 19056809630868293225092481424120962046987 true (.node 4836884158379996202677255 true (.node 19705814087964809139983870079718125892962317223279853062453395294547385778161046199612559078188434659606466226293792 true .nil .nil) (.node 902405784028742003861900806085667696002129795363925839880493873007123476 true (.node 4836884158379996202677255 true (.node 19705814087964809140046447824907659977738811538429722334194543538096991315395918175755963608568776396064286748707872 true .nil .nil) (.node 17517644178500397586314334186012298381897429227153782469876595116645360112689831905412381386214427 true .nil .nil)) .nil)) .nil)) .nil) .nil)) .nil)) .nil)))
def atlas30Trie_14 : WordTrie := (.node 13373051425203204 false (.node 165745765824241166636392298578953 false (.node 77153427485914277494095116987470554328430154213314195852638225 false (.node 280653997446795473992001780133949628256305874543630 true (.node 17213426691 true .nil .nil) (.node 11265 true (.node 3619386427930762640900359077856322011963240829703088965767394583678120291349 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971324403204351392224833349196109083879680610829330 true (.node 4836884158379996202677255 true (.node 12858643671374503870512972132544248344309885695771574987283473 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) (.node 50737292706674001767874394726648650600132816190724199781027010247339090143862555377107992 true .nil (.node 1193074946609718660464526085559508729038460036858557342194906078522588493861289672811778780983439320266974227870751 true .nil (.node 263312879871528117141331702476368564970880608684915753725572280806596187782943747285495892700880753419069426156026637040283867904020207895858255728929780901729336857999511681846243248486145198717722095292774233410619 true .nil .nil)))) .nil) (.node 463251415371085698598357123335129061152794679402173581426753579688431691465749 true .nil (.node 10290433992910100085349751358827000549986300324433647701949907848928862185974403263840745401245002380316 true .nil (.node 946361224123777921240422641427039125832582452727340439259864529883016895442264762419135990108967271379453822114361405554554491623865863787349090403369 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 4810989767569533906927774835853075198941903196999000220396835974130429647312870048830481126318575660972753554463 true .nil (.node 414810261788611470124056296023647511114687390557262795773639188670702726490854722641011565812915096129547972803743929373298005266299780374544949758359063384197566171135171685357586915790979876279970953674281607808881334480221972419475908018408656144953054165817491831426020740005813809500984341618522030083417594700410051438669454492127034996761776833955257592963095072869479 true .nil .nil)) .nil) (.node 3358042836675683455547291670192177603647905128879438402834789207578750334680714648899798490724691506815882121475406570503824916385687072170860225610390555937178086654189914363262915533692113364480600255558474170572624367749688780104098392145324428258181029632470632163654070512438121692200598777046121229883155423198759788425780206610380958909496759814447326825572 true .nil .nil)) (.node 17517644178500397586314334186012298381897429227153782469876595116645360112689831905412381386214427 true .nil .nil)) (.node 570933311845291764891325511690901093491794728141984539327595325315940904460539856994135126502670556927289850296496602576759307524707787260471489517355501452777403769522105450133127566401225840618393155346881138420354108 true .nil (.node 9142771851975109184655077945663462267462866262595744598918550165772769579257128285515767842837222208510934901777776305706955368597399068495663414694775702199235680279735131436492029015414922515065594127773813996301556248128373539109056023618 true .nil .nil)))))) (.node 1379297032247287099543401356657674754861978891018207259692809703595348177631199800234232409450750213137499209373526518422045731 false (.node 33557506 true .nil (.node 102554495816375929507658492347239846074347465346242826924518790576225587285862935964865802027631643 true .nil .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092475511772186743819 true (.node 4836884158379996202677255 true (.node 19705814087964809140046447824907659977738811538429722334194543538096991315395918175755963608568776396064286748707872 true .nil .nil) (.node 17517644178500397586314334186012298381897429227153782469876595116645360112689831905412381386214427 true .nil (.node 26818448122872836 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140046447824907659977738811538429722334194543538096991315395918175755963608568776396064286748707872 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 15555771429624836 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 187117892657617687226688260496450362083880950825998 false (.node 316020438982304880615813599180679390529249532633328961991308917778 false (.node 1046622094646241570622230939320021200493243003171836559436925241521604964995417007734189081 true .nil (.node 30159585954819 true .nil .nil)) (.node 368612307235798563907685725990769067736406872913126177328557198354 true .nil .nil)) .nil) .nil)) .nil) .nil)) (.node 408968575051382176578162690789498737540398816619831401023184543656160750992405 false (.node 338114860612961227620074115207028685724901624086200208419741284557049762001054959077711887616305176504527685404939839231010 false (.node 524466773831028559226301536638638299305053559477121679590959654801824213014998266129755581302948083017528733822671252137598039306426758134284641968074605564979138824132968928305 false (.node 42110994735126789028820189884833871503850315296772011175635776649661935244981329563519614808384805300193113537266715227852808343905148408790897150539428830399198453838529181409636086898833263812502840411193 false (.node 1122730136352973604430664519713472026755774744130574 false (.node 6946560324089486640902477981271830409895842553335077429177379781173584967657703336697998019699778117764150149006143715254972414140329738598222555705236255219461887341902231952857427936785254487380820501394834149433902517926628581905906610665895228067124047126700093319370129542888871590572835522770500123294209532054147695706 false (.node 33557506 true .nil (.node 44755728909908680782721955742977401146051157001454966900942731267980286593001778486044025717244836079297348677079044247494542895652804174089660777513 false (.node 12827332154936581399012329526303016607425343044802787837866881079832920849438121683134648660086459904191266912844021359731278901371591941137641543281946455084229207614629079066307295308554132332395438773503443816704344924223463122293769000298367426847077795405484641221298763121996607062840434578383562049169080819197216051931039246282541692660814828367850147165222652319288574236239286988414087954413175619708492355742365301673570837328046697250207962106911512467855226945994835527425063053276964579690703001223873561676289551977310873289075584187955646161925492896891407519 true .nil (.node 9628773378 true .nil .nil)) .nil)) (.node 1328129 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503407941944046602 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 78056692248036529049978779696218878036179980 false (.node 414140797824859183711157165652051232551990647130420085963016270095642630431853920750108390553162163321857757458919042951411308490114631933542046670743865170958458695205003046502834190448530073520982527030959908032314809315915111535004107408209788125429714800755265913388795260819226758047109240834195303545030190302296 false (.node 33557506 true .nil (.node 44755728909908680782721955742977401146051157001454966900942731267980286593001778486044025717244836079297348677079044247494542895652804174090415754281 false (.node 46476829910684947792340341910735634145350930390247313937155087607700679552624291379990137015588675519146215980517639338193677276429911017862396719817105054301840244700337241760912472430865242278883578805230114067315432416929449883549702479516417600588684853043469804772273028056763209844032029390407321245681079056991539227717543482891290063388293990325783527770061448751066073751125354925941014751937346652576956257055528801175751385388844915634952691768155694134325203898565267931972605685339233038509682025800154870700224508921721891808895693337971279269019 true .nil (.node 9637166082 true .nil .nil)) .nil)) (.node 22323241276419 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 3008211970 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346902507932479567310011536294733134614212407253402895887783107751573455897 false (.node 33557506 true .nil (.node 2667649323338787602348444208084189960125157654372153693493767456291931068480120807054282767608453993755420963590088143795403414705562842295335 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 12858643671374503870512972132544248344309885695771574987283473 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 8437828893699 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 213899221110820790035804578255499999961196198171698457748926238639740969039433590211005787366928904074055809334029017243111172939353378699972118735141643595988075920895805954606283875388265525 false (.node 15114549764784627002949140052277143219331904704649709067804324014638867981274134 true .nil (.node 32840383960067 true .nil .nil)) (.node 11265 true (.node 187117892657617687226688260496450362083880950825998 false (.node 14543559005047421006842304913789660119333146236644585267011629600384696886755172845829444713490446459499825827790385208332506079432972046492416516217851602445005308626519513133116127672178316793331334878820273265331732545825313993362708330054535082774046465330412775036411997342189092945417038732632557044460891433944469185357382940490519791023407828134041677610813443853519976 true .nil (.node 19056809630868293225092475511772186412043 false (.node 4836884158379996219444231 true .nil (.node 471257513686052907425914283086890546005165524434290165519248518031166203387535408328718213276773113232098626505757928944631147784941653449788133279047074330558430979682376828173152777593143003037731822513125222204296296422329897531076163493962682891663496222272578740686440802853128191706127428794642593334690581506290617433 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 5000764218371 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 139575754321584322177043954287110974744202387925415171733921455797990875340614080388392432130287930373537094745570520484490174920995669030 true (.node 4836884158379996202677255 true (.node 19705814087964809139983870079718125892962317223279853062453395294547385778161046199612559078188434659606466226293792 true .nil .nil) (.node 165745765824241166636392298578953 false (.node 157164307486321364509478672634523320994453727061958076540443729223207961469945865162906029621739273196503121451803594261592104135049875568765833524022314 true .nil (.node 19056809630868293225092475511772188773387 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 91576802503562244 true .nil .nil))) (.node 11265 true (.node 215732242341683068328660523900508437613930504576433663728509492823059 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666177275393814947524132261745509232304872464 true (.node 4836884158379996202677255 true (.node 766434888325602046876620892349559525766175302594212879 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) (.node 608027143016127321207956959814733862566692796377492257640168406774055009907343388555743186008577234262473655361811796110511564428538228513692153408581405723332914119209157104450700338 true .nil (.node 14289749267962241905210217481043162766130327265646095671628223598933953459854097429908279671265491279985202513149895456198791098572355910639790599946487003794284343717831832713111450487699097233587542492722233 true .nil .nil))) .nil) (.node 5102994380597115807105930279468776233121236180521624291321348140994417379855937964768679816206462877936530997708561903125466765377447959739361904427616143157504134154060847 true .nil (.node 117394023394615954188674908623029982113548998234775155144284345383155713283033183273978498399545220973756600443068135858502510185337588765684192870002854591021051633500141253318574294113954123756598 true .nil (.node 10776566453218885018818604599375416967119108895043316115024233983743968930243890832385949978524542834338167913071136471721039141230768851044833260884504832738350382417839567634680342385721625416093108659257642410799357307056608732530761055947843 true .nil .nil)))) (.node 82114004631359069229693854680502589478959646786463825987277738119401493259976222173928398672535578430356516388611296289 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 58308062514042215678872846915956371162913919470227742364018280559029617859819823511350451408689421148892369589370570808521178893774065948369521295191601751767932769248499166391524955441927416350767171575759777960522651977670233200680999146961789909121419255353845797649694597230614178969128858114937694479474044203530868393793572278213725 false (.node 1250033091803949508264859394357290444901515085365289581126940367360285482665006628041887472866442205649678763530652954493365579525663980945784141886003128350694441883368589335728786315513307604100344501386773162487262280381374452575678893280825110122126657940788481533101351745275114575 false (.node 10664965512274809016341287466622880366740582286581194533784125038761228718314212699870331801448813865602564905560395628540866554452171424855752092323232011011567269553362279543204809781041144335749810503029949433158683335041004613237982715082465793719692948618063809342585268421759395249392837075586757039674529698993617096926875255784254527819757439617070374459081440932371891305 false (.node 33557506 true .nil (.node 33670468160340089643965689947860392517678996623541923290856556467731796177777455752140268405393024113506836081695 true .nil .nil)) (.node 5668162562 true (.node 17213426691 true .nil .nil) .nil)) (.node 760833 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503407941942858762 true (.node 4836884158379996202677255 true (.node 19705814087964809139983870079718125892962317223279853062453395294547385778161046199612559078188434659606466226293792 true .nil .nil) (.node 902405784028742003861900806085667696002129795363925839880493873008274452 true .nil .nil)) (.node 11265 true (.node 3619386427930762640900359077856322011963240829703088965767394583678120291349 true (.node 4836884158379996202677255 true (.node 215732242341683068328660523900508437613930504576433663728509492823059 true .nil .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)))
def atlas30Trie_15 : WordTrie := (.node 133429589197900977026493485962395355435482399059743987360030727241561288883339721585551782937 false (.node 62383538165464494861497338969708752661540687273254189457710101695156393348895775767 false (.node 15557653197048039094599961410477754993933888522223479356582016707789728479873222160346778633833541161549807191922566771409982661121580829770515978710531378848746720202967555407103625334995789306515015439710378942435260675292338156575394576683184747194614855 false (.node 2405494883784792397552465074534615460101608406528716222404435240112266098818002616291245100681699255310929331231 true .nil (.node 463251415371085698598357123335129061152794679402173581426753579688431691465749 true .nil .nil)) (.node 2110366722 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 139575754321584322177043954287110974744202387925415171733921455797990875340614080388392432130287930373537094745570520484490174920996248614 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 215732242341683068328660523900508437613930504576433663728509492823059 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666177275393814947524132261745509232304872464 true (.node 4836884158379996202677255 true .nil .nil) (.node 608027143016127321207956959814733862566692796377492257640168406774055009907343388555743186008577234262473655361811796110511564428538228513692153408581405723332914119209157104450700338 true .nil .nil)) .nil) (.node 5102994380597115807105930279468776233121236180521624291321348140994417379855937964768679816206462877936530997708561903125466765377447959739361904427616143157504134154060847 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 5997557441539 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1761693694416488942096112288456893221211602392249624396833099846047593734429106644679564549026156638552110110 true (.node 17213426691 true .nil .nil) (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 4378445218288689812107513083593958523707167118613240099355106426653001952348877481676658185918536835652515317917528996730088797892219642644313340436017665304181678411170863 false (.node 2812375057750662011817086548979318465820178322220500308546102566373854901643107381082567512931207706712704556602008705278024833001664356026457281987401196745260487162379330652995904153259949243426325715383032056716348 false (.node 264150598555571396084457312687966867385169521883698349103668938686887014273603002337608267850807804996958703346921069888489225744370654278162831160568322064123588997635196695129078901829851625037772017451438422251408675743489175017889968554049366858526741104520265 false (.node 21376436713224942848879613717485042625439987262112489932413355928513780855601051071268067803817026298227671267203155443570312892520714578260093281221514590558639517698105121027715977819607401394830531426791690197863713794688140520302798741958550481932470091598749290865864036561991025463133265 false (.node 1122730136352973604430664519713472026755775843523598 false (.node 3557704409330724065656809263063344484137286459267819995887130250929185160885044904922453408971666878264032967369093251295430034995163340160151998644743350388178392757402081799923791632547381918738691338345576165157282647479029037294156404645980184696487014269745135844621966082366686494581766755240115008505583578472914668304405730836496861817054834424501676223142732618721159795470911879347621779598589097413746 true .nil (.node 1903617 true (.node 17213426691 true .nil .nil) .nil)) (.node 78056692248036529049978779696218879135573004 false (.node 212102225805110122308544344871569150747185158038175048482982907746669141172499019000443648936241091836019562634248382171113358103732914556898135231362910532564126692915804519104405806810415184822951099579889898615702978601298190330247728895111312890689878628087045708512762038674145895915894574380101706405246315737857161460983328087127008535132256880985631998767464704443700984422238503433707210556836976 true .nil (.node 31981197513731 true .nil .nil)) .nil)) (.node 4317234178 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346901429113363714610179033146716477819295044303558729236221444297032993817 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 12149779864579 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 187951983690921276983356096236538542412990026377333165197575912194006063451772543485567716908662413170960447006220656924930345653675447120196201817511637873462263934256050502724664956437239563776968154287239583914527478641910201359333401641916524789859981018326650573918479849703264967829010024496147723975527752832674179434120023230222422479585938529 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 6856802640899 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1164578131874164266568434689836392412416442805237198407658164953848905441191380935416547641839083718656822609894750687737569720254202993576326806486371963631036993653762516181996106076753595958026493451667197811409863404405028023360 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 12858643671374503870512972132544248344309885695771574987283473 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 187117892657617697447378774404933956805741502411790 true (.node 4836884158379996202677255 true .nil .nil) (.node 437582346946797965947656867047619719238782907496486265679065288671929148823548208572801174845200175561065719859863780542122457466526341991678843663431803046598728890965680911125915280114544912422097285083461419971160489973885821861518005229336713492930267132290142712906 true .nil .nil)) .nil) (.node 3633916801686764607601024274825037526871214889796415920293575092652316174234712630721176669961398056935857060258242256920762215827821820758849060559166550997724564645566927835601141837124691527844012842672528623585387925273915368559502549665862021177569326151 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 2988314363913193588258237263848828774841468213279759289172572674975797208164611841074959171493549594924266409145794678468095277058393790329247563563431400865377652175915769233206119324761740176262034689321625244016547088983730486161027387051691921614521732167 false (.node 1396984579523038673211783804988954731176330767087313538428439210917436558872124517389070006194134687205764043410248709504004202486089278293293703693529776910050592960123683322341310366649623778573206379304344362431248530350055223364446399951812962112299783910203736170473126511347428144798346375125087316 false (.node 7992410608927653665941205514427599632239136198561240522366559369232853555530343636386270223817902392083674586172464233151567502035120267403233487750371466423055736911439691337928272734490591718989034523596479587228080545113307233893350826646834087075200242966844395694715022881000829006170116645122147274340565638794128329813082935653374854239 false (.node 652578242908951991786399966429219492241948259928797336463345898009563165165376978175350908501507695163567552555699346797471429944642374138313715624657581385315741622349392749665968966922617946715897272844991209872431536937986089745714563277559986441301979000910090589558641691583815662187050108732747732199749350921757972215633520523503697699625793445764291207405808649319 false (.node 1122730136352973604430664519713472026755777480002574 false (.node 6556862443382397216315541220038320209348957970992466319387143268797444440822134115195189752414981297254522394919532398630787586418878469070295449440997796132588261625470743263345370208739876365438466398831017582827771374280358480352615939716464181927365554019154992766049281080083860600905674731770690758710335659233412414432501636637696562271703130103734793367367169945007516516820057517543797598200766106718448743212768054908444387850775735825069286835648950795682687491516326218886 true .nil (.node 2755585 true .nil .nil)) (.node 52956987908272679933042932774714155027530139852766517395332886509852545160239499171630158460114149961283492177261697830246110458249990252827608160478841078816887087782177298611232702032031038917943532440419392713746659679003499418896586137887206207352798858225855280638792273451063629698804669357498034032605941128603401724840910551525403465968437369632834235756658731061669681741561999499357316268143026798298317492923655858342499316129085845343400664773368826332973462632681142192684502643364960451668150727872820022416 true .nil .nil)) (.node 6305909762 true (.node 17213426691 true .nil .nil) .nil)) (.node 17511535313923 true (.node 17213426691 true .nil .nil) .nil)) (.node 9915725593603 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 579171765595722680033273357268177662998668871279150678740289819151994533489869964652852795847140725029840731599371227752963202551053417409874111693659081025150043036439104654828515095876112710268357793279691951238345851568538641332535956760888900145362946757763802931451116533627685318860386677968285254657447599184984 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 766434888325602046876620892349559525766175302594212879 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 883414745777278465730883063541370451987299052596173610093273100486437452649144949076868791973441458854930929916950512886928325096182317203260735187362129588168918543373476449837382934264240751558767666114940389310261510958301446984112259652871148122450533044650904503553099 false (.node 524466773831028559226301536638638299305053559477121679590959654801824213014998266129755581302948083017528733822671252137598039306426758134284641968074605564979138824132969235505 false (.node 939106563644727090675168002366380410732374219164430314352184565594636046905557231828992984419056164181616620435033116240494278221139772235768544100381824908037310488507821247227488221833133864461974873325561342298256997329914418856425959382240767045 false (.node 436212209762744337112922730345892380955318320977901079457690679178173293373161228454299315776034148604331843651282256222095173371685172925894875518236946731793403932362676061377676368903892088598157902866776903683107426812239662623296760800831649131933739967216496014044322935073878643759004889411704227363429168893301245061039883562527431388786869605503000930624886269932705019468275194856918388947504116313912862770798780975125991861679023103502852269961275085304081988616548445224115265754567786896412414564786279401558604147687074060769539993414043344361441335666762558024368657384135843341398366756767049736988152558124253505986302220826772768699617694868958597845387599352583379863761676657378977030214709628644810456169969842136790948136865536116263055480363145845621572155655650340326515679355593214453677874491945347550324236675049464720580253940359431600486359864848698328230776147092041832672403853420626301876292264693984518783174920831383273415821570586809074844614835126694177408240231824950100777149244924497180 true .nil (.node 27409992940547 true .nil .nil)) (.node 4527010818 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 12630975636483 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 7518848943853607868277686120368525267757237717955361939842879915999358119286019711054853322308786043278181424896078376397722726584226062363535919317122828509145643407922495997005060194696244 false (.node 1864598965942304991967327067044745828596892773811764944307172510664542588616434805899830657195069845370514139810395655140047914168857172701856280280637212979870765 false (.node 1250033091803949508264859394357290444901515085365289581126940367360285482665006628041887472866442205649678763530652954493365579525663980945784141886003128350694441883368589335728786315513307604100344501386773162487262280381374452575678893280825110122126657940788481533101351745275378767 false (.node 102593026659908556179409514170723152300351756912976168757178523250051844256266250250986380311897286488187959788621367191044665223125822688350991130816378269145762013007475751077576794820253634716125343196678170983761177484260443243733130968752140662579664338686065311545426614792687771101343673124943112621541087743798227237857943013578932979798988599613064343015151473420077405935867723347429839723981775958197103408776206489540828902652770966858345511679249074683944571134909834275584834696 true .nil (.node 6851322882 true (.node 17213426691 true .nil .nil) .nil)) (.node 939009 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503407941943225354 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640900359077856322011963240829703088965767394583678120291349 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 2622211074 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 139575754321584322177043954287110974744202387925415171733921455797990875340614080388392432130287930373537094745570520484490174920996615206 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 215732242341683068328660523900508437613930504576433663728509492823059 true (.node 4836884158379996202677255 true (.node 12858643671374503870512972132544248344309885695771574987283473 true .nil .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 128194696172722260932861621826445143764233291005280116469605469162340120399374268874211959104486841071653893680909811003004967222114475963024947487140668250668290966958800834035832495806544213364902675305620815053114832863014315410413796893792296006534711969331339766367693687607143498075978453405818439541321023697634480433586159064116317 false (.node 41360868041003002432101232085379406487339787717906397074770133815042669800448900080685170746484087899008036459159706806044182403790146715117989036138527935803322538988764488383638726703955982311772061592265422640634481441977429500183233954922138348505617143223276692619213452576934645416000848632805447012405742077435651379985072764629899691048630028943443190664699823207502287424618 false (.node 243996608793861356127169903539169530429332162826890546307118407674417922461028551296306459466839758456388334644964887144058054203133545496146983864976692507137882585062870818251394883945999245695008895094637652360303070172638070437983814695154915611633630264000771729671838551007634322815891965199465686095466959273575677687409811640491268801285322115414353901994955611867293062051931236698613201580769102109011859980520565 true .nil (.node 25657151206403 true .nil .nil)) (.node 14418160342019 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 87687221775946291225262379598269114144771355759799790791478664941973591322220351472896061579214128259241322632260077563508609494291873675952305169903217757938131605251846453709082307437755161321169972327266428961789360356087555105523789213660449595242028620037531264564245063327136103963620134162541951034389481380207580925834513851428904841967310127186503086672923249323527213413032383028107308741061951962629563576825308995442487217621569484430429270676710527 false (.node 4431711648496109315530494577745560734964344265259534081755660176840659806063320668466558833118858318919855509131217724470279653986067250886061901552385422027367303308549184156666704617042215961209709295538551920811089657222478482936943866664493902448744577293973337242699 true (.node 17213426691 true .nil .nil) (.node 17992731085827 true (.node 17213426691 true .nil .nil) .nil)) (.node 329518969691655292339191743582639281385848852418563836888485545136223695074132412505027524713264836675853503222415642712657715894597882848837919642756912677818239816886885340493193540220597586039953577983799037721898794564813555490076031110400311178233228799332605252280342335470513699937945546946374554695788075360026245170323995913630838679124513386891504983298302572816864658279901934629894406020747169352817 false (.node 5020696088451491297712150708093950590867415497559788333503951998155082917621728532363977681684161467585079154006384687163272276155122272680030625836423445616944978895220807239216623971177708273895584804430637165188554813890117641134885961540060266153367261535297119273629622813482033394731074633755014710357290278415857143053480914201615108978461712127695078890789741119722291944204053587773984915107620215664013461344797266484573097806133153179179854523139657702529 true .nil (.node 21120297999363 true (.node 17213426691 true .nil .nil) .nil)) (.node 31220772866687803827779756792494978881761583847896985359321350770111580601507196565392419821835507928460787141417200777958498824894197548448438169466938217210965585326744998378094580633304654791929593014878510726720109737553630679299744764957799237076854067161767100438954232656848545069040798131716351386477922965551297641597538505616009819749284655831675761442285840946423809220766127629395529224226822654109276822818325041648968500889464222107071203860052630951197866591289242915115518417624443033399634211744481421165065456762498519209635541726032470866683087429612482378933819391112977817294108942053457390474393756098728863972527 false (.node 134090399146670773926687448215942955391596551656680821471696597714443338397500569741877914979361293098904498605926045691858208720223652312201807322421336172416353478202396572549751624173459307237290333833835234874516348570763699937391267782432491195023442719507229264959703997319493204415581379700409611205422927284227070520993332037370781374249335905 true .nil (.node 26138346978307 true .nil .nil)) (.node 853152474795790375281208118089038147001638984306222561334347218831590218076814336904777483000664756011423617837630634804546756733200578918338242790457779235724746988860800067431803803593775418498333023771738735499788859793582974700746035078283464098591569475337530980825529765713177817773865499318569460661922877682724691935936928146010507476661663960472817521588744930730309809702811051184655521795355658525042575642042406399582142100377561294871155298900006543570800899045168514181 false (.node 4598702638501779883748001872746381421591533234980199439 true .nil (.node 19056809630868293225092475511771903036427 true (.node 4836884158379996202677255 true (.node 194548402498834978734682929291983557248666015331859832254230757618277973113880244082560299819594565286821385689667697191939237084668860624549416396195249424028522869789867425566420799836659813052668099539125377040693246688191212670901418058125413686828543604053516772566269725370182504814941498999914530384262078910735054355554025216768941271768896236955145989031719733915254109994793142507406817522826001241916715636805020591571385886224341083726765307689599876320935025934211300131030761926633230137743135955346688977784394490357689128995737193073486699492272157670217412687690913 true .nil .nil) .nil) .nil)) (.node 14542433674334137963912150123872141254546332279064279416572364576555386902551896398099909179575183469834751319280384331407369148996425750775628331875919737315968007228584421331221234712501253639016310118054573939662543624363217051638014590366981435386433465556490137701856695042736711682739782094397203901095034154784054136149423969106212027251163401919207506188696792999659076273921575046139166793404743090243277406030870001365630342232143791685944152472485138828136818132977061891159008125516520109170763516264724110034151282454789643872796418675858491122461007333139510534401159535893013941412 true (.node 4836884158379996202677255 true .nil .nil) .nil)))))))))))

def atlas30Trie : Fin 16 → WordTrie
  | ⟨0, _⟩ => atlas30Trie_0
  | ⟨1, _⟩ => atlas30Trie_1
  | ⟨2, _⟩ => atlas30Trie_2
  | ⟨3, _⟩ => atlas30Trie_3
  | ⟨4, _⟩ => atlas30Trie_4
  | ⟨5, _⟩ => atlas30Trie_5
  | ⟨6, _⟩ => atlas30Trie_6
  | ⟨7, _⟩ => atlas30Trie_7
  | ⟨8, _⟩ => atlas30Trie_8
  | ⟨9, _⟩ => atlas30Trie_9
  | ⟨10, _⟩ => atlas30Trie_10
  | ⟨11, _⟩ => atlas30Trie_11
  | ⟨12, _⟩ => atlas30Trie_12
  | ⟨13, _⟩ => atlas30Trie_13
  | ⟨14, _⟩ => atlas30Trie_14
  | ⟨15, _⟩ => atlas30Trie_15
  | ⟨_ + 16, h⟩ => False.elim (by omega)

def W_Atlas30 (w : Word) : Prop := ∃ (c : Fin 16) (ns : List Nat), TrieMem ns (atlas30Trie c) ∧ w = decWord ns
def B_Atlas30 (w : Word) : Prop := ∃ (c : Fin 16) (ns : List Nat), TrieMem ns (atlas30Trie c) ∧ w = invWord (decWord ns)

theorem Atlas30_inv_iff (w : Word) : B_Atlas30 w ↔ W_Atlas30 (invWord w) := by
  constructor
  · rintro ⟨c, ns, hm, rfl⟩; rw [invWord_invWord]; exact ⟨c, ns, hm, rfl⟩
  · rintro ⟨c, ns, hm, hw⟩; exact ⟨c, ns, hm, by rw [← hw, invWord_invWord]⟩

def atlas30ObsU : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 63, .neg 47, .neg 53, .pos 1, .pos 47, .neg 52, .neg 70, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 72, .neg 47, .neg 53, .neg 58, .neg 65, .pos 1, .pos 58, .pos 53, .pos 47, .neg 64, .neg 76, .pos 1, .pos 64, .neg 47, .neg 53, .neg 58, .pos 1, .pos 53, .pos 47, .neg 63, .neg 71, .neg 92, .neg 98, .neg 108, .neg 120, .neg 1, .pos 7, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 63, .neg 47, .neg 53, .pos 1, .pos 47, .neg 52, .neg 70, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas30ObsV : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 15, .neg 21, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨1, _⟩ => [.pos 900, .pos 744, .pos 615, .pos 506, .pos 70, .pos 52, .neg 47, .neg 1, .pos 53, .pos 47, .neg 63, .neg 1, .pos 71, .pos 63, .neg 47, .neg 53, .neg 1, .pos 58, .pos 53, .pos 47, .neg 64, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 76, .pos 64, .neg 47, .neg 53, .neg 58, .neg 1, .pos 65, .pos 58, .pos 53, .pos 47, .neg 72, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 81, .pos 72, .neg 47, .neg 53, .neg 58, .neg 65, .neg 1, .pos 73, .pos 65, .pos 58, .pos 53, .pos 47, .neg 77, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 94, .pos 77, .neg 47, .neg 53, .neg 58, .neg 65, .neg 73, .neg 1, .pos 78, .pos 73, .pos 65, .pos 58, .pos 53, .pos 47, .neg 87, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 95, .pos 87, .neg 88, .neg 419]
  | ⟨2, _⟩ => [.pos 106, .pos 97, .pos 91, .pos 85, .pos 70, .pos 52, .neg 47, .neg 1, .pos 53, .pos 47, .neg 63, .neg 1, .pos 71, .pos 63, .neg 47, .neg 53, .neg 1, .pos 58, .pos 53, .pos 47, .neg 64, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas30ObsM1 : Word := [.pos 1]
def atlas30ObsM2 : Word := [.pos 52]
def atlas30ObsM3 : Word := [.neg 47]
def atlas30ObsPre : Word := [.pos 3, .neg 5]
def atlas30ObsTail : Word := [.neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
def atlas30ObsP1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 7, .neg 2]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 64, .neg 47, .neg 53, .neg 58, .pos 1, .pos 53, .pos 47, .neg 63, .neg 71, .pos 1, .pos 63, .neg 47, .neg 53, .pos 1, .pos 47, .neg 52, .neg 70, .neg 85, .neg 91, .neg 97, .neg 106, .neg 1, .pos 7, .neg 2]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 47, .neg 52, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas30ObsQ1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 53, .pos 47, .neg 62, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨1, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 70, .pos 52, .neg 47, .neg 1, .pos 53, .pos 47, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 70, .pos 52, .neg 47, .neg 1, .pos 53, .pos 47, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 120, .pos 108, .pos 98, .pos 92, .pos 71, .pos 63, .neg 47, .neg 53, .neg 1, .pos 58, .pos 53, .pos 47, .neg 64, .neg 1, .pos 76, .pos 64, .neg 47, .neg 53, .neg 58, .neg 1, .pos 65, .pos 58, .pos 53, .pos 47, .neg 72, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas30ObsP2 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 70]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 64, .neg 47, .neg 53, .neg 58, .pos 1, .pos 53, .pos 47, .neg 63, .neg 71, .pos 1, .pos 63, .neg 47, .neg 53, .pos 1, .pos 47, .neg 52, .neg 70, .neg 85, .pos 1, .pos 70]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 47, .neg 52, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 70]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas30ObsQ2 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 47, .neg 1, .pos 53, .pos 47, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 71, .pos 63, .neg 47, .neg 53, .neg 1, .pos 58, .pos 53, .pos 47, .neg 64, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 76, .pos 64, .neg 47, .neg 53, .neg 58, .neg 1, .pos 65, .pos 58, .pos 53, .pos 47, .neg 72, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 81, .pos 72, .neg 47, .neg 53, .neg 58, .neg 65, .neg 1, .pos 73, .pos 65, .pos 58, .pos 53, .pos 47, .neg 77, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 94, .pos 77, .neg 47, .neg 53, .neg 58, .neg 65, .neg 73, .neg 1, .pos 78, .pos 73, .pos 65, .pos 58, .pos 53, .pos 47, .neg 87, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 95, .pos 87, .neg 88, .neg 505]
  | ⟨1, _⟩ => [.neg 47, .neg 1, .pos 53, .pos 47, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.neg 47, .neg 1, .pos 53, .pos 47, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 120, .pos 108, .pos 98, .pos 92, .pos 71, .pos 63, .neg 47, .neg 53, .neg 1, .pos 58, .pos 53, .pos 47, .neg 64, .neg 1, .pos 76, .pos 64, .neg 47, .neg 53, .neg 58, .neg 1, .pos 65, .pos 58, .pos 53, .pos 47, .neg 72, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas30ObsP3 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 70, .pos 52]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 64, .neg 47, .neg 53, .neg 58, .pos 1, .pos 53, .pos 47, .neg 63, .neg 71, .pos 1, .pos 63, .neg 47, .neg 53, .pos 1, .pos 47, .neg 52, .neg 70, .neg 85, .pos 1, .pos 70, .pos 52]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 47, .neg 52, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 70, .pos 52]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas30ObsQ3 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 1, .pos 53, .pos 47, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 71, .pos 63, .neg 47, .neg 53, .neg 1, .pos 58, .pos 53, .pos 47, .neg 64, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 76, .pos 64, .neg 47, .neg 53, .neg 58, .neg 1, .pos 65, .pos 58, .pos 53, .pos 47, .neg 72, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 81, .pos 72, .neg 47, .neg 53, .neg 58, .neg 65, .neg 1, .pos 73, .pos 65, .pos 58, .pos 53, .pos 47, .neg 77, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 94, .pos 77, .neg 47, .neg 53, .neg 58, .neg 65, .neg 73, .neg 1, .pos 78, .pos 73, .pos 65, .pos 58, .pos 53, .pos 47, .neg 87, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 95, .pos 87, .neg 88, .neg 505]
  | ⟨1, _⟩ => [.neg 1, .pos 53, .pos 47, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.neg 1, .pos 53, .pos 47, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 120, .pos 108, .pos 98, .pos 92, .pos 71, .pos 63, .neg 47, .neg 53, .neg 1, .pos 58, .pos 53, .pos 47, .neg 64, .neg 1, .pos 76, .pos 64, .neg 47, .neg 53, .neg 58, .neg 1, .pos 65, .pos 58, .pos 53, .pos 47, .neg 72, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private theorem atlas30Trie_0_ok : checkTrieNfa4 m4_3 atlas30Signed atlas30Trie_0 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas30Trie_1_ok : checkTrieNfa4 m4_3 atlas30Signed atlas30Trie_1 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas30Trie_2_ok : checkTrieNfa4 m4_3 atlas30Signed atlas30Trie_2 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas30Trie_3_ok : checkTrieNfa4 m4_3 atlas30Signed atlas30Trie_3 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas30Trie_4_ok : checkTrieNfa4 m4_3 atlas30Signed atlas30Trie_4 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas30Trie_5_ok : checkTrieNfa4 m4_3 atlas30Signed atlas30Trie_5 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas30Trie_6_ok : checkTrieNfa4 m4_3 atlas30Signed atlas30Trie_6 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas30Trie_7_ok : checkTrieNfa4 m4_3 atlas30Signed atlas30Trie_7 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas30Trie_8_ok : checkTrieNfa4 m4_3 atlas30Signed atlas30Trie_8 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas30Trie_9_ok : checkTrieNfa4 m4_3 atlas30Signed atlas30Trie_9 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas30Trie_10_ok : checkTrieNfa4 m4_3 atlas30Signed atlas30Trie_10 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas30Trie_11_ok : checkTrieNfa4 m4_3 atlas30Signed atlas30Trie_11 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas30Trie_12_ok : checkTrieNfa4 m4_3 atlas30Signed atlas30Trie_12 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas30Trie_13_ok : checkTrieNfa4 m4_3 atlas30Signed atlas30Trie_13 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas30Trie_14_ok : checkTrieNfa4 m4_3 atlas30Signed atlas30Trie_14 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas30Trie_15_ok : checkTrieNfa4 m4_3 atlas30Signed atlas30Trie_15 true [0] m4_1 false [] = true := Eq.refl true

private theorem atlas30Trie_all_ok : ∀ c : Fin 16, checkTrieNfa4 m4_3 atlas30Signed (atlas30Trie c) true [0] m4_1 false [] = true
  | ⟨n, hn⟩ => by
    match n, hn with
    | 0, _ => exact atlas30Trie_0_ok
    | 1, _ => exact atlas30Trie_1_ok
    | 2, _ => exact atlas30Trie_2_ok
    | 3, _ => exact atlas30Trie_3_ok
    | 4, _ => exact atlas30Trie_4_ok
    | 5, _ => exact atlas30Trie_5_ok
    | 6, _ => exact atlas30Trie_6_ok
    | 7, _ => exact atlas30Trie_7_ok
    | 8, _ => exact atlas30Trie_8_ok
    | 9, _ => exact atlas30Trie_9_ok
    | 10, _ => exact atlas30Trie_10_ok
    | 11, _ => exact atlas30Trie_11_ok
    | 12, _ => exact atlas30Trie_12_ok
    | 13, _ => exact atlas30Trie_13_ok
    | 14, _ => exact atlas30Trie_14_ok
    | 15, _ => exact atlas30Trie_15_ok
    | _ + 16, h => exact False.elim (by omega)

private theorem atlas30_obs_diag : ∀ i : Fin 3, W_Atlas30 (atlas30ObsU i ++ atlas30ObsV i)
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas30_obs_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas30 (atlas30ObsU i ++ atlas30ObsV j) :=
  fin3_lt_cases
    ⟨⟨15, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))), by rfl⟩
    ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
    ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))), by rfl⟩

private theorem atlas30_obs_ann : ∀ i : Fin 3, B_Atlas30 (atlas30ObsU i ++ ((List.replicate (4 + 1) atlas30ObsM1 ++ [atlas30ObsM2, atlas30ObsM3]).flatten ++ atlas30ObsTail))
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas30_obs_pre : W_Atlas30 (atlas30ObsPre ++ atlas30ObsTail) :=
  ⟨⟨8, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))), by rfl⟩

private theorem atlas30_obs_p1_diag : ∀ i : Fin 3, W_Atlas30 ((atlas30ObsP1 i ++ atlas30ObsM1) ++ atlas30ObsQ1 i)
  | ⟨0, _⟩ => ⟨⟨9, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas30_obs_p1_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas30 ((atlas30ObsP1 i ++ atlas30ObsM1) ++ atlas30ObsQ1 j) :=
  fin3_lt_cases
    ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))), by rfl⟩

private theorem atlas30_obs_p2_diag : ∀ i : Fin 3, W_Atlas30 ((atlas30ObsP2 i ++ atlas30ObsM2) ++ atlas30ObsQ2 i)
  | ⟨0, _⟩ => ⟨⟨12, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas30_obs_p2_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas30 ((atlas30ObsP2 i ++ atlas30ObsM2) ++ atlas30ObsQ2 j) :=
  fin3_lt_cases
    ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))), by rfl⟩

private theorem atlas30_obs_p3_diag : ∀ i : Fin 3, W_Atlas30 ((atlas30ObsP3 i ++ atlas30ObsM3) ++ atlas30ObsQ3 i)
  | ⟨0, _⟩ => ⟨⟨12, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas30_obs_p3_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas30 ((atlas30ObsP3 i ++ atlas30ObsM3) ++ atlas30ObsQ3 j) :=
  fin3_lt_cases
    ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))), by rfl⟩
end

/-- Concrete `EmThreeFactorObsSchema 4` (`1^5`, coupled-chain active `e4`) instantiation on `Cpl_L7R2_zc6e4(7421)`! -/
def atlas30ObsE4Schema : EmThreeFactorObsSchema 4 W_Atlas30 B_Atlas30 where
  u := atlas30ObsU; v := atlas30ObsV; hdiag := atlas30_obs_diag; hupper := atlas30_obs_upper
  m1 := atlas30ObsM1; m2 := atlas30ObsM2; m3 := atlas30ObsM3; pre := atlas30ObsPre; tail := atlas30ObsTail
  hann := atlas30_obs_ann; hpre := atlas30_obs_pre
  p1 := atlas30ObsP1; q1 := atlas30ObsQ1; hdiag1 := atlas30_obs_p1_diag; hupper1 := atlas30_obs_p1_upper
  p2 := atlas30ObsP2; q2 := atlas30ObsQ2; hdiag2 := atlas30_obs_p2_diag; hupper2 := atlas30_obs_p2_upper
  p3 := atlas30ObsP3; q3 := atlas30ObsQ3; hdiag3 := atlas30_obs_p3_diag; hupper3 := atlas30_obs_p3_upper

theorem atlas30NFA4_certifies : NFAPromiseCertifies atlas30NFA4 W_Atlas30 B_Atlas30 := by
  constructor
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_3 atlas30Signed rfl (atlas30Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact (evalNfa4Nat_iff m4_3 atlas30Nfa4OpNat ns hpd.1).mp hc.2.1
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_3 atlas30Signed rfl (atlas30Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    intro hacc
    rw [← decWord_invWordNat hpd.1] at hacc
    have ht := (evalNfa4Nat_iff m4_3 (signedOpAt atlas30Signed) (invWordNat ns) (invWordNat_ge_one hpd.1)).mpr hacc
    rw [hc.2.2] at ht; cases ht

/-- Concrete `ActiveEmSideBSchema 4` instantiation for `Cpl_L7R2_zc6e4(7421)`! -/
def atlas30SideBSchema : ActiveEmSideBSchema 4 W_Atlas30 B_Atlas30 where
  obs := atlas30ObsE4Schema
  A4 := atlas30NFA4Dec
  hA4 := atlas30NFA4_certifies

/-- `[机证]` 30TH ATLAS FAMILY `Cpl_L7R2_zc6e4(7421)` (`42`c / `50` AST, `3,262` UNFILTERED WORDS):
    Direct instantiation of `theorem_general_em_3factor_obs_forces_rK_ge_4_every_field` at `m = 4` (`1^5`)
    proves `4 <= r_K` over EVERY `[FieldK K]` (char 0 AND every finite characteristic), 100% constructively! -/
theorem theorem_Atlas30_CplL7R2Zc6E4_rK_ge_4_every_field (K : Type) [FieldK K] :
    utCplL7R2Zc6E4.isClosed 0 = true ∧
    utCplL7R2Zc6E4.astSize = 50 ∧
    (∀ w, B_Atlas30 w ↔ W_Atlas30 (invWord w)) ∧
    (∀ w, W_Atlas30 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas30 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas30 B_Atlas30) := by
  refine ⟨utCplL7R2Zc6E4_isClosed, utCplL7R2Zc6E4_astSize, Atlas30_inv_iff, ?_, ?_,
    theorem_general_em_3factor_obs_forces_rK_ge_4_every_field K 4 W_Atlas30 B_Atlas30 atlas30ObsE4Schema⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_3 atlas30Signed rfl (atlas30Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_3 atlas30Signed rfl (atlas30Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩

/-- `[机证]` 30TH ATLAS FAMILY CROWN JEWEL (`Cpl_L7R2_zc6e4(7421)`, `42`c / `50` AST, `3,262` UNFILTERED WORDS):
    Direct instantiation of `theorem_universal_dormant_vs_active_em_dichotomy` at `m = 4` proves
    EXACT Side-B `4 = r_K = r_+ = r_NFA` over EVERY `[OrderedFieldK K]` (pushing cumulative Atlas
    to `30 / 30` and `46,042 > 46,000` unfiltered words!), 100% constructively! -/
theorem theorem_Atlas30_CplL7R2Zc6E4_exact_rK_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utCplL7R2Zc6E4.isClosed 0 = true ∧
    utCplL7R2Zc6E4.astSize = 50 ∧
    (∀ w, B_Atlas30 w ↔ W_Atlas30 (invWord w)) ∧
    (∀ w, W_Atlas30 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas30 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas30 B_Atlas30) ∧
    SignedPromiseCertifies (decNfaToNonNeg K atlas30NFA4Dec).rep W_Atlas30 B_Atlas30 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_Atlas30 B_Atlas30) ∧
    NonNegPromiseCertifies (decNfaToNonNeg K atlas30NFA4Dec) W_Atlas30 B_Atlas30 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_Atlas30 B_Atlas30) ∧
    NFAPromiseCertifies atlas30NFA4 W_Atlas30 B_Atlas30 := by
  have hbase := theorem_Atlas30_CplL7R2Zc6E4_rK_ge_4_every_field K
  have hdich := (theorem_universal_dormant_vs_active_em_dichotomy K).2 4 W_Atlas30 B_Atlas30 atlas30SideBSchema
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1,
    hdich.1, hdich.2.1, hdich.2.2.1, hdich.2.2.2.1, hdich.2.2.2.2.1, hdich.2.2.2.2.2⟩

end Track68E2Atlas30SideB
